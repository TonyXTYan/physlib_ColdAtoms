/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.CircuitShots
import PhyslibQuantumMechanics.Nonlocality.SpinTensor
import PhyslibQuantumMechanics.Nonlocality.RamseyField
import PhyslibQuantumOptics.Sources.PhotonNoise

/-!
# Identical ideal records in different encodings

The comparisons below identify all sixteen conditional probabilities.
The local bit convention matters. For the singlet we reverse Bob's
outcome once to use the positive CHSH orientation. Reversing both bits
preserves these particular ideal tables because both marginals are fair.
The comparisons make no identification of loss or noise processes.
-/

namespace PhyslibBellTests.Platforms

open PhyslibQuantumMechanics PhyslibQuantumOptics PhyslibQuantumOptics.PhotonCHSH
open MeasureTheory Real

noncomputable section

/-- A linear analyser through angle α samples the same singlet probabilities
as a Stern–Gerlach axis through angle 2α in the xz plane. -/
theorem photon_spin (A B : Bool → ℝ) (x y a b : Bool) :
    (linear .psiMinus A B).cell x y a b =
      SpinBell.prob .singlet (2 * A x) 0 (2 * B y) 0 (Eberhard.port a) (Eberhard.port b) := by
  rw [singlet_cell, SpinBell.singlet_plane, mul_sub]
  cases a <;> cases b <;> simp [Eberhard.port] <;> ring

/-- Real meridional analysers on the circuit implement the same table as
path analysers with the opposite phase convention on Bob's arm. -/
theorem circuit_path (A B : Bool → ℝ) (x y a b : Bool) :
    Bell.outProb (Circuit.analyser (A x) 0) (Circuit.analyser (-B y) 0)
      Circuit.prepared (Circuit.index a) (Circuit.index b) =
      (path A B).cell x y a b := by
  rw [Circuit.probability, path_cell, cos_add (A x) (B y)]
  cases a <;> cases b <;> simp [Circuit.sign] <;> ring

/-- The internal-state pulse includes an arbitrary dark phase δ. -/
theorem path_ramsey (A B : Bool → ℝ) (δ : ℝ) (x y a b : Bool) :
    (path A B).cell x y a b =
      Ramsey.prob (A x) (B y + δ) δ (Eberhard.port a) (Eberhard.port (!b)) := by
  rw [Ramsey.prob_eq, path_momentum A B δ]

theorem path_eq : (path phaseA phaseB).cell = Circuit.ideal := by
  funext x y a b
  rw [← circuit_path, Circuit.ideal]
  have h : -phaseB y = Circuit.bob y := by cases y <;> simp [phaseB, Circuit.bob]; ring
  rw [h]
  rfl

theorem polarisation_eq : (linear .phiPlus aliceAngle (bobAngle .phiPlus)).cell =
    Circuit.ideal := by
  rw [← path_eq, path_linear]
  have h : (fun y => -phaseB y / 2) = bobAngle .phiPlus := by
    funext y
    simp [bobAngle, neg_div]
  rw [h]
  rfl

/-- Fair singlet marginals make simultaneous relabelling harmless. -/
theorem polarisation_singlet (x y a b : Bool) :
    (linear .psiMinus aliceAngle (bobAngle .psiMinus)).cell x y a (!b) =
      Circuit.ideal x y a b := by
  rw [← polarisation_eq, singlet_cell, linear_cell]
  cases a <;> cases b <;> simp [fringe, angle, bobAngle]

/-- All ideal pairs at their own optimal settings. The beam splitter
phases use the positive orientation of the original Bragg result. -/
theorem same_law (δ : ℝ) (x y a b : Bool) :
    let i : Fin 2 := if a then 1 else 0
    let j : Fin 2 := if b then 1 else 0
    let α := if x then δ + π / 2 else δ
    let β := if y then 5 * π / 4 else 3 * π / 4
    let p := Circuit.ideal x y a b
    (path phaseA phaseB).cell x y a b = p ∧
    (linear .phiPlus aliceAngle (bobAngle .phiPlus)).cell x y a b = p ∧
    (linear .psiMinus aliceAngle (bobAngle .psiMinus)).cell x y a (!b) = p ∧
    SpinBell.singletTable x y a (!b) = p ∧
    Ramsey.prob α β δ i j = p ∧
    Bell.outProb (Bragg.splitter α) (Bragg.splitter β) (Bell.momentumPair δ) i j = p := by
  dsimp only
  rw [path_eq, polarisation_eq, polarisation_singlet, SpinBell.relabel, Ramsey.prob_eq,
    Circuit.ideal_eq, ← Fine.isotropic_bragg]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- White replacement in the optical table agrees with depolarisation
of the two-qubit singlet at all matched visibilities. -/
theorem visibility (v : Set.Icc (0 : ℝ) 1) (x y a b : Bool) :
    (white (path phaseA phaseB) v.val v.property).cell x y a b =
      TwoQubit.table (TwoQubit.werner v) SpinBell.leftAxis SpinBell.rightAxis x y a (!b) := by
  rw [SpinBell.recorded]
  simp only [white, path_eq, Circuit.ideal_eq, Fine.isotropic]
  split <;> ring

/-- Uniform sampling of an optical law through either library interface
assigns identical probability to every complete record. -/
theorem optical_records (p : Eberhard.Law) : p.records = p.valid.records := by
  apply Measure.ext_of_singleton
  rintro ⟨⟨x,y⟩,a,b⟩
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change p.records.real _ = p.valid.records.real _
  rw [p.records_atom, p.valid.records_atom]

theorem optical_game (p : Eberhard.Law) : CHSH.Settings.uniform.game p.cell = p.winProb := by
  rw [← p.valid.records_score, ← optical_records, Eberhard.Law.records_score]

end
end PhyslibBellTests.Platforms
