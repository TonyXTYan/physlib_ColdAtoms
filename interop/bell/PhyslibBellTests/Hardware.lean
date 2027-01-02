/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibBellTests.PlatformExamples
import PhyslibQuantumMechanics.Nonlocality.TransmonBell
import PhyslibQuantumMechanics.Nonlocality.IonBell
import PhyslibColdAtoms.Measurement.RydbergLoss
import PhyslibQuantumOptics.Sources.BinBell
import PhyslibQuantumOptics.Sources.FransonSelection

/-!
# From hardware calibrations to complete CHSH records

Five physical realisations agree on every ideal probability. Their
imperfect tables need not be equal. The same test works across the
specified ranges of the five models because they share a lower bound
on the uniform game. No coincidence or survival filter is applied.

The passive Franson and low-survival examples illustrate the risk of
filtering. Both selected tables agree with the ideal circuit, while
both complete bit tables admit local models.
-/

namespace PhyslibBellTests.Hardware

open PhyslibQuantumMechanics CHSH PhyslibQuantumOptics PhotonCHSH
open PhyslibColdAtoms Real Platforms

noncomputable section

/-- The frequency analyser changes Bob's sign. The ion pulses close the
motional bus and the Rydberg pulse is at a finite blockade revival. -/
theorem ideal_laws :
    (Bins.time phaseA phaseB).cell = Circuit.ideal ∧
    (Bins.frequency phaseA (-phaseB)).cell = Circuit.ideal ∧
    IonBell.table .ideal .ideal (π / 4) (π / 2) = Circuit.ideal ∧
    Rydberg.ideal = Circuit.ideal ∧
    Transmon.Idle.fresh.fixed Transmon.Idle.fresh = Circuit.ideal := by
  rw [Bins.time_path, Bins.frequency_path, path_eq]
  exact ⟨rfl, rfl, IonBell.ideal, Rydberg.ideal_eq, Transmon.Idle.ideal⟩

/-- A model of one complete conditional output law. The parameter
bounds apply on each live trial. Time and frequency bin routing are
active. None of the five constructors requires discarding any shots. -/
inductive Model : Fine.Table → Prop
  | time (a b : Bool → ℝ) (ha : ∀ x, |a x| ≤ 0.02) (hb : ∀ y, |b y| ≤ 0.03) :
      Model (design.recorded (Bins.time (phaseA + a) (phaseB + b))).cell
  | frequency (a b : Bool → ℝ) (ha : ∀ x, |a x| ≤ 0.02) (hb : ∀ y, |b y| ≤ 0.03) :
      Model (design.recorded (Bins.frequency (phaseA + a) (-(phaseB + b)))).cell
  | ions (ε δ : ℝ) (he : |ε| ≤ 1/20) (hd : |δ| ≤ 1/10) :
      Model (IonBell.table IonBell.readout IonBell.readout (π/4 + ε) (π/2 + δ))
  | blockade (u : ℝ) (p q : Set.Icc (0 : ℝ) 1) (hu : 10 ≤ |u|)
      (hp : 98/100 ≤ p.val) (hq : 98/100 ≤ q.val) :
      Model (Rydberg.table u p q)
  | transmon (A B : Transmon.Idle) (ha : A.Window) (hb : B.Window) :
      Model (A.fixed B)

/-- Uniform setting pairs. Every listed calibration attains the 81%
floor for the stake 1/6, threshold 20, 1137-trial design. -/
theorem fits {P : Fine.Table} (h : Model P) : Platforms.Fits photon P := by
  cases h with
  | time a b ha hb =>
    exact ⟨Eberhard.Law.valid _, by rw [optical_game]; exact Bins.time_win a b ha hb⟩
  | frequency a b ha hb =>
    exact ⟨Eberhard.Law.valid _, by rw [optical_game]; exact Bins.frequency_win a b ha hb⟩
  | ions ε δ he hd =>
    exact ⟨IonBell.valid .., (by norm_num : (0.81:ℝ) ≤ 82/100).trans (IonBell.robust he hd)⟩
  | blockade u p q hu hp hq =>
    exact ⟨Rydberg.valid .., (by norm_num : (0.81:ℝ) ≤ 81/100).trans
      (Rydberg.strong_win u p q hu hp hq)⟩
  | transmon A B ha hb =>
    exact ⟨A.fixed_valid B, (by norm_num : (0.81:ℝ) ≤ 0.825).trans (A.window_win B ha hb)⟩

/-- One physical parameter choice for each constructor. -/
theorem examples :
    Model (design.recorded (Bins.time phaseA phaseB)).cell ∧
    Model (design.recorded (Bins.frequency phaseA (-phaseB))).cell ∧
    Model IonBell.design ∧ Model Rydberg.demo ∧
    Model (Transmon.Idle.exampleIdle.fixed Transmon.Idle.exampleIdle) := by
  have ha : ∀ x, |(0 : Bool → ℝ) x| ≤ 0.02 := by intro; norm_num
  have hb : ∀ x, |(0 : Bool → ℝ) x| ≤ 0.03 := by intro; norm_num
  exact ⟨by simpa using Model.time 0 0 ha hb, by simpa using Model.frequency 0 0 ha hb,
    .ions (1/20) (1/10) (by norm_num) (by norm_num),
    .blockade (√120) Rydberg.efficiency Rydberg.efficiency
      (by rw [abs_of_nonneg (by positivity), le_sqrt (by norm_num) (by norm_num)]; norm_num) le_rfl le_rfl,
    .transmon _ _ Transmon.Idle.example_window Transmon.Idle.example_window⟩

/-- A complete table in the calibration family violates the positive
orientation, so it cannot be explained by a common local plan. -/
theorem outside {P : Fine.Table} (h : Model P) : P ∉ Fine.localPolytope := by
  have hl : 0.81 ≤ Settings.uniform.game P := (fits h).2
  rw [Settings.uniform_game (fits h).1] at hl
  intro hm
  linarith [(le_abs_self _).trans ((Fine.local_constraints hm).2.2 false false)]

/-- For both examples the selected law is indistinguishable from an ideal
circuit by its probabilities alone. Both complete output tables fail the
calibration family test. The optical simulation even reproduces the two
side peaks and all the port labels. -/
theorem selection :
    let r : Set.Icc (0 : ℝ) 1 := ⟨4/5, by constructor <;> norm_num⟩
    Franson.selected phaseA phaseB = Circuit.ideal ∧
    Rydberg.selected (√3) r r = Circuit.ideal ∧
    Franson.LocalPeaks (Franson.peak phaseA phaseB) ∧
    (Franson.unfiltered phaseA phaseB).cell ∈ Fine.localPolytope ∧
    Rydberg.table (√3) r r ∈ Fine.localPolytope ∧
    ¬ Model (Franson.unfiltered phaseA phaseB).cell ∧ ¬ Model (Rydberg.table (√3) r r) := by
  have h := (Eberhard.Law.local_iff_polytope _).mp (Franson.unfiltered_local phaseA phaseB)
  obtain ⟨hr,he,_⟩ := Rydberg.selection_control
  exact ⟨(Franson.conditional phaseA phaseB).trans path_eq, he,
    Franson.simulation _ _, h, hr, fun m => outside m h, fun m => outside m hr⟩

end
end PhyslibBellTests.Hardware
