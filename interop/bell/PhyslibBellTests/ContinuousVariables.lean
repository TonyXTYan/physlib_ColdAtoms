/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibBellTests.RecordVariation
import PhyslibQuantumOptics.Sources.HomodyneExample
import PhyslibQuantumOptics.Sources.ParityMargin
import PhyslibQuantumOptics.Sources.ParitySqueeze
import PhyslibQuantumOptics.Sources.PhaseBorn
import PhyslibQuantumOptics.Sources.PhaseOptimum

/-!
# Two measurements on the same continuous-variable source

Use a single pair of modes at a common squeeze parameter. General
homodyne readout is local for all phases and local binary kernels.
True displaced parity permits nonlocality exactly away from vacuum.
The comparison uses all four setting pairs and all four outcomes,
in particular the decisions assigned on lost records.
-/

namespace PhyslibBellTests.Quadratures

open PhyslibQuantumMechanics CHSH PhyslibQuantumOptics CV RecordVariation
noncomputable section

/-- The measurements share the phase-zero Gaussian state. The three
claims concern homodyne binning, real parity and full phase-space
parity respectively. -/
theorem measurement_classes (r : ℝ) :
    (∀ θ φ L R, Homodyne.table r θ φ L R ∈ Fine.localPolytope) ∧
    ((∃ u v, Parity.table r u v ∉ Fine.localPolytope) ↔ r ≠ 0) ∧
    ((∃ u v, Phase.table r u v ∉ Fine.localPolytope) ↔ r ≠ 0) := by
  refine ⟨Homodyne.local_table r, Parity.nonlocal_iff r, ?_⟩
  constructor
  · rintro ⟨u,v,h⟩ rfl
    exact h (Phase.vacuum_local u v)
  · intro hr
    obtain ⟨u,v,h⟩ := (Parity.nonlocal_iff r).mpr hr
    exact ⟨fun i => (u i : ℂ), fun i => (v i : ℂ), by rw [Phase.real_eq]; exact h⟩

/-- The first class reaches 2. The ideal parity class approaches a
larger value without attaining it at any finite squeeze. -/
theorem limits (r : ℝ) (θ φ : Bool → ℝ) :
    IsGreatest {s : ℝ | ∃ L R, s =
      |Fine.score (Homodyne.table r θ φ L R) false false|} 2 ∧
    IsLUB Phase.scores ceiling ∧ ceiling ∉ Phase.scores ∧
    2.32449 < ceiling ∧ ceiling < 2.32450 :=
  ⟨Homodyne.maximum r θ φ, Phase.supremum, Phase.unattained, Phase.enclosure⟩

/-- All local models with uniform choices obey the usual win bound. -/
theorem local_win {P : Fine.Table} (h : P ∈ Fine.localPolytope) :
    Settings.uniform.game P ≤ 3/4 := by
  obtain ⟨hv,_,hs⟩ := Fine.local_constraints h
  rw [Settings.uniform_game hv]
  linarith [(abs_le.mp (hs false false)).2]

/-- The calibrated design differs by at least 3.1 percentage points
in total variation from every uniform-setting local record law. -/
theorem separation {p q : Set.Icc (0:ℝ) 1}
    (hp : 99/100 ≤ p.val) (hq : 199/200 ≤ q.val)
    {P : Fine.Table} (h : P ∈ Fine.localPolytope) :
    31/1000 ≤ tv (law (Parity.design p q)) (law P) := by
  have hv := (Fine.local_constraints h).1
  have ht := game_le (mass (Parity.design_valid p q)) (mass hv)
  rw [wins (Parity.design_valid p q), wins hv] at ht
  linarith [(abs_le.mp ht).2, local_win h, Parity.margin hp hq]

/-- At the same squeeze, arbitrary local stochastic
homodyne binnings cannot reproduce the recorded asymmetric example. -/
theorem homodyne_gap (θ φ : Bool → ℝ) (L R : Fine.Response ℝ) :
    31/1000 ≤ tv (law Parity.asymmetric)
      (law (Homodyne.table Parity.squeeze θ φ L R)) :=
  separation (by norm_num) (by norm_num) (Homodyne.local_table Parity.squeeze θ φ L R)

/-- A parity reference at the specified retention rates. The
conditional law of a live record may be different from the reference. -/
def Calibrated (p q : Set.Icc (0:ℝ) 1) (f : Record → ℝ) : Prop :=
  99/100 ≤ p.val ∧ 199/200 ≤ q.val ∧ tv (law (Parity.design p q)) f ≤ 3/500

/-- The allowance covers the whole joint record, including settings. -/
theorem floor {p q} {f : Record → ℝ} (h : Calibrated p q f) (hf : ∑ z, f z = 1) :
    31/40 ≤ mean f score := by
  obtain ⟨hp,hq,hd⟩ := h
  have ht := (game_le (mass (Parity.design_valid p q)) hf).trans hd
  rw [wins (Parity.design_valid p q)] at ht
  linarith [(abs_le.mp ht).2, Parity.margin hp hq]

end
end PhyslibBellTests.Quadratures
