/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibBellTests.ModeCopies
import PhyslibBellTests.ModeEvidence
import PhyslibQuantumOptics.Sources.ReferenceAccess
import PhyslibQuantumOptics.Sources.ReferenceNoise
import PhyslibQuantumMechanics.Nonlocality.NumberNOON
import PhyslibQuantumMechanics.Nonlocality.SchmidtCopies

/-!
# Number-conserving Bell experiments on identical particles

The same record channel applies to two coherent copies and to a single
boson with local phase references. In either case a sign error can
degrade the preparation and a local failure can erase the readout.
An erasure receives +1. Only a missing pre-choice herald skips a trial.

The single-mode and scrambled controls concern all locally admissible
binary measurements. The positive results exhibit particular analysers.
-/

namespace PhyslibBellTests.Modes

open PhyslibQuantumMechanics PhyslibQuantumOptics CHSH Real RecordVariation
noncomputable section

/-- Without any reference, a shared particle has a local table.
With the globally averaged flat references, violation is possible
exactly when adjacent levels are available at both stations and the
mean relative phasor is nonzero. -/
theorem access {ι : Type*} [Fintype ι] (X : Activation.PhaseLaw ι) (N M : ℕ) :
    (∀ A B : NumberSSR.Test (NumberSSR.NOON.occupation 1),
      NumberSSR.table TwoQubit.singlet.state.ρ A B ∈ Fine.localPolytope) ∧
    ((∃ (A : NumberSSR.Test (Reference.total N false))
      (B : NumberSSR.Test (Reference.total M true)),
      2 < Fine.score (NumberSSR.table (Reference.resource X N M) A B) false false) ↔
      N ≠ 0 ∧ M ≠ 0 ∧ X.mean ≠ 0) :=
  ⟨NumberSSR.NOON.local_table (N := 1) (by decide), Reference.resource_iff X N M⟩

/-- Real-plane analyser tuned to the calibrated contrast. -/
def optical (v : ℝ) (hv : |v| ≤ 1) : Setup :=
  ⟨1,v,by norm_num,hv,Circuit.alice,0,Activation.tilt v,0⟩

theorem optical_score (v : ℝ) (hv : |v| ≤ 1) :
    Fine.score (optical v hv).ideal false false = 2 * √(1 + v ^ 2) := by
  simp [Setup.ideal, optical, Activation.tuned_score]

/-- Unrecorded relative phase, corrected by a fixed local offset. -/
theorem adjusted_eq {ι : Type*} [Fintype ι] (X : Activation.PhaseLaw ι) (N M : ℕ) :
    Reference.adjusted X N M (-X.mean.arg) Circuit.alice
      (Activation.tilt (Reference.strength X N M)) =
    (optical (Reference.strength X N M) (by
      have h := Reference.strength_bounds X N M
      rw [abs_of_nonneg h.1]
      exact h.2.le)).ideal := by
  rw [Reference.adjusted_table, add_neg_cancel, cos_zero, mul_one]
  rfl

/-- Aligned references with occupations 0 through 9. -/
def aligned := optical (81/100) (by norm_num)

/-- Same reference supply, with independent one per cent π slips. -/
def jitter := optical (81/100 * (49/50)^2) (by norm_num)

/-- The common random phase is averaged on the density matrix. -/
theorem aligned_eq (α : ℝ) :
    NumberSSR.table (Reference.shared 9 9 α α)
      (Reference.test 9 false Circuit.alice)
      (Reference.test 9 true (Activation.tilt (81/100))) = aligned.ideal := by
  rw [Reference.shared_table]
  change Reference.table 9 9 α α _ _ = _
  rw [Reference.table_eq]
  have he : Reference.contrast 9 9 α α = 81/100 := by
    norm_num [Reference.contrast, Reference.visibility]
  rw [he]
  rfl

theorem jitter_eq (α : ℝ) :
    Reference.noisy 9 9 α α ⟨1/100,by norm_num⟩ ⟨1/100,by norm_num⟩ Circuit.alice
      (Activation.tilt (81/100 * (49/50)^2)) = jitter.ideal := by
  rw [Reference.noisy_eq, Reference.table_eq]
  have hc := abs_le.mp (Reference.meanCos_bound α α ⟨1/100,by norm_num⟩ ⟨1/100,by norm_num⟩)
  rw [Reference.contrast, sub_zero, Real.cos_arccos hc.1 hc.2]
  have he : Reference.visibility 9 * Reference.visibility 9 *
      Reference.meanCos α α ⟨1/100,by norm_num⟩ ⟨1/100,by norm_num⟩ =
      81/100 * (49/50)^2 := by norm_num [Reference.meanCos, Reference.visibility]
  rw [he]
  rfl

theorem aligned_floor : 23/10 ≤ Fine.score aligned.ideal false false := by
  rw [aligned, optical_score]
  have h : 23/20 ≤ √(1 + ((81:ℝ)/100) ^ 2) :=
    (le_sqrt (by norm_num) (by positivity)).mpr (by norm_num)
  linarith

theorem jitter_floor : 23/10 ≤ Fine.score jitter.ideal false false := by
  rw [jitter, optical_score]
  have h : 23/20 ≤ √(1 + ((81:ℝ)/100 * (49/50)^2) ^ 2) :=
    (le_sqrt (by norm_num) (by positivity)).mpr (by norm_num)
  linarith

/-- Five preparations pass the same readout and evidence calibration. -/
def designs : List Setup := [balanced, imbalanced, slipped, aligned, jitter]

theorem design_score {D : Setup} (h : D ∈ designs) :
    23/10 ≤ Fine.score D.ideal false false := by
  simp only [designs, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact balanced_floor
  · exact imbalanced_floor
  · exact slipped_floor
  · exact aligned_floor
  · exact jitter_floor

theorem design_drift {D : Setup} (h : D ∈ designs) {p q : Set.Icc (0 : ℝ) 1}
    (hp : 99/100 ≤ p.val) (hq : 199/200 ≤ q.val) {f : Record → ℝ}
    (hd : tv (RecordVariation.law (D.recorded p q)) f ≤ 3/500) (hf : ∑ z, f z = 1) :
    31/40 ≤ mean f CHSH.score :=
  D.drift_floor hp hq (design_score h) hd hf

/-- At half retention the coincidence-only law violates in each example,
while the actual assigned law has a local model. -/
theorem selection {D : Setup} (h : D ∈ designs) :
    let p : Set.Icc (0:ℝ) 1 := ⟨1/2, by norm_num⟩
    D.recorded p p ∈ Fine.localPolytope ∧
    2 < Fine.score (fun x y a b => p.val * p.val * D.ideal x y a b /
      (∑ i, ∑ j, p.val * p.val * D.ideal x y i j)) false false := by
  intro p
  constructor
  · apply D.low_retention
    have hv : D.v ^ 2 ≤ 1 := by simpa using (sq_le_sq.mpr (D.hv.trans (le_abs_self _)))
    have hu : √(1 + D.v ^ 2) ≤ 3 := (sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩)
    dsimp [p]
    linarith
  · simp_rw [D.retained_cell p p (by norm_num [p]) (by norm_num [p])]
    linarith [design_score h]

end
end PhyslibBellTests.Modes
