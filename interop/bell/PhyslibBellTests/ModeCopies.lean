/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibBellTests.ModeReadout
import PhyslibQuantumMechanics.Nonlocality.ActivationNoise

/-!
# Readout designs for two delocalised excitations

Each of two mode pairs contains one excitation. The probability of
occupying Alice's rail is p in each pair. Both phases start at α and
independently slip by π with probability q before the settings are
chosen. The analysers are tuned to the distribution without access to
the slip bits. Bob compensates the exchange sign for fermions.

The ideal table includes the preparation noise. Independent retention
of the two final bits is modelled separately in `Setup.recorded`.
-/

namespace PhyslibBellTests.Modes

open PhyslibQuantumMechanics Real Bragg
open scoped ComplexConjugate

noncomputable section

variable (p q : Set.Icc (0 : ℝ) 1)

/-- One copy's two possible phases and probabilities. -/
def slips (α : ℝ) : Activation.PhaseLaw Bool where
  mass b := if b then q.val else 1 - q.val
  phase b := if b then α + π else α
  nonneg b := by split; exact q.property.1; exact sub_nonneg.mpr q.property.2
  total := by simp

theorem slips_mean (α : ℝ) :
    (slips q α).mean = ((1 - 2 * q.val : ℝ) : ℂ) * ph α := by
  have hπ : ph π = -1 := Complex.exp_pi_mul_I
  simp [Activation.PhaseLaw.mean, slips, ph_add, hπ]
  ring

/-- Independent slips multiply the two phase biases. The common phase cancels. -/
theorem slips_coherence (α : ℝ) :
    Activation.coherence (slips q α) (slips q α) = (((1 - 2 * q.val)^2 : ℝ) : ℂ) := by
  rw [Activation.coherence, slips_mean, map_mul, Complex.conj_ofReal, conj_ph,
    mul_mul_mul_comm, ph_neg_mul, mul_one, ← Complex.ofReal_mul, sq]

/-- Joint occupation readout, with the polar angles chosen for the
surviving transverse coherence. -/
def copies : Setup where
  w := Activation.weight p.val
  v := (1 - 2 * q.val)^2
  hw := Activation.weight_bounds p.property
  hv := by
    obtain ⟨hl,hu⟩ := q.property
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [mul_nonneg hl (sub_nonneg.mpr hu)]
  θ := Circuit.alice
  φ := 0
  η := Activation.tilt ((1 - 2 * q.val)^2)
  ψ := 0

/-- Cell-by-cell comparison with the independent phase average of
the two number-conserving Fock measurements. -/
theorem copies_eq (s : Activation.Statistics) (α : ℝ) :
    (copies p q).ideal =
      Activation.noisy (slips q α) (slips q α) s p.val Circuit.alice 0
        (Activation.tilt ((1 - 2 * q.val)^2)) 0 := by
  rw [Activation.noisy_eq _ _ s p.property, slips_coherence,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
    Complex.arg_ofReal_of_nonneg (sq_nonneg _)]
  simp only [add_zero]
  rfl

theorem copies_score :
    Fine.score (copies p q).ideal false false =
      2 * (1 - Activation.weight p.val) +
      2 * Activation.weight p.val * √(1 + ((1 - 2 * q.val)^2)^2) :=
  Activation.tuned_score _ _

theorem coherent_eq (s : Activation.Statistics) (α : ℝ) :
    (copies p 0).ideal =
      Activation.experiment s p.val α α Circuit.alice 0 Circuit.bob 0 := by
  have ht : Activation.tilt 1 = Circuit.bob := by
    funext y
    simp [Activation.tilt, Circuit.bob, arctan_one]
  rw [Activation.common_phase s p.property]
  simp [Setup.ideal, copies, ht]

/-- Equal splitting and a common phase. -/
def balanced : Setup := copies ⟨1/2, by norm_num⟩ 0

/-- A quarter of the probability on Alice's rail in each pair. -/
def imbalanced : Setup := copies ⟨1/4, by norm_num⟩ 0

/-- Equal splitting with independent one per cent phase slips. -/
def slipped : Setup := copies ⟨1/2, by norm_num⟩ ⟨1/100, by norm_num⟩

theorem balanced_eq (s : Activation.Statistics) (α : ℝ) :
    balanced.ideal = Activation.experiment s (1/2) α α Circuit.alice 0 Circuit.bob 0 :=
  coherent_eq ⟨1/2, by norm_num⟩ s α

theorem imbalanced_eq (s : Activation.Statistics) (α : ℝ) :
    imbalanced.ideal = Activation.experiment s (1/4) α α Circuit.alice 0 Circuit.bob 0 :=
  coherent_eq ⟨1/4, by norm_num⟩ s α

theorem slipped_eq (s : Activation.Statistics) (α : ℝ) :
    slipped.ideal = Activation.noisy (slips ⟨1/100, by norm_num⟩ α)
      (slips ⟨1/100, by norm_num⟩ α) s (1/2) Circuit.alice 0
      (Activation.tilt (2401/2500)) 0 := by
  rw [slipped, copies_eq _ _ s α]
  norm_num

theorem balanced_floor : 23/10 ≤ Fine.score balanced.ideal false false := by
  rw [balanced_eq .bose 0, (Activation.balanced ..).1]
  have h : 13/10 ≤ √2 := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  linarith

theorem imbalanced_floor : 23/10 ≤ Fine.score imbalanced.ideal false false := by
  rw [imbalanced, copies_score]
  norm_num [Activation.weight]
  have h : 7/5 ≤ √2 := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  linarith

theorem slipped_floor : 23/10 ≤ Fine.score slipped.ideal false false := by
  rw [slipped, copies_score]
  have h : 13/10 ≤ √(1 + ((1 - 2 * (1/100))^2)^2) :=
    (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num [Activation.weight] at h ⊢
  linarith

/-- Independent fair slips give local statistics for all four axes,
including at nonzero logical-sector weight. -/
theorem fair_slips_local (s : Activation.Statistics) (α : ℝ) (θ φ η ψ : Bool → ℝ) :
    Activation.noisy (slips ⟨1/2, by norm_num⟩ α) (slips ⟨1/2, by norm_num⟩ α)
      s p.val θ φ η ψ ∈ Fine.localPolytope := by
  apply (Activation.noisy_all_local_iff _ _ s p.property).mpr
  exact Or.inr (Or.inr (Or.inl (by norm_num [slips_mean])))

/-- The control stays local at any two retention probabilities. -/
theorem fair_slips_recorded (r t : Set.Icc (0 : ℝ) 1) :
    (copies p ⟨1/2, by norm_num⟩).recorded r t ∈ Fine.localPolytope := by
  apply Setup.low_retention
  norm_num [copies]
  linarith [mul_le_of_le_one_right r.property.1 t.property.2,
    mul_le_of_le_one_left t.property.1 r.property.2]

end
end PhyslibBellTests.Modes
