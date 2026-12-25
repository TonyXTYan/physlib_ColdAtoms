/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.PairBell

/-!
# The wave of two Gaussian atoms in the total and the relative momentum

## Overview

Two atoms with the Gaussian amplitudes `e^{-s₁²|p₁ - q₁|²}` and `e^{-s₂²|p₂ - q₂|²}` are independent of each other. Their total momentum
`P = p₁ + p₂` and relative momentum `K = μ₂p₁ - μ₁p₂`, with `μᵢ = mᵢ/(m₁ + m₂)`, are not, unless `s₁²m₁ = s₂²m₂`. This holds for
the ground states of two traps with the same frequency.

## Key results

* `pairExponent_relative` : for each `P` the relative wave is a Gaussian with `s² = s₁² + s₂²` whose centre moves with `P`.
* `pairExponent_add` : completing the square in `P`.
* `relativeWidthSq`, `relativeWidthSq_le`, `relativeWidthSq_eq_iff` : **all `P` together, the relative momentum has the width
  `1/σ² = μ₂²/s₁² + μ₁²/s₂²`**, with `σ² ≤ s₁² + s₂²`, and the two are equal exactly when `s₁²μ₁ = s₂²μ₂`.
* `isPairWave_twoAtoms` : two Gaussian atoms are a pair wave.

## Hypotheses

Both Gaussians are centred on the collision in space, at the time zero of the free flight. `MissedCollision` allows any two places.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open scoped Topology ENNReal

/-! ## A. The exponents -/

section Algebra

variable {s₁ s₂ μ₁ μ₂ : ℝ}

/-- The exponent of two Gaussian atoms, in the total momentum `Q` and the relative momentum `D`, both from their means. -/
noncomputable def pairExponent (s₁ s₂ μ₁ μ₂ : ℝ) (Q D : Space3) : ℝ :=
  s₁ ^ 2 * ‖μ₁ • Q + D‖ ^ 2 + s₂ ^ 2 * ‖μ₂ • Q - D‖ ^ 2

/-- The square of the width of the relative momentum: `1/σ² = μ₂²/s₁² + μ₁²/s₂²`. -/
noncomputable def relativeWidthSq (s₁ s₂ μ₁ μ₂ : ℝ) : ℝ := s₁ ^ 2 * s₂ ^ 2 / (s₁ ^ 2 * μ₁ ^ 2 + s₂ ^ 2 * μ₂ ^ 2)

lemma pairExponent_eq (s₁ s₂ μ₁ μ₂ : ℝ) (Q D : Space3) : pairExponent s₁ s₂ μ₁ μ₂ Q D =
    (s₁ ^ 2 * μ₁ ^ 2 + s₂ ^ 2 * μ₂ ^ 2) * ‖Q‖ ^ 2 + 2 * (s₁ ^ 2 * μ₁ - s₂ ^ 2 * μ₂) * inner ℝ Q D +
      (s₁ ^ 2 + s₂ ^ 2) * ‖D‖ ^ 2 := by
  rw [pairExponent, norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_left,
    mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  ring

variable (h₁ : 0 < s₁) (h₂ : 0 < s₂) (hμ : μ₁ + μ₂ = 1)
include h₁ h₂ hμ

lemma totalWidth_pos : 0 < s₁ ^ 2 * μ₁ ^ 2 + s₂ ^ 2 * μ₂ ^ 2 := by
  rcases eq_or_ne μ₁ 0 with h | h
  · have : μ₂ = 1 := by linarith
    rw [h, this]; positivity
  · have := pow_pos (abs_pos.2 h) 2
    rw [sq_abs] at this
    have := mul_pos (pow_pos h₁ 2) this
    positivity

/-- With the slope of the total momentum taken off, the exponent is a square in the relative momentum. -/
lemma pairExponent_relative (Q D : Space3) : pairExponent s₁ s₂ μ₁ μ₂ Q D =
    s₁ ^ 2 * s₂ ^ 2 / (s₁ ^ 2 + s₂ ^ 2) * ‖Q‖ ^ 2 +
      (s₁ ^ 2 + s₂ ^ 2) * ‖D - ((s₂ ^ 2 * μ₂ - s₁ ^ 2 * μ₁) / (s₁ ^ 2 + s₂ ^ 2)) • Q‖ ^ 2 := by
  have h0 : s₁ ^ 2 + s₂ ^ 2 ≠ 0 := by positivity
  rw [pairExponent_eq, norm_sub_sq_real, norm_smul, real_inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_comm Q D]
  have h3 : μ₂ = 1 - μ₁ := by linarith
  rw [h3]
  field_simp
  ring

/-- The exponents of two relative momenta together, as a square in the total momentum. -/
lemma pairExponent_add (Q D D' : Space3) : pairExponent s₁ s₂ μ₁ μ₂ Q D + pairExponent s₁ s₂ μ₁ μ₂ Q D' =
    2 * (s₁ ^ 2 * μ₁ ^ 2 + s₂ ^ 2 * μ₂ ^ 2) *
        ‖Q + ((s₁ ^ 2 * μ₁ - s₂ ^ 2 * μ₂) / (2 * (s₁ ^ 2 * μ₁ ^ 2 + s₂ ^ 2 * μ₂ ^ 2))) • (D + D')‖ ^ 2 +
      (relativeWidthSq s₁ s₂ μ₁ μ₂ * ‖D + D'‖ ^ 2 / 2 + (s₁ ^ 2 + s₂ ^ 2) * ‖D - D'‖ ^ 2 / 2) := by
  have h0 := (totalWidth_pos h₁ h₂ hμ).ne'
  rw [pairExponent_eq, pairExponent_eq, relativeWidthSq, norm_add_sq_real Q, norm_smul, real_inner_smul_right, mul_pow, Real.norm_eq_abs,
    sq_abs, norm_add_sq_real D D', norm_sub_sq_real D D', inner_add_right]
  have h3 : μ₂ = 1 - μ₁ := by linarith
  rw [h3] at h0 ⊢
  field_simp
  ring

/-- The correlation can only widen the spread of the relative momentum: `σ² ≤ s₁² + s₂²`, and the difference is the square of
`s₁²μ₁ - s₂²μ₂`. -/
lemma relativeWidthSq_eq : relativeWidthSq s₁ s₂ μ₁ μ₂ =
    s₁ ^ 2 + s₂ ^ 2 - (s₁ ^ 2 * μ₁ - s₂ ^ 2 * μ₂) ^ 2 / (s₁ ^ 2 * μ₁ ^ 2 + s₂ ^ 2 * μ₂ ^ 2) := by
  have h0 := (totalWidth_pos h₁ h₂ hμ).ne'
  have h3 : μ₂ = 1 - μ₁ := by linarith
  rw [relativeWidthSq]
  rw [h3] at h0 ⊢
  field_simp
  ring

lemma relativeWidthSq_le : relativeWidthSq s₁ s₂ μ₁ μ₂ ≤ s₁ ^ 2 + s₂ ^ 2 := by
  have h0 := totalWidth_pos h₁ h₂ hμ
  rw [relativeWidthSq_eq h₁ h₂ hμ]
  have : 0 ≤ (s₁ ^ 2 * μ₁ - s₂ ^ 2 * μ₂) ^ 2 / (s₁ ^ 2 * μ₁ ^ 2 + s₂ ^ 2 * μ₂ ^ 2) := by positivity
  linarith

/-- They are the same exactly when `s₁²μ₁ = s₂²μ₂`: then total and relative momentum are independent. -/
theorem relativeWidthSq_eq_iff : relativeWidthSq s₁ s₂ μ₁ μ₂ = s₁ ^ 2 + s₂ ^ 2 ↔ s₁ ^ 2 * μ₁ = s₂ ^ 2 * μ₂ := by
  have h0 := totalWidth_pos h₁ h₂ hμ
  rw [relativeWidthSq_eq h₁ h₂ hμ, sub_eq_self, div_eq_zero_iff, or_iff_left h0.ne', sq_eq_zero_iff, sub_eq_zero]

lemma relativeWidthSq_pos : 0 < relativeWidthSq s₁ s₂ μ₁ μ₂ := by
  have h0 := totalWidth_pos h₁ h₂ hμ
  rw [relativeWidthSq]; positivity

end Algebra

/-! ## B. The wave of two Gaussian atoms -/

/-- **Two Gaussian atoms** with the mean momenta `q₁`, `q₂` and the widths `1/s₁`, `1/s₂`, for the total momentum `P` and the
relative momentum `K`: `p₁ = μ₁P + K` and `p₂ = μ₂P - K` with the fractions `μᵢ = mᵢ/(m₁ + m₂)` of the mass. -/
noncomputable def twoAtoms (s₁ s₂ μ₁ μ₂ : ℝ) (q₁ q₂ P K : Space3) : ℂ :=
  gaussianPacket s₁ q₁ 0 (μ₁ • P + K) * gaussianPacket s₂ q₂ 0 (μ₂ • P - K)

/-- A Gaussian centred at the origin of space. -/
lemma gaussianPacket_zero (s : ℝ) (q K : Space3) : gaussianPacket s q 0 K = (Real.exp (-(s ^ 2 * ‖K - q‖ ^ 2)) : ℝ) := by
  simp [gaussianPacket]

lemma integrable_exp_sq {a : ℝ} (ha : 0 < a) (q : Space3) : Integrable fun K : Space3 => Real.exp (-(a * ‖K - q‖ ^ 2)) := by
  have h := (gaussianPacket_facts (Real.sqrt_pos.2 ha) q 0).2.1.norm
  simpa only [gaussianPacket_zero, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), Real.sq_sqrt ha.le] using h

/-- A family of waves below Gaussians whose centres move continuously is continuous in the mean square. -/
lemma continuous_toLp_of_gaussian {S : ℝ} (hS0 : 0 < S) {m : Space3 → Space3} (cm : Continuous m) {φ : Space3 → Space3 → ℂ}
    (cφ : Continuous fun y : Space3 × Space3 => φ y.1 y.2) (sqb : ∀ P K, ‖φ P K‖ ^ 2 ≤ Real.exp (-(2 * S * ‖K - m P‖ ^ 2)))
    (mL : ∀ P, MemLp (φ P) 2 volume) : Continuous fun P => ((mL P).toLp (φ P) : SquareIntegrable) := by
  have cs : ∀ P, Continuous (φ P) := fun P => cφ.comp (Continuous.prodMk_right P)
  refine continuous_iff_continuousAt.2 fun P₀ => ?_
  refine tendsto_toLp mL (mL P₀) ?_
  have h0 : ∫ _K : Space3, (0 : ℝ) = 0 := integral_zero _ _
  rw [← h0]
  -- near `P₀` all of them are below one Gaussian
  obtain ⟨B, hB⟩ : ∃ B, B = ‖m P₀‖ + 1 := ⟨_, rfl⟩
  have near : ∀ᶠ P in 𝓝 P₀, ‖m P‖ ≤ B :=
    (cm.norm.tendsto P₀).eventually (Iic_mem_nhds (by rw [hB]; linarith))
  have one : ∀ P, ‖m P‖ ≤ B → ∀ K, ‖φ P K‖ ^ 2 ≤ Real.exp (2 * S * B ^ 2) * Real.exp (-(S * ‖K - 0‖ ^ 2)) :=
    fun P hP K => by
      refine (sqb P K).trans ?_
      rw [← Real.exp_add, Real.exp_le_exp, sub_zero]
      have a2 : ‖K‖ ^ 2 ≤ 2 * ‖K - m P‖ ^ 2 + 2 * ‖m P‖ ^ 2 := by
        have := norm_add_le (K - m P) (m P)
        rw [sub_add_cancel] at this
        have := pow_le_pow_left₀ (norm_nonneg _) this 2
        nlinarith [sq_nonneg (‖K - m P‖ - ‖m P‖)]
      have a3 := pow_le_pow_left₀ (norm_nonneg _) hP 2
      nlinarith [mul_le_mul_of_nonneg_left a2 hS0.le, mul_le_mul_of_nonneg_left a3 hS0.le]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun K => 4 * (Real.exp (2 * S * B ^ 2) * Real.exp (-(S * ‖K - 0‖ ^ 2)))) ?_ ?_
    (((integrable_exp_sq hS0 0).const_mul _).const_mul 4) (ae_of_all _ fun K => ?_)
  · exact Eventually.of_forall fun P => (((cs P).sub (cs P₀)).norm.pow 2).aestronglyMeasurable
  · filter_upwards [near] with P hP
    refine ae_of_all _ fun K => ?_
    rw [Real.norm_of_nonneg (by positivity)]
    have b1 := one P hP K
    have b2 := one P₀ (by rw [hB]; linarith) K
    have b3 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (φ P K) (φ P₀ K)) 2
    nlinarith [sq_nonneg (‖φ P K‖ - ‖φ P₀ K‖)]
  · have c1 : Continuous fun P => ‖φ P K - φ P₀ K‖ ^ 2 :=
      ((cφ.comp (continuous_id.prodMk continuous_const)).sub continuous_const).norm.pow 2
    simpa using c1.tendsto P₀

section Wave

variable {s₁ s₂ μ₁ μ₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (hμ : μ₁ + μ₂ = 1) (q₁ q₂ : Space3)
include hμ

lemma twoAtoms_eq (P K : Space3) : twoAtoms s₁ s₂ μ₁ μ₂ q₁ q₂ P K =
    (Real.exp (-pairExponent s₁ s₂ μ₁ μ₂ (P - (q₁ + q₂)) (K - (μ₂ • q₁ - μ₁ • q₂))) : ℝ) := by
  have h3 : μ₂ = 1 - μ₁ := by linarith
  have e1 : μ₁ • P + K - q₁ = μ₁ • (P - (q₁ + q₂)) + (K - (μ₂ • q₁ - μ₁ • q₂)) := by rw [h3]; module
  have e2 : μ₂ • P - K - q₂ = μ₂ • (P - (q₁ + q₂)) - (K - (μ₂ • q₁ - μ₁ • q₂)) := by rw [h3]; module
  rw [twoAtoms, gaussianPacket_zero, gaussianPacket_zero, e1, e2, ← Complex.ofReal_mul, ← Real.exp_add, pairExponent]
  congr 2
  ring

include h₁ h₂

/-- The bound for each total momentum. -/
lemma norm_twoAtoms_le (P K : Space3) : ‖twoAtoms s₁ s₂ μ₁ μ₂ q₁ q₂ P K‖ ≤
    Real.exp (-(s₁ ^ 2 * s₂ ^ 2 / (s₁ ^ 2 + s₂ ^ 2) * ‖P - (q₁ + q₂)‖ ^ 2)) *
      Real.exp (-((s₁ ^ 2 + s₂ ^ 2) * ‖K - (μ₂ • q₁ - μ₁ • q₂) - ((s₂ ^ 2 * μ₂ - s₁ ^ 2 * μ₁) / (s₁ ^ 2 + s₂ ^ 2)) •
        (P - (q₁ + q₂))‖ ^ 2)) := by
  rw [twoAtoms_eq hμ, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), pairExponent_relative h₁ h₂ hμ, ← Real.exp_add]
  refine le_of_eq ?_
  congr 1; ring

/-- A continuous wave below two Gaussian atoms is a pair wave, whatever its phase. -/
theorem isPairWave_of_le {φ : Space3 → Space3 → ℂ} (cφ : Continuous fun y : Space3 × Space3 => φ y.1 y.2)
    (hφ : ∀ P K, ‖φ P K‖ ≤ ‖twoAtoms s₁ s₂ μ₁ μ₂ q₁ q₂ P K‖) : IsPairWave (volume : Measure Space3) φ := by
  obtain ⟨S, hS⟩ : ∃ S, S = s₁ ^ 2 + s₂ ^ 2 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = s₁ ^ 2 * s₂ ^ 2 / (s₁ ^ 2 + s₂ ^ 2) := ⟨_, rfl⟩
  have hS0 : 0 < S := by rw [hS]; positivity
  have hr0 : 0 < r := by rw [hr]; positivity
  obtain ⟨m, hm⟩ : ∃ m : Space3 → Space3, m = fun P => (μ₂ • q₁ - μ₁ • q₂) +
    ((s₂ ^ 2 * μ₂ - s₁ ^ 2 * μ₁) / (s₁ ^ 2 + s₂ ^ 2)) • (P - (q₁ + q₂)) := ⟨_, rfl⟩
  have cm : Continuous m := by rw [hm]; fun_prop
  have cs : ∀ P, Continuous (φ P) := fun P => cφ.comp (Continuous.prodMk_right P)
  have hb : ∀ P K, ‖φ P K‖ ≤ Real.exp (-(r * ‖P - (q₁ + q₂)‖ ^ 2)) * Real.exp (-(S * ‖K - m P‖ ^ 2)) :=
    fun P K => by
      have h1 := (hφ P K).trans (norm_twoAtoms_le h₁ h₂ hμ q₁ q₂ P K)
      have h2 : K - (μ₂ • q₁ - μ₁ • q₂) - ((s₂ ^ 2 * μ₂ - s₁ ^ 2 * μ₁) / (s₁ ^ 2 + s₂ ^ 2)) • (P - (q₁ + q₂)) = K - m P := by
        rw [hm, sub_sub]
      rw [h2, ← hr, ← hS] at h1
      exact h1
  have sqb : ∀ P K, ‖φ P K‖ ^ 2 ≤
      Real.exp (-(2 * r * ‖P - (q₁ + q₂)‖ ^ 2)) * Real.exp (-(2 * S * ‖K - m P‖ ^ 2)) := fun P K => by
    refine (pow_le_pow_left₀ (norm_nonneg _) (hb P K) 2).trans (le_of_eq ?_)
    rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 2 <;> push_cast <;> ring
  have mL : ∀ P, MemLp (φ P) 2 volume := fun P =>
    (memLp_two_iff_integrable_sq_norm (cs P).aestronglyMeasurable).2
      (((integrable_exp_sq (by positivity : 0 < 2 * S) (m P)).const_mul _).mono' ((cs P).norm.pow 2).aestronglyMeasurable
        (ae_of_all _ fun K => by rw [Real.norm_of_nonneg (by positivity)]; exact sqb P K))
  have cL := continuous_toLp_of_gaussian hS0 cm cφ (fun P K => (sqb P K).trans (mul_le_of_le_one_left (Real.exp_nonneg _)
    (Real.exp_le_one_iff.2 (by have : 0 ≤ 2 * r * ‖P - (q₁ + q₂)‖ ^ 2 := by positivity
                               linarith)))) mL
  refine ⟨cφ, mL, cL, ?_, fun P => Real.exp (-(r * ‖P - (q₁ + q₂)‖ ^ 2)), ?_, fun P K => ?_⟩
  · have e : ∀ P, ∫ K, ‖φ P K‖ ^ 2 = ‖(mL P).toLp _‖ ^ 2 := fun P => (norm_toLp_sq (mL P)).symm
    simp only [e]
    refine ((integrable_exp_sq (by positivity : 0 < 2 * r) (q₁ + q₂)).mul_const (∫ K : Space3, Real.exp (-(2 * S * ‖K‖ ^ 2)))).mono'
      (cL.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun P => ?_)
    rw [Real.norm_of_nonneg (by positivity), ← e, ← integral_sub_right_eq_self (fun K => Real.exp (-(2 * S * ‖K‖ ^ 2))) (m P),
      ← integral_const_mul]
    exact integral_mono ((mL P).integrable_norm_pow two_ne_zero)
      ((integrable_exp_sq (by positivity : 0 < 2 * S) (m P)).const_mul _) (sqb P)
  · refine (integrable_exp_sq (by positivity : 0 < 2 * r) (q₁ + q₂)).congr (ae_of_all _ fun P => ?_)
    dsimp only
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  · refine (hb P K).trans (mul_le_of_le_one_right (Real.exp_nonneg _) (Real.exp_le_one_iff.2 ?_))
    have : 0 ≤ S * ‖K - m P‖ ^ 2 := by positivity
    linarith

/-- **Two Gaussian atoms are a pair wave** in the sense of `IsPairWave`. -/
theorem isPairWave_twoAtoms : IsPairWave (volume : Measure Space3) (twoAtoms s₁ s₂ μ₁ μ₂ q₁ q₂) :=
  isPairWave_of_le h₁ h₂ hμ q₁ q₂ (by unfold twoAtoms gaussianPacket; fun_prop) fun _ _ => le_rfl

end Wave

end PhyslibColdAtoms.Scattering
