/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Trap.DopplerLimit

/-!
# Angular discretisation of a recoil record

## Overview

Replace a uniform emission cosine on [−1,1] by the directions −1, 0, 1
with probabilities 1/6, 2/3, 1/6. The three directions integrate cubic
responses exactly. For a general record, apply the comparison to the
conditional probability of the event given the next emission cosine,
including all subsequent kicks and readout. This avoids any smoothness
assumption on the indicator of the event itself.

## Key results

* `quartic_bias` gives a response on which moment matching fails.
* `angular_error` charges a fourth-order remainder on both laws.
* `record_error` accumulates these errors over a bounded number of emissions.
* `budget_152` gives an example at a shift of 1/4500 per unit cosine.

## Hypotheses

The conditional response at every history must satisfy the stated
cubic approximation with remainder bounded by K times the fourth power
of the shift. This bound needs separate justification for each model.
The bound is for a fixed maximum number of kicks. A truncation in the
number of emissions needs a separate estimate on discarded paths.
-/

namespace PhyslibColdAtoms.Doppler.Recoil

noncomputable section

/-- Isotropic axial average. -/
def isotropic (f : ℝ → ℝ) : ℝ := (∫ x in (-1 : ℝ)..1, f x) / 2

/-- Three-point law with the same first three moments as the uniform cosine. -/
def threePoint (f : ℝ → ℝ) : ℝ := (f (-1) + 4 * f 0 + f 1) / 6

private def polynomial (a b c d e x : ℝ) :=
  a + b*x + c*x^2 + d*x^3 + e*x^4

private theorem poly_mean (a b c d e : ℝ) :
    isotropic (polynomial a b c d e) = a + c / 3 + e / 5 := by
  unfold isotropic polynomial
  have h₂ : Continuous (fun x : ℝ => a + b*x) := by fun_prop
  have h₃ : Continuous (fun x : ℝ => a + b*x + c*x^2) := by fun_prop
  have h₄ : Continuous (fun x : ℝ => a + b*x + c*x^2 + d*x^3) := by fun_prop
  rw [intervalIntegral.integral_add (h₄.intervalIntegrable _ _)
       ((show Continuous (fun x : ℝ => e*x^4) by fun_prop).intervalIntegrable _ _),
      intervalIntegral.integral_add (h₃.intervalIntegrable _ _)
       ((show Continuous (fun x : ℝ => d*x^3) by fun_prop).intervalIntegrable _ _),
      intervalIntegral.integral_add (h₂.intervalIntegrable _ _)
       ((show Continuous (fun x : ℝ => c*x^2) by fun_prop).intervalIntegrable _ _),
      intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
       ((show Continuous (fun x : ℝ => b*x) by fun_prop).intervalIntegrable _ _)]
  rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_id, integral_pow, integral_pow,
      integral_pow, smul_eq_mul]
  norm_num
  ring

/-- All terms through order three agree, even around a nonzero offset. -/
theorem cubic_exact (a b c d : ℝ) :
    isotropic (fun x => a + b*x + c*x^2 + d*x^3) =
    threePoint (fun x => a + b*x + c*x^2 + d*x^3) := by
  have h := poly_mean a b c d 0
  unfold polynomial at h
  simp only [zero_mul, add_zero, zero_div] at h
  rw [h, threePoint]
  ring

/-- The bounded score x⁴ has means 1/3 and 1/5, respectively. -/
theorem quartic_bias :
    threePoint (fun x => x^4) - isotropic (fun x => x^4) = 2/15 := by
  have h := poly_mean 0 0 0 0 1
  unfold polynomial at h
  simp only [zero_mul, zero_add, one_mul, zero_div] at h
  rw [h, threePoint]
  norm_num

/-- A uniform approximation in the emitted direction. The coefficients
may absorb powers of the recoil and depend on the history. -/
def CubicControl (f : ℝ → ℝ) (R : ℝ) : Prop :=
  Continuous f ∧ ∃ a b c d : ℝ, ∀ x ∈ Set.Icc (-1:ℝ) 1,
    |f x - (a + b*x + c*x^2 + d*x^3)| ≤ R * x^4

/-- If the continuation value has a cubic approximation, the two
averaged errors cost at most R/5 and R/3. -/
theorem angular_error {f : ℝ → ℝ} {R : ℝ} (hf : CubicControl f R) :
    |isotropic f - threePoint f| ≤ (8/15) * R := by
  obtain ⟨hc, a, b, c, d, h⟩ := hf
  have hi (e : ℝ) : Continuous (polynomial a b c d e) := by unfold polynomial; fun_prop
  have lo : isotropic (polynomial a b c d (-R)) ≤ isotropic f := by
    apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ 2)
    apply intervalIntegral.integral_mono_on (by norm_num) ((hi _).intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)
    intro x hx
    unfold polynomial
    linarith [(abs_le.mp (h x hx)).1]
  have up : isotropic f ≤ isotropic (polynomial a b c d R) := by
    apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ 2)
    apply intervalIntegral.integral_mono_on (by norm_num) (hc.intervalIntegrable _ _)
      ((hi _).intervalIntegrable _ _)
    intro x hx
    unfold polynomial
    linarith [(abs_le.mp (h x hx)).2]
  rw [poly_mean] at lo up
  have h₁ := abs_le.mp (h (-1) (by norm_num))
  have h₂ := abs_le.mp (h 0 (by norm_num))
  have h₃ := abs_le.mp (h 1 (by norm_num))
  rw [threePoint, abs_sub_le_iff]
  constructor <;> linarith

/-- On input shift p and kick q(a − x), a local cubic approximation
around p + qa gives the required control for the direction x. -/
theorem shifted_control {f : ℝ → ℝ} {p q a K : ℝ} (hf : Continuous f)
    (h : ∃ b c d : ℝ, ∀ y : ℝ, |y| ≤ |q| →
      |f (p + q*a + y) - (f (p + q*a) + b*y + c*y^2 + d*y^3)| ≤ K * y^4) :
    CubicControl (fun x => f (p + q * (a-x))) (K * q^4) := by
  obtain ⟨b, c, d, h⟩ := h
  refine ⟨by fun_prop, f (p + q*a), -b*q, c*q^2, -d*q^3, ?_⟩
  intro x hx
  have hq : |(-q)*x| ≤ |q| := by
    rw [abs_mul, abs_neg]
    exact mul_le_of_le_one_right (abs_nonneg q) (abs_le.mpr hx)
  have hh := h _ hq
  rw [show p + q*a + -q*x = p + q*(a-x) by ring,
      show f (p+q*a) + b*(-q*x) + c*(-q*x)^2 + d*(-q*x)^3 =
        f (p+q*a) + -b*q*x + c*q^2*x^2 + -d*q^3*x^3 by ring,
      show K*(-q*x)^4 = K*q^4*x^4 by ring] at hh
  exact hh

/-- At each remaining horizon the state may store all previous outcomes.
F and G are the conditional scores after choosing the next angle under
the two laws. The stability condition holds for a common deterministic
state update, or any common probability mixture of such updates. -/
theorem record_error {S : Type*} {V W : ℕ → S → ℝ} {F G : ℕ → S → ℝ → ℝ}
    {K q : ℝ} (h₀ : ∀ s, V 0 s = W 0 s)
    (hv : ∀ n s, V (n+1) s = isotropic (F n s))
    (hw : ∀ n s, W (n+1) s = threePoint (G n s))
    (hc : ∀ n s, CubicControl (F n s) (K * q^4))
    (hs : ∀ n B, (∀ s, |V n s - W n s| ≤ B) →
      ∀ s x, x ∈ Set.Icc (-1:ℝ) 1 → |F n s x - G n s x| ≤ B)
    (m : ℕ) (s : S) :
    |V m s - W m s| ≤ m * ((8/15) * (K * q^4)) := by
  induction m generalizing s with
  | zero => simp [h₀]
  | succ m ih =>
    have step := hs m _ ih s
    rw [hv, hw, Nat.cast_succ]
    refine (abs_sub_le _ (threePoint (F m s)) _).trans ?_
    have h := angular_error (hc m s)
    rw [add_mul, one_mul, add_comm ((m:ℝ)*_)]
    apply add_le_add h
    rw [threePoint, threePoint, abs_sub_le_iff]
    have h₁ := abs_sub_le_iff.mp (step (-1) (by norm_num))
    have h₂ := abs_sub_le_iff.mp (step 0 (by norm_num))
    have h₃ := abs_sub_le_iff.mp (step 1 (by norm_num))
    constructor <;> linarith

/-- One example of the angular error budget. It requires the indicated
fourth-order control on the response at every step. -/
theorem budget_152 {K q : ℝ} (hK : K ≤ 1000000) (hq : |q| ≤ 1/4500) :
    152 * ((8/15) * (K * q^4)) < 1/5000000 := by
  have h := pow_le_pow_left₀ (abs_nonneg q) hq 4
  rw [Even.pow_abs (show Even 4 by decide) q] at h
  linarith [mul_le_mul_of_nonneg_right hK (show 0 ≤ q^4 by positivity)]

end
end PhyslibColdAtoms.Doppler.Recoil
