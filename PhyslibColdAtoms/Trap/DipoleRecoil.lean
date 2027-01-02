/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Trap.AngularRecoil
import PhyslibColdAtoms.Trap.ShelvingTransport

/-!
# Axial recoil for polarised emission

## Overview

With the quantisation axis along the recoil coordinate, let x be the
emission cosine. The π density is 3(1−x²)/4 and the σ density for either
helicity is 3(1+x²)/8. The corresponding three-angle laws put mass 1/10
and 1/5 respectively at each endpoint. A channel's total rate is set
separately from its conditional direction law.

## Key results

* `dipole_moments` evaluates the continuous average through degree four.
* `dipole_error` compares the continuous and discrete laws. The error
  coefficient is 2/7 for π and 23/35 for σ.
* `dipole_record_error` propagates the bound over a finite record.
* `Model.polarised` implements independent choices of the two patterns for
  bright decay, shelving and return, even at momentum boundaries.

## Hypotheses

The normalised free dipole patterns are physical inputs. If the decay
rates are engineered, keeping the same conditional angular patterns
is an additional assumption. A return with another mechanism can use
a different transition table. The error estimate requires the stated
cubic control of the angular response.
-/

namespace PhyslibColdAtoms.Doppler

noncomputable section
namespace Recoil

/-- True selects π and false selects either circular component. -/
def dipoleDensity (πBranch : Bool) (x : ℝ) : ℝ :=
  if πBranch then 3 * (1 - x^2) / 4 else 3 * (1 + x^2) / 8

/-- Both dipole densities are nonnegative for physical cosines. -/
theorem dipole_nonneg (p : Bool) {x : ℝ} (hx : x ∈ Set.Icc (-1:ℝ) 1) :
    0 ≤ dipoleDensity p x := by
  unfold dipoleDensity
  split
  · nlinarith [hx.1, hx.2]
  · positivity

/-- Continuous conditional average on one dipole branch. -/
def dipole (p : Bool) (f : ℝ → ℝ) : ℝ :=
  ∫ x in (-1:ℝ)..1, dipoleDensity p x * f x

/-- The mean square cosine, also the combined mass at both endpoints. -/
def secondCosine (p : Bool) : ℝ := if p then 1/5 else 2/5

/-- Squared second moment and fourth moment are distinct. -/
def fourthCosine (p : Bool) : ℝ := if p then 3/35 else 9/35

/-- Three-point response for one branch. -/
def dipoleGrid (p : Bool) (f : ℝ → ℝ) : ℝ :=
  secondCosine p / 2 * f (-1) + (1 - secondCosine p) * f 0 + secondCosine p / 2 * f 1

private theorem integral_six (a b c d e f g : ℝ) :
    (∫ x in (-1:ℝ)..1, (a + b*x + c*x^2 + d*x^3) + e*x^4 + f*x^5 + g*x^6) =
    2*(a + c/3 + e/5 + g/7) := by
  have h := cubic_exact a b c d
  unfold isotropic threePoint at h
  have h₁ : Continuous (fun x : ℝ => a + b*x + c*x^2 + d*x^3) := by fun_prop
  have h₂ : Continuous (fun x : ℝ => (a + b*x + c*x^2 + d*x^3) + e*x^4) := by fun_prop
  have h₃ : Continuous (fun x : ℝ => (a + b*x + c*x^2 + d*x^3) + e*x^4 + f*x^5) := by fun_prop
  rw [intervalIntegral.integral_add (h₃.intervalIntegrable _ _)
      ((show Continuous (fun x : ℝ => g*x^6) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_add (h₂.intervalIntegrable _ _)
      ((show Continuous (fun x : ℝ => f*x^5) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_add (h₁.intervalIntegrable _ _)
      ((show Continuous (fun x : ℝ => e*x^4) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]
  norm_num
  linarith

/-- Integration gives normalisation and the first four moments of each
pattern. The two odd moments vanish. -/
theorem dipole_moments (p : Bool) (a b c d e : ℝ) :
    dipole p (fun x => a + b*x + c*x^2 + d*x^3 + e*x^4) =
    a + c * secondCosine p + e * fourthCosine p := by
  let A : ℝ := if p then 3/4 else 3/8
  let B : ℝ := if p then -3/4 else 3/8
  have hx : (fun x => dipoleDensity p x * (a + b*x + c*x^2 + d*x^3 + e*x^4)) =
      fun x => (A*a + (A*b)*x + (A*c+B*a)*x^2 + (A*d+B*b)*x^3) +
        (A*e+B*c)*x^4 + (B*d)*x^5 + (B*e)*x^6 := by
    funext x
    cases p <;> simp [A, B, dipoleDensity] <;> ring
  unfold dipole
  rw [hx, integral_six]
  cases p <;> simp [A, B, secondCosine, fourthCosine] <;> ring

/-- Both choices of the continuous emission pattern are probability laws. -/
theorem dipole_normalised (p : Bool) : dipole p (fun _ => 1) = 1 := by
  simpa using dipole_moments p 1 0 0 0 0

/-- Bound on the one-step angular discretisation. Each law integrates
the same cubic. Their fourth moments bound the two remainder terms. -/
theorem dipole_error {f : ℝ → ℝ} {R : ℝ} (p : Bool) (hf : CubicControl f R) :
    |dipole p f - dipoleGrid p f| ≤ (secondCosine p + fourthCosine p) * R := by
  obtain ⟨hc, a, b, c, d, h⟩ := hf
  have hd : Continuous (dipoleDensity p) := by cases p <;> unfold dipoleDensity <;> simp <;> fun_prop
  have hi (e : ℝ) : Continuous
      (fun x => dipoleDensity p x * (a + b*x + c*x^2 + d*x^3 + e*x^4)) := by fun_prop
  have lo : dipole p (fun x => a + b*x + c*x^2 + d*x^3 + -R*x^4) ≤ dipole p f := by
    apply intervalIntegral.integral_mono_on (by norm_num) ((hi _).intervalIntegrable _ _)
      ((hd.mul hc).intervalIntegrable _ _)
    intro x hx
    apply mul_le_mul_of_nonneg_left _ (dipole_nonneg p hx)
    linarith [(abs_le.mp (h x hx)).1]
  have up : dipole p f ≤ dipole p (fun x => a + b*x + c*x^2 + d*x^3 + R*x^4) := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      ((hd.mul hc).intervalIntegrable _ _) ((hi _).intervalIntegrable _ _)
    intro x hx
    apply mul_le_mul_of_nonneg_left _ (dipole_nonneg p hx)
    linarith [(abs_le.mp (h x hx)).2]
  rw [dipole_moments] at lo up
  have h₁ := abs_le.mp (h (-1) (by norm_num))
  have h₂ := abs_le.mp (h 0 (by norm_num))
  have h₃ := abs_le.mp (h 1 (by norm_num))
  rw [dipoleGrid, abs_sub_le_iff]
  cases p <;> simp only [secondCosine, fourthCosine, Bool.false_eq_true, ite_false, ite_true] at lo up ⊢
    <;> constructor <;> linarith

/-- The branch may depend on the remaining horizon and the entire
record so far. Use the larger of the two error constants at each step.
As in `record_error`, the common conditional update must be non-expansive. -/
theorem dipole_record_error {S : Type*} {V W : ℕ → S → ℝ} {F G : ℕ → S → ℝ → ℝ}
    {K q : ℝ} (p : ℕ → S → Bool) (hK : 0 ≤ K) (h₀ : ∀ s, V 0 s = W 0 s)
    (hv : ∀ n s, V (n+1) s = dipole (p n s) (F n s))
    (hw : ∀ n s, W (n+1) s = dipoleGrid (p n s) (G n s))
    (hc : ∀ n s, CubicControl (F n s) (K * q^4))
    (hs : ∀ n B, (∀ s, |V n s - W n s| ≤ B) →
      ∀ s x, x ∈ Set.Icc (-1:ℝ) 1 → |F n s x - G n s x| ≤ B)
    (m : ℕ) (s : S) :
    |V m s - W m s| ≤ m * ((23/35) * (K * q^4)) := by
  induction m generalizing s with
  | zero => simp [h₀]
  | succ m ih =>
    have step := hs m _ ih s
    rw [hv, hw, Nat.cast_succ]
    refine (abs_sub_le _ (dipoleGrid (p m s) (F m s)) _).trans ?_
    have h : secondCosine (p m s) + fourthCosine (p m s) ≤ 23/35 := by
      cases p m s <;> norm_num [secondCosine, fourthCosine]
    rw [add_mul, one_mul, add_comm ((m:ℝ)*_)]
    apply add_le_add ((dipole_error _ (hc m s)).trans (mul_le_mul_of_nonneg_right h
      (by positivity : 0 ≤ K*q^4)))
    rw [dipoleGrid, dipoleGrid, abs_sub_le_iff]
    have h₁ := abs_sub_le_iff.mp (step (-1) (by norm_num))
    have h₂ := abs_sub_le_iff.mp (step 0 (by norm_num))
    have h₃ := abs_sub_le_iff.mp (step 1 (by norm_num))
    cases p m s <;> simp only [secondCosine, Bool.false_eq_true, ite_false, ite_true]
      <;> constructor <;> linarith

/-- Error for up to 152 dipole recoils with the indicated uniform
fourth-order control. This does not include a count truncation error. -/
theorem dipole_budget_152 {K q : ℝ} (hK : K ≤ 1000000) (hq : |q| ≤ 1/4500) :
    152 * ((23/35) * (K * q^4)) < 1/4000000 := by
  have h := pow_le_pow_left₀ (abs_nonneg q) hq 4
  rw [Even.pow_abs (show Even 4 by decide) q] at h
  linarith [mul_le_mul_of_nonneg_right hK (show 0 ≤ q^4 by positivity)]

end Recoil

namespace ShelvingMotion
open Recoil

/-- At each source label and for each channel the three slots give the
destinations for cosines −1, 0 and 1 respectively. True selects π. -/
def Model.polarised {σ : Type} [Fintype σ] [DecidableEq σ] (shift : σ → ℝ)
    (next : Fin 3 → σ → Fin 3 → σ) (piBranch : Fin 3 → Bool) : Model σ where
  shift := shift
  step c i j := (if next c i 0 = j then secondCosine (piBranch c)/2 else 0) +
    (if next c i 1 = j then 1-secondCosine (piBranch c) else 0) +
    (if next c i 2 = j then secondCosine (piBranch c)/2 else 0)
  pos c i j := by unfold secondCosine; split_ifs <;> norm_num
  row c i := by
    simp [Finset.sum_add_distrib]
    ring

/-- Averaging a score against the momentum transition table gives the
corresponding three-direction quadrature, including coincident labels. -/
theorem polarised_average {σ : Type} [Fintype σ] [DecidableEq σ] (shift : σ → ℝ)
    (next : Fin 3 → σ → Fin 3 → σ) (piBranch : Fin 3 → Bool)
    (c : Fin 3) (i : σ) (v : σ → ℝ) :
    ∑ j, (Model.polarised shift next piBranch).step c i j * v j =
      secondCosine (piBranch c)/2 * v (next c i 0) +
      (1-secondCosine (piBranch c)) * v (next c i 1) +
      secondCosine (piBranch c)/2 * v (next c i 2) := by
  simp [Model.polarised, add_mul, Finset.sum_add_distrib, ite_mul]

end ShelvingMotion
end
end PhyslibColdAtoms.Doppler
