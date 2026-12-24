/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic

/-!
# Following a fluctuating quantity through noisy pictures

## Overview

A quantity `x₀, x₁, …` (say the amplitude of one density wave) changes from picture to picture as
`xₘ₊₁ = aₘ xₘ + ξₘ`, and each picture shows `yₘ = xₘ + wₘ`, with uncorrelated random `ξₘ` and `wₘ`.
The Kalman filter estimates `xₘ` from the pictures so far with a few numbers per step.

Random variables with mean zero and finite variance are vectors of a real inner product space, with
the covariance as inner product, for instance Mathlib's `Lp ℝ 2 P`. Nothing else about them is used,
so no distribution is assumed.

## Key results

* `Record.estimate_optimal` : no linear combination of the pictures so far comes closer to `xₘ`. Any
  other combination `z` has the larger mean square error `Pₘ + E(x̂ₘ - z)²`.
* `Record.norm_sub_estimate`, `Record.norm_sub_prediction` : the mean square errors after and before
  a picture are the filter's own numbers `Pₘ` and `Mₘ`.
* `settled_iff`, `Record.abs_errorBefore_sub_settled` : with constant coefficients and `a² < 1` the error
  settles to one value, the positive root of `M² + ((1 - a²)R - Q)M - QR = 0`, at least as fast as
  `a²ᵐ`, whatever was known at the start.

## References

* R. E. Kalman, *A new approach to linear filtering and prediction problems*, J. Basic Eng. **82**,
  35 (1960).
-/

namespace PhyslibColdAtoms.Measurement

open Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## A. The model -/

/-- A quantity `x` and its noisy pictures `y`. The change `ξ m` is uncorrelated with everything up to
picture `m`; the noise `w m` of a picture is uncorrelated with `x m` and the earlier pictures. -/
structure Record (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- the quantity -/
  x : ℕ → E
  /-- the pictures -/
  y : ℕ → E
  /-- what is new in the quantity -/
  ξ : ℕ → E
  /-- noise of the pictures -/
  w : ℕ → E
  /-- share of the quantity that survives to the next picture -/
  a : ℕ → ℝ
  /-- variance of `ξ` -/
  Q : ℕ → ℝ
  /-- variance of `w` -/
  R : ℕ → ℝ
  x_succ : ∀ m, x (m + 1) = a m • x m + ξ m
  y_eq : ∀ m, y m = x m + w m
  norm_ξ : ∀ m, ‖ξ m‖ ^ 2 = Q m
  norm_w : ∀ m, ‖w m‖ ^ 2 = R m
  R_pos : ∀ m, 0 < R m
  ξ_x : ∀ m, inner ℝ (ξ m) (x m) = 0
  ξ_y : ∀ m, ∀ j ≤ m, inner ℝ (ξ m) (y j) = 0
  w_x : ∀ m, inner ℝ (w m) (x m) = 0
  w_y : ∀ m, ∀ j < m, inner ℝ (w m) (y j) = 0

/-! ## B. The filter -/

/-- Mean square error after a picture with noise `R`, if it was `M` before. -/
noncomputable def errorAfter (R M : ℝ) : ℝ := M * R / (M + R)

namespace Record

variable (r : Record E)

/-- Mean square error `Mₘ` just before picture `m`. -/
noncomputable def errorBefore : ℕ → ℝ
  | 0 => ‖r.x 0‖ ^ 2
  | m + 1 => r.a m ^ 2 * errorAfter (r.R m) (errorBefore m) + r.Q m

/-- Weight of picture `m`. -/
noncomputable def gain (m : ℕ) : ℝ := r.errorBefore m / (r.errorBefore m + r.R m)

/-- Prediction of `x m` from the pictures before `m`. -/
noncomputable def prediction : ℕ → E
  | 0 => 0
  | m + 1 => r.a m • (prediction m + r.gain m • (r.y m - prediction m))

/-- Estimate of `x m` from the pictures up to `m`. -/
noncomputable def estimate (m : ℕ) : E := r.prediction m + r.gain m • (r.y m - r.prediction m)

theorem errorBefore_nonneg (m : ℕ) : 0 ≤ r.errorBefore m := by
  induction m with
  | zero => exact sq_nonneg _
  | succ m ih =>
    have h1 := r.R_pos m
    have h2 : 0 ≤ r.Q m := r.norm_ξ m ▸ sq_nonneg _
    have h3 : 0 ≤ errorAfter (r.R m) (r.errorBefore m) := by unfold errorAfter; positivity
    simp only [errorBefore]; positivity

/-- All linear combinations of the pictures before `m`. -/
def before (m : ℕ) : Submodule ℝ E := Submodule.span ℝ (r.y '' {j | j < m})

/-- All linear combinations of the pictures up to `m`. -/
def upTo (m : ℕ) : Submodule ℝ E := Submodule.span ℝ (r.y '' {j | j ≤ m})

theorem before_le_upTo (m : ℕ) : r.before m ≤ r.upTo m :=
  Submodule.span_mono (Set.image_mono fun j (h : j < m) => (h.le : j ≤ m))

theorem before_succ (m : ℕ) : r.before (m + 1) = r.upTo m := by
  unfold before upTo; congr 2; ext j; exact Nat.lt_succ_iff

theorem y_mem_upTo (m : ℕ) : r.y m ∈ r.upTo m :=
  Submodule.subset_span ⟨m, le_refl m, rfl⟩

theorem prediction_mem (m : ℕ) : r.prediction m ∈ r.before m := by
  induction m with
  | zero => exact Submodule.zero_mem _
  | succ m ih =>
    rw [before_succ]
    have h := r.before_le_upTo m ih
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ h
      (Submodule.smul_mem _ _ (Submodule.sub_mem _ (r.y_mem_upTo m) h)))

theorem estimate_mem (m : ℕ) : r.estimate m ∈ r.upTo m := by
  have h := r.before_le_upTo m (r.prediction_mem m)
  exact Submodule.add_mem _ h
    (Submodule.smul_mem _ _ (Submodule.sub_mem _ (r.y_mem_upTo m) h))

/-- What is uncorrelated with every picture is uncorrelated with every combination of them. -/
theorem inner_eq_zero_of_span {s : Set E} {u z : E} (h : ∀ v ∈ s, inner ℝ u v = 0)
    (hz : z ∈ Submodule.span ℝ s) : inner ℝ u z = 0 := by
  induction hz using Submodule.span_induction with
  | mem v hv => exact h v hv
  | zero => exact inner_zero_right _
  | add v v' _ _ h1 h2 => rw [inner_add_right, h1, h2, add_zero]
  | smul c v _ h1 => rw [inner_smul_right, h1, mul_zero]

theorem w_before (m : ℕ) {z : E} (hz : z ∈ r.before m) : inner ℝ (r.w m) z = 0 :=
  inner_eq_zero_of_span (by rintro _ ⟨j, hj, rfl⟩; exact r.w_y m j hj) hz

theorem ξ_upTo (m : ℕ) {z : E} (hz : z ∈ r.upTo m) : inner ℝ (r.ξ m) z = 0 :=
  inner_eq_zero_of_span (by rintro _ ⟨j, hj, rfl⟩; exact r.ξ_y m j hj) hz

/-- One picture: from the prediction's error to the estimate's. -/
theorem step_estimate (m : ℕ) (h1 : ∀ z ∈ r.before m, inner ℝ (r.x m - r.prediction m) z = 0)
    (h2 : ‖r.x m - r.prediction m‖ ^ 2 = r.errorBefore m) :
    (∀ z ∈ r.upTo m, inner ℝ (r.x m - r.estimate m) z = 0) ∧
      ‖r.x m - r.estimate m‖ ^ 2 = errorAfter (r.R m) (r.errorBefore m) := by
  set e := r.x m - r.prediction m with he
  have hpos : 0 < r.errorBefore m + r.R m := by linarith [r.errorBefore_nonneg m, r.R_pos m]
  have hwe : inner ℝ (r.w m) e = 0 := by
    rw [he, inner_sub_right, r.w_x m, r.w_before m (r.prediction_mem m), sub_zero]
  have hew : inner ℝ e (r.w m) = 0 := by rw [real_inner_comm]; exact hwe
  have hee : inner ℝ e e = r.errorBefore m := by rw [real_inner_self_eq_norm_sq, h2]
  have hww : inner ℝ (r.w m) (r.w m) = r.R m := by rw [real_inner_self_eq_norm_sq, r.norm_w]
  have hy : r.y m = r.prediction m + (e + r.w m) := by rw [r.y_eq m, he]; abel
  have hd : r.x m - r.estimate m = (1 - r.gain m) • e - r.gain m • r.w m := by
    have hxe : r.x m = r.prediction m + e := by rw [he]; abel
    rw [estimate, hy, hxe]; module
  constructor
  · intro z hz
    refine inner_eq_zero_of_span ?_ hz
    rintro _ ⟨j, hj, rfl⟩
    rcases Nat.lt_or_eq_of_le hj with hj | rfl
    · have hz' : r.y j ∈ r.before m := Submodule.subset_span ⟨j, hj, rfl⟩
      rw [hd, inner_sub_left, real_inner_smul_left, real_inner_smul_left, h1 _ hz',
        r.w_before m hz', mul_zero, mul_zero, sub_zero]
    · rw [hy, hd]
      simp only [inner_sub_left, inner_add_right, real_inner_smul_left,
        h1 _ (r.prediction_mem j), r.w_before j (r.prediction_mem j), hee, hww, hew, hwe]
      unfold gain; field_simp; ring
  · rw [← real_inner_self_eq_norm_sq, hd]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, inner_smul_right, hee, hww,
      hew, hwe]
    unfold gain errorAfter; field_simp; ring

/-- The prediction's error is uncorrelated with the earlier pictures and has the size `Mₘ`. -/
theorem prediction_spec (m : ℕ) : (∀ z ∈ r.before m, inner ℝ (r.x m - r.prediction m) z = 0) ∧
    ‖r.x m - r.prediction m‖ ^ 2 = r.errorBefore m := by
  induction m with
  | zero =>
    refine ⟨fun z hz => ?_, by simp [prediction, errorBefore]⟩
    have : z = 0 := by simpa [before] using hz
    rw [this, inner_zero_right]
  | succ m ih =>
    obtain ⟨h1, h2⟩ := r.step_estimate m ih.1 ih.2
    have hd : r.x (m + 1) - r.prediction (m + 1) =
        r.a m • (r.x m - r.estimate m) + r.ξ m := by
      rw [r.x_succ m, prediction, estimate]; module
    have hξ : inner ℝ (r.ξ m) (r.x m - r.estimate m) = 0 := by
      rw [inner_sub_right, r.ξ_x m, r.ξ_upTo m (r.estimate_mem m), sub_zero]
    constructor
    · intro z hz
      rw [before_succ] at hz
      rw [hd, inner_add_left, real_inner_smul_left, h1 z hz, r.ξ_upTo m hz, mul_zero, add_zero]
    · rw [hd, ← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right, hξ,
        real_inner_comm (r.ξ m), real_inner_self_eq_norm_sq, h2, r.norm_ξ]
      simp only [errorBefore]; ring

/-- Mean square error of the prediction. -/
theorem norm_sub_prediction (m : ℕ) : ‖r.x m - r.prediction m‖ ^ 2 = r.errorBefore m :=
  (r.prediction_spec m).2

/-- Mean square error of the estimate. -/
theorem norm_sub_estimate (m : ℕ) :
    ‖r.x m - r.estimate m‖ ^ 2 = errorAfter (r.R m) (r.errorBefore m) :=
  (r.step_estimate m (r.prediction_spec m).1 (r.prediction_spec m).2).2

/-- **The filter is the best linear estimate**: any combination `z` of the pictures up to `m` has the
mean square error of the filter plus the square of its distance from the filter's estimate. -/
theorem estimate_optimal (m : ℕ) {z : E} (hz : z ∈ r.upTo m) :
    ‖r.x m - z‖ ^ 2 = errorAfter (r.R m) (r.errorBefore m) + ‖r.estimate m - z‖ ^ 2 := by
  have h := (r.step_estimate m (r.prediction_spec m).1 (r.prediction_spec m).2).1 (r.estimate m - z)
    (Submodule.sub_mem _ (r.estimate_mem m) hz)
  have hd : r.x m - z = (r.x m - r.estimate m) + (r.estimate m - z) := by abel
  rw [hd, norm_add_sq_real, h, r.norm_sub_estimate m]; ring

/-- The same as an inequality. -/
theorem estimate_le (m : ℕ) {z : E} (hz : z ∈ r.upTo m) :
    ‖r.x m - r.estimate m‖ ≤ ‖r.x m - z‖ := by
  have h := r.estimate_optimal m hz
  rw [← r.norm_sub_estimate m] at h
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith [sq_nonneg ‖r.estimate m - z‖])

end Record

/-! ## C. Constant coefficients: the error settles -/

/-- From the error before one picture to the error before the next. -/
noncomputable def nextError (ρ Q R M : ℝ) : ℝ := ρ * errorAfter R M + Q

/-- The error that repeats itself, with `ρ = a²`. -/
noncomputable def settled (ρ Q R : ℝ) : ℝ :=
  (Q - (1 - ρ) * R + √((Q - (1 - ρ) * R) ^ 2 + 4 * Q * R)) / 2

/-- **The settled error** is the only positive one that repeats itself. -/
theorem settled_iff {ρ Q R M : ℝ} (hQ : 0 < Q) (hR : 0 < R) (hM : 0 < M) :
    nextError ρ Q R M = M ↔ M = settled ρ Q R := by
  set b := Q - (1 - ρ) * R with hb
  have hD : 0 < b ^ 2 + 4 * Q * R := by positivity
  have hs : √(b ^ 2 + 4 * Q * R) ^ 2 = b ^ 2 + 4 * Q * R := Real.sq_sqrt hD.le
  have hlt : |b| < √(b ^ 2 + 4 * Q * R) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by have := mul_pos hQ hR; linarith)
  have hMR : M + R ≠ 0 := by positivity
  have h1 : nextError ρ Q R M = M ↔ M ^ 2 - b * M - Q * R = 0 := by
    unfold nextError errorAfter
    rw [← sub_eq_zero, show ρ * (M * R / (M + R)) + Q - M = -(M ^ 2 - b * M - Q * R) / (M + R) by
      rw [hb]; field_simp; ring, div_eq_zero_iff]
    simp [hMR, neg_eq_zero, -neg_sub]
  rw [h1]
  unfold settled
  rw [← hb]
  constructor
  · intro h
    have h2 : (2 * M - b - √(b ^ 2 + 4 * Q * R)) * (2 * M - b + √(b ^ 2 + 4 * Q * R)) = 0 := by
      linear_combination 4 * h - hs
    rcases mul_eq_zero.1 h2 with h3 | h3
    · linarith
    · have := le_abs_self b; linarith
  · rintro rfl; linear_combination hs / 4

theorem settled_pos {ρ Q R : ℝ} (hQ : 0 < Q) (hR : 0 < R) : 0 < settled ρ Q R := by
  unfold settled
  have h : |Q - (1 - ρ) * R| < √((Q - (1 - ρ) * R) ^ 2 + 4 * Q * R) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by have := mul_pos hQ hR; linarith)
  linarith [neg_abs_le (Q - (1 - ρ) * R)]

/-- Two filters that start with different errors agree better by at least the factor `ρ` per picture. -/
theorem abs_nextError_sub_le {ρ Q R M M' : ℝ} (hρ : 0 ≤ ρ) (hR : 0 < R) (hM : 0 ≤ M) (hM' : 0 ≤ M') :
    |nextError ρ Q R M - nextError ρ Q R M'| ≤ ρ * |M - M'| := by
  have e : nextError ρ Q R M - nextError ρ Q R M' =
      ρ * ((M - M') * (R ^ 2 / ((M + R) * (M' + R)))) := by
    unfold nextError errorAfter; field_simp; ring
  have h1 : R ^ 2 / ((M + R) * (M' + R)) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith [mul_nonneg hM hM', mul_nonneg hM hR.le]
  rw [e, abs_mul, abs_of_nonneg hρ, abs_mul, abs_of_nonneg (by positivity : 0 ≤ R ^ 2 / _)]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) h1) hρ

/-- **The error settles** at least as fast as `a²ᵐ`, whatever was known at the start. -/
theorem Record.abs_errorBefore_sub_settled (r : Record E) {a Q R : ℝ} (ha : ∀ m, r.a m = a)
    (hQ' : ∀ m, r.Q m = Q) (hR' : ∀ m, r.R m = R) (hQ : 0 < Q) (m : ℕ) :
    |r.errorBefore m - settled (a ^ 2) Q R| ≤
      (a ^ 2) ^ m * |r.errorBefore 0 - settled (a ^ 2) Q R| := by
  have hR : 0 < R := hR' 0 ▸ r.R_pos 0
  have hs := settled_pos (ρ := a ^ 2) hQ hR
  induction m with
  | zero => simp
  | succ m ih =>
    have e : r.errorBefore (m + 1) = nextError (a ^ 2) Q R (r.errorBefore m) := by
      simp only [Record.errorBefore, nextError, ha, hQ', hR']
    calc _ = |nextError (a ^ 2) Q R (r.errorBefore m) -
          nextError (a ^ 2) Q R (settled (a ^ 2) Q R)| := by
            rw [e, (settled_iff (ρ := a ^ 2) hQ hR hs).2 rfl]
      _ ≤ a ^ 2 * |r.errorBefore m - settled (a ^ 2) Q R| :=
          abs_nextError_sub_le (sq_nonneg a) hR (r.errorBefore_nonneg m) hs.le
      _ ≤ a ^ 2 * ((a ^ 2) ^ m * |r.errorBefore 0 - settled (a ^ 2) Q R|) :=
          mul_le_mul_of_nonneg_left ih (sq_nonneg a)
      _ = _ := by ring

end PhyslibColdAtoms.Measurement
