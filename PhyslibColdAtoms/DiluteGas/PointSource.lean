/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.DiluteGas.GroundPositive
import PhyslibColdAtoms.DiluteGas.GroundWeak
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# The wave of a point source, rounded off at the source and cut off far away

## Overview

The function `1/|x|` satisfies `-Δ(1/|x|) = 4πδ`. Here it is rounded off within a distance `ε` of the source, by a
polynomial in `|x|²`, and it is cut off at `|x|² = 2`. The result is a test function. Its `-Δ` is a small ball of
total weight one within `ε` of the source, plus a smooth rest that does not depend on `ε`.

## Key results

* `lapR_source` : **`-Δ(source) = ball + rest`.**
* `source_le`, `slope_source_le` : bounds by `1/|x|` and `1/|x|²` that do not depend on `ε`.
* `integrable_inv_sq` : `1/|x|²` is integrable near the source.

## References

* E. H. Lieb, M. Loss, *Analysis*, 2nd ed. (2001), chapter 6.
-/

namespace PhyslibColdAtoms.DiluteGas

open MeasureTheory Finset Function Filter
open ManyAtoms (Pos gradSq partialD)
open scoped Topology ENNReal

/-! ## A. The rounded function -/

/-- Two functions that meet with the same slope. -/
lemma hasDerivAt_glue {f g f' g' : ℝ → ℝ} {b : ℝ} (hf : ∀ s ≤ b, HasDerivAt f (f' s) s)
    (hg : ∀ s, b ≤ s → HasDerivAt g (g' s) s) (h0 : f b = g b) (h1 : f' b = g' b) (s : ℝ) :
    HasDerivAt (fun s => if s ≤ b then f s else g s) (if s ≤ b then f' s else g' s) s := by
  rcases lt_trichotomy s b with h | rfl | h
  · rw [ite_eq_left h.le]
    refine (hf s h.le).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds h] with t ht using ite_eq_left (le_of_lt ht)
  · rw [ite_eq_left le_rfl, ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := s)]
    refine HasDerivWithinAt.union ?_ ?_
    · exact (hf s le_rfl).hasDerivWithinAt.congr (fun t ht => ite_eq_left ht) (ite_eq_left le_rfl)
    · rw [h1]
      refine (hg s le_rfl).hasDerivWithinAt.congr (fun t (ht : s ≤ t) => ?_) (by rw [ite_eq_left le_rfl, h0])
      rcases ht.eq_or_lt with rfl | ht
      · rw [ite_eq_left le_rfl, h0]
      · exact ite_eq_right (not_le.2 ht)
  · rw [ite_eq_right (not_le.2 h)]
    refine (hg s h.le).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds h] with t ht using ite_eq_right (not_le.2 ht)

/-- `1/√s`, rounded off for `s ≤ 1`. -/
noncomputable def rnd (s : ℝ) : ℝ := if s ≤ 1 then (15 - 10 * s + 3 * s ^ 2) / 8 else (√s)⁻¹

/-- The slope of `rnd`. -/
noncomputable def rnd' (s : ℝ) : ℝ := if s ≤ 1 then (-10 + 6 * s) / 8 else -((√s)⁻¹ / (2 * s))

/-- The second derivative of `rnd`. -/
noncomputable def rnd'' (s : ℝ) : ℝ := if s ≤ 1 then 3 / 4 else 3 * (√s)⁻¹ / (4 * s ^ 2)

lemma hasDerivAt_inv_sqrt {s : ℝ} (hs : 0 < s) : HasDerivAt (fun s => (√s)⁻¹) (-((√s)⁻¹ / (2 * s))) s := by
  have h0 := Real.sqrt_pos.2 hs
  refine ((Real.hasDerivAt_sqrt hs.ne').fun_inv h0.ne').congr_deriv ?_
  field_simp
  rw [Real.sq_sqrt hs.le]

lemma hasDerivAt_rnd (s : ℝ) : HasDerivAt rnd (rnd' s) s := by
  refine hasDerivAt_glue (f := fun s => (15 - 10 * s + 3 * s ^ 2) / 8) (f' := fun s => (-10 + 6 * s) / 8)
    (g := fun s => (√s)⁻¹) (g' := fun s => -((√s)⁻¹ / (2 * s))) (fun s _ => ?_)
    (fun s hs => hasDerivAt_inv_sqrt (by linarith)) (by norm_num) (by norm_num) s
  have h := ((((hasDerivAt_id s).const_mul 10).const_sub 15).add ((hasDerivAt_pow 2 s).const_mul 3)).div_const 8
  refine h.congr_deriv ?_
  norm_num
  ring

lemma hasDerivAt_rnd' (s : ℝ) : HasDerivAt rnd' (rnd'' s) s := by
  refine hasDerivAt_glue (f := fun s => (-10 + 6 * s) / 8) (f' := fun _ => 3 / 4)
    (g := fun s => -((√s)⁻¹ / (2 * s))) (g' := fun s => 3 * (√s)⁻¹ / (4 * s ^ 2)) (fun s _ => ?_)
    (fun s hs => ?_) (by norm_num) (by norm_num) s
  · have h := (((hasDerivAt_id s).const_mul 6).const_add (-10)).div_const 8
    refine h.congr_deriv ?_
    norm_num
  · have hs0 : 0 < s := by linarith
    have h0 := Real.sqrt_pos.2 hs0
    have h := ((hasDerivAt_inv_sqrt hs0).fun_div ((hasDerivAt_id s).const_mul 2) (by simp [hs0.ne'])).fun_neg
    refine h.congr_deriv ?_
    simp only [id]
    field_simp
    ring

lemma continuous_rnd'' : Continuous rnd'' := by
  refine continuous_if_le continuous_id continuous_const continuousOn_const ?_ ?_
  · have h : ∀ s ∈ {s : ℝ | 1 ≤ s}, 0 < s := fun s (hs : 1 ≤ s) => by linarith
    refine ContinuousOn.div (continuousOn_const.mul (Real.continuous_sqrt.continuousOn.inv₀ fun s hs =>
      (Real.sqrt_pos.2 (h s hs)).ne')) (continuousOn_const.mul (continuousOn_id.pow 2)) fun s hs => ?_
    have h1 : (0 : ℝ) < 4 * s ^ 2 := mul_pos four_pos (pow_pos (h s hs) 2)
    exact h1.ne'
  · intro s hs
    rw [show s = 1 from hs]; norm_num

/-- The Laplacian of `rnd |x|²`: a small ball. -/
lemma rnd_lap (s : ℝ) : 6 * rnd' s + 4 * s * rnd'' s = -(15 / 2 * max (1 - s) 0) := by
  rw [rnd', rnd'']
  split_ifs with h
  · rw [max_eq_left (by linarith)]
    ring
  · push Not at h
    have h0 := Real.sqrt_pos.2 (by linarith : 0 < s)
    rw [max_eq_right (by linarith)]
    field_simp
    ring

lemma contDiff_two_of_deriv {f f' f'' : ℝ → ℝ} (h1 : ∀ s, HasDerivAt f (f' s) s)
    (h2 : ∀ s, HasDerivAt f' (f'' s) s) (h3 : Continuous f'') : ContDiff ℝ 2 f := by
  have e1 : deriv f = f' := funext fun s => (h1 s).deriv
  have e2 : deriv f' = f'' := funext fun s => (h2 s).deriv
  have c1 : ContDiff ℝ 1 f' := contDiff_one_iff_deriv.2 ⟨fun s => (h2 s).differentiableAt, e2 ▸ h3⟩
  exact contDiff_succ_iff_deriv.2 ⟨fun s => (h1 s).differentiableAt, by simp, e1 ▸ c1⟩

lemma inv_sqrt_ge_one {s : ℝ} (hs : 0 < s) (h1 : s ≤ 1) : 1 ≤ (√s)⁻¹ :=
  (one_le_inv₀ (Real.sqrt_pos.2 hs)).2 (Real.sqrt_le_one.2 h1)

lemma rnd_nonneg (s : ℝ) : 0 ≤ rnd s := by
  rw [rnd]
  split_ifs with h
  · nlinarith [sq_nonneg (s - 1)]
  · exact inv_nonneg.2 (Real.sqrt_nonneg _)

lemma rnd_le {s : ℝ} (hs : 0 < s) : rnd s ≤ 2 * (√s)⁻¹ := by
  rw [rnd]
  split_ifs with h
  · have := inv_sqrt_ge_one hs h
    nlinarith
  · have := inv_nonneg.2 (Real.sqrt_nonneg s)
    linarith

lemma abs_rnd'_le {s : ℝ} (hs : 0 < s) : |rnd' s| ≤ 2 * ((√s)⁻¹ / s) := by
  have h0 := inv_pos.2 (Real.sqrt_pos.2 hs)
  rw [rnd']
  split_ifs with h
  · have h1 := inv_sqrt_ge_one hs h
    have h2 : 1 ≤ (√s)⁻¹ / s := by
      rw [le_div_iff₀ hs]; linarith
    rw [abs_le]
    constructor <;> linarith
  · rw [abs_neg, abs_of_pos (by positivity)]
    have : (√s)⁻¹ / (2 * s) = (√s)⁻¹ / s / 2 := by field_simp
    have h2 : 0 < (√s)⁻¹ / s := by positivity
    linarith

/-! ## B. The rounded function at the scale `ε`, and the cut-off -/

/-- `1/√s`, rounded off for `s ≤ ε²`. -/
noncomputable def rndAt (ε s : ℝ) : ℝ := ε⁻¹ * rnd (s / ε ^ 2)

/-- The slope of `rndAt`. -/
noncomputable def rndAt' (ε s : ℝ) : ℝ := (ε ^ 3)⁻¹ * rnd' (s / ε ^ 2)

/-- The second derivative of `rndAt`. -/
noncomputable def rndAt'' (ε s : ℝ) : ℝ := (ε ^ 5)⁻¹ * rnd'' (s / ε ^ 2)

section Scale

variable {ε : ℝ} (hε : 0 < ε)
include hε

lemma hasDerivAt_rndAt (s : ℝ) : HasDerivAt (rndAt ε) (rndAt' ε s) s := by
  have h1 : HasDerivAt (fun s : ℝ => s / ε ^ 2) (1 / ε ^ 2) s := (hasDerivAt_id s).div_const (ε ^ 2)
  have h := (HasDerivAt.comp (h := fun s : ℝ => s / ε ^ 2) s (hasDerivAt_rnd (s / ε ^ 2)) h1).const_mul ε⁻¹
  refine h.congr_deriv ?_
  rw [rndAt']
  field_simp

lemma hasDerivAt_rndAt' (s : ℝ) : HasDerivAt (rndAt' ε) (rndAt'' ε s) s := by
  have h1 : HasDerivAt (fun s : ℝ => s / ε ^ 2) (1 / ε ^ 2) s := (hasDerivAt_id s).div_const (ε ^ 2)
  have h := (HasDerivAt.comp (h := fun s : ℝ => s / ε ^ 2) s (hasDerivAt_rnd' (s / ε ^ 2)) h1).const_mul (ε ^ 3)⁻¹
  refine h.congr_deriv ?_
  rw [rndAt'']
  field_simp

omit hε in
lemma continuous_rndAt'' : Continuous (rndAt'' ε) :=
  continuous_const.mul (continuous_rnd''.comp (continuous_id.div_const _))

lemma sqrt_div_sq (s : ℝ) : (√(s / ε ^ 2))⁻¹ = ε * (√s)⁻¹ := by
  rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hε.le, inv_div, div_eq_mul_inv]

/-- Away from the source, nothing is rounded off. -/
lemma rndAt_eq {s : ℝ} (hs : ε ^ 2 ≤ s) : rndAt ε s = (√s)⁻¹ ∧ rndAt' ε s = -((√s)⁻¹ / (2 * s)) := by
  have h2 : 0 < ε ^ 2 := by positivity
  have hs0 : 0 < s := h2.trans_le hs
  have h1 : 1 ≤ s / ε ^ 2 := (one_le_div h2).2 hs
  have e1 : rnd (s / ε ^ 2) = (√(s / ε ^ 2))⁻¹ := by
    rw [rnd]
    split_ifs with h
    · rw [le_antisymm h h1]; norm_num
    · rfl
  have e2 : rnd' (s / ε ^ 2) = -((√(s / ε ^ 2))⁻¹ / (2 * (s / ε ^ 2))) := by
    rw [rnd']
    split_ifs with h
    · rw [le_antisymm h h1]; norm_num
    · rfl
  rw [rndAt, rndAt', e1, e2, sqrt_div_sq hε]
  constructor <;> field_simp

lemma rndAt_nonneg (s : ℝ) : 0 ≤ rndAt ε s := mul_nonneg (inv_nonneg.2 hε.le) (rnd_nonneg _)

lemma rndAt_le {s : ℝ} (hs : 0 < s) : rndAt ε s ≤ 2 * (√s)⁻¹ := by
  have h := mul_le_mul_of_nonneg_left (rnd_le (by positivity : 0 < s / ε ^ 2)) (inv_nonneg.2 hε.le)
  rw [sqrt_div_sq hε] at h
  refine h.trans_eq ?_
  field_simp

lemma abs_rndAt'_le {s : ℝ} (hs : 0 < s) : |rndAt' ε s| ≤ 2 * ((√s)⁻¹ / s) := by
  have h := mul_le_mul_of_nonneg_left (abs_rnd'_le (by positivity : 0 < s / ε ^ 2))
    (by positivity : 0 ≤ (ε ^ 3)⁻¹)
  rw [sqrt_div_sq hε] at h
  rw [rndAt', abs_mul, abs_of_pos (by positivity : 0 < (ε ^ 3)⁻¹)]
  refine h.trans_eq ?_
  field_simp

lemma rndAt_lap (s : ℝ) : 6 * rndAt' ε s + 4 * s * rndAt'' ε s =
    -((ε ^ 3)⁻¹ * (15 / 2 * max (1 - s / ε ^ 2) 0)) := by
  rw [← mul_neg, ← rnd_lap, rndAt', rndAt'']
  field_simp

end Scale

/-- The cut-off as a function of `s = |x|²`: one for `s ≤ 1`, zero for `s ≥ 2`. -/
noncomputable def cutAt (s : ℝ) : ℝ := Real.smoothTransition (2 - s)

lemma contDiff_cutAt {n : ℕ∞} : ContDiff ℝ n cutAt :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

lemma cutAt_nonneg (s : ℝ) : 0 ≤ cutAt s := Real.smoothTransition.nonneg _
lemma cutAt_le_one (s : ℝ) : cutAt s ≤ 1 := Real.smoothTransition.le_one _
lemma cutAt_one {s : ℝ} (hs : s ≤ 1) : cutAt s = 1 := Real.smoothTransition.one_of_one_le (by linarith)
lemma cutAt_zero {s : ℝ} (hs : 2 ≤ s) : cutAt s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)

lemma contDiff_deriv_cutAt {n : ℕ∞} : ContDiff ℝ n (deriv cutAt) :=
  (contDiff_infty_iff_deriv.1 (contDiff_cutAt (n := ⊤))).2.of_le (by exact_mod_cast le_top)

lemma contDiff_deriv2_cutAt {n : ℕ∞} : ContDiff ℝ n (deriv (deriv cutAt)) :=
  (contDiff_infty_iff_deriv.1 (contDiff_deriv_cutAt (n := ⊤))).2.of_le (by exact_mod_cast le_top)

lemma hasDerivAt_cutAt (s : ℝ) : HasDerivAt cutAt (deriv cutAt s) s :=
  ((contDiff_cutAt (n := 1)).differentiable one_ne_zero s).hasDerivAt

lemma hasDerivAt_deriv_cutAt (s : ℝ) : HasDerivAt (deriv cutAt) (deriv (deriv cutAt) s) s :=
  ((contDiff_deriv_cutAt (n := 1)).differentiable one_ne_zero s).hasDerivAt

/-- The derivatives of the cut-off vanish near the source and far away. -/
lemma deriv_cutAt_eq_zero {s : ℝ} (hs : s < 1 ∨ 2 < s) : deriv cutAt s = 0 ∧ deriv (deriv cutAt) s = 0 := by
  have h : ∀ᶠ t in 𝓝 s, deriv cutAt t = 0 := by
    have h1 : ∀ᶠ t in 𝓝 s, t < 1 ∨ 2 < t :=
      hs.elim (fun h => (gt_mem_nhds h).mono fun _ => Or.inl) fun h => (lt_mem_nhds h).mono fun _ => Or.inr
    filter_upwards [h1] with t ht
    rcases ht with ht | ht
    · have : cutAt =ᶠ[𝓝 t] fun _ => 1 := by filter_upwards [gt_mem_nhds ht] with r hr using cutAt_one (le_of_lt hr)
      rw [this.deriv_eq, deriv_const]
    · have : cutAt =ᶠ[𝓝 t] fun _ => 0 := by filter_upwards [lt_mem_nhds ht] with r hr using cutAt_zero (le_of_lt hr)
      rw [this.deriv_eq, deriv_const]
  refine ⟨h.self_of_nhds, ?_⟩
  have h2 : deriv cutAt =ᶠ[𝓝 s] fun _ => 0 := h
  rw [h2.deriv_eq, deriv_const]

lemma exists_deriv_cutAt_le : ∃ Z, 0 ≤ Z ∧ ∀ s, |deriv cutAt s| ≤ Z := by
  have hc : HasCompactSupport (deriv cutAt) := HasCompactSupport.intro (isCompact_Icc (a := (1 : ℝ)) (b := 2))
    fun s hs => (deriv_cutAt_eq_zero (by
      by_contra h
      push Not at h
      exact hs ⟨h.1, h.2⟩)).1
  obtain ⟨C, hC⟩ := (contDiff_deriv_cutAt (n := 0)).continuous.bounded_above_of_compact_support hc
  exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩

/-! ## C. The source in space -/

/-- The weight of the small ball. -/
noncomputable def ballWeight (x : Pos 3) : ℝ := 15 / 2 * max (1 - sqDist x) 0

lemma continuous_ballWeight : Continuous ballWeight :=
  continuous_const.mul ((continuous_const.sub (contDiff_sqDist (n := 1)).continuous).max continuous_const)

lemma ballWeight_nonneg (x : Pos 3) : 0 ≤ ballWeight x := mul_nonneg (by norm_num) (le_max_right _ _)

lemma norm_sq_le_sqDist (x : Pos 3) : ‖x‖ ^ 2 ≤ sqDist x := by
  rw [sqDist, ← eucl_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_eucl x) 2

lemma abs_apply_le (x : Pos 3) (a : Fin 3) : |x a| ≤ √(sqDist x) := by
  refine Real.abs_le_sqrt ?_
  exact single_le_sum (f := fun a => x a ^ 2) (fun _ _ => sq_nonneg _) (mem_univ a)

lemma sqDist_pos {x : Pos 3} (hx : x ≠ 0) : 0 < sqDist x :=
  (pow_pos (norm_pos_iff.2 hx) 2).trans_le (norm_sq_le_sqDist x)

/-- A function of `|x|²` that vanishes for `|x|² > 2` has compact support. -/
lemma compactSupport_of_sqDist {f : Pos 3 → ℝ} (h : ∀ x, 2 < sqDist x → f x = 0) : HasCompactSupport f := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Pos 3) 2) fun x hx => h x ?_
  rw [mem_closedBall_zero_iff, not_le] at hx
  nlinarith [norm_sq_le_sqDist x]

lemma compactSupport_ballWeight : HasCompactSupport ballWeight :=
  compactSupport_of_sqDist fun x hx => by rw [ballWeight, max_eq_right (by linarith), mul_zero]

/-- The total weight of the ball; its value is `4π`, which is not needed. -/
noncomputable def sourceMass : ℝ := ∫ x, ballWeight x

lemma sourceMass_pos : 0 < sourceMass :=
  continuous_ballWeight.integral_pos_of_hasCompactSupport_nonneg_ne_zero compactSupport_ballWeight
    ballWeight_nonneg (x := 0) (by simp [ballWeight, sqDist])

/-- The wave of a point source, rounded off within `ε` and cut off. -/
noncomputable def source (ε : ℝ) (x : Pos 3) : ℝ := sourceMass⁻¹ * (cutAt (sqDist x) * rndAt ε (sqDist x))

/-- The small ball of weight one. -/
noncomputable def smallBall (ε : ℝ) (x : Pos 3) : ℝ :=
  sourceMass⁻¹ * ((ε ^ 3)⁻¹ * (15 / 2 * max (1 - sqDist x / ε ^ 2) 0))

/-- What the cut-off leaves, as a function of `s = |x|²`. -/
noncomputable def restAt (s : ℝ) : ℝ :=
  -(sourceMass⁻¹ * ((√s)⁻¹ * (2 * deriv cutAt s + 4 * s * deriv (deriv cutAt) s)))

/-- What the cut-off leaves. -/
noncomputable def rest (x : Pos 3) : ℝ := restAt (sqDist x)

/-- The slope of the source, as a function of `s = |x|²`. -/
noncomputable def sourceSlope (ε s : ℝ) : ℝ := sourceMass⁻¹ * (deriv cutAt s * rndAt ε s + cutAt s * rndAt' ε s)

/-- The second derivative of the source, as a function of `s = |x|²`. -/
noncomputable def sourceCurv (ε s : ℝ) : ℝ := sourceMass⁻¹ *
  (deriv (deriv cutAt) s * rndAt ε s + 2 * (deriv cutAt s * rndAt' ε s) + cutAt s * rndAt'' ε s)

section Source

variable {ε : ℝ} (hε : 0 < ε)
include hε

lemma hasDerivAt_source (s : ℝ) :
    HasDerivAt (fun s => sourceMass⁻¹ * (cutAt s * rndAt ε s)) (sourceSlope ε s) s :=
  ((hasDerivAt_cutAt s).mul (hasDerivAt_rndAt hε s)).const_mul _

lemma hasDerivAt_sourceSlope (s : ℝ) : HasDerivAt (sourceSlope ε) (sourceCurv ε s) s := by
  have h := (((hasDerivAt_deriv_cutAt s).mul (hasDerivAt_rndAt hε s)).add
    ((hasDerivAt_cutAt s).mul (hasDerivAt_rndAt' hε s))).const_mul sourceMass⁻¹
  refine h.congr_deriv ?_
  rw [sourceCurv]
  ring

lemma continuous_rndAt : Continuous (rndAt ε) :=
  continuous_iff_continuousAt.2 fun s => (hasDerivAt_rndAt hε s).continuousAt

lemma continuous_rndAt' : Continuous (rndAt' ε) :=
  continuous_iff_continuousAt.2 fun s => (hasDerivAt_rndAt' hε s).continuousAt

lemma continuous_sourceCurv : Continuous (sourceCurv ε) := by
  have c0 := (contDiff_cutAt (n := 0)).continuous
  have c1 := (contDiff_deriv_cutAt (n := 0)).continuous
  have c2 := (contDiff_deriv2_cutAt (n := 0)).continuous
  exact continuous_const.mul (((c2.mul (continuous_rndAt hε)).add
    (continuous_const.mul (c1.mul (continuous_rndAt' hε)))).add (c0.mul continuous_rndAt''))

lemma isTest_source : IsTest (source ε) where
  smooth := (contDiff_two_of_deriv (hasDerivAt_source hε) (hasDerivAt_sourceSlope hε)
    (continuous_sourceCurv hε)).comp contDiff_sqDist
  support := compactSupport_of_sqDist fun x hx => by rw [source, cutAt_zero hx.le, zero_mul, mul_zero]

/-- **The source solves `-Δ(source) = ball + rest`**, with a rest that does not depend on `ε`. -/
lemma lapR_source (h1 : ε ≤ 1) (y x : Pos 3) :
    lapR (fun x => source ε (x - y)) x = -(smallBall ε (x - y) + rest (x - y)) := by
  rw [show (fun x => source ε (x - y)) = fun x => (fun s => sourceMass⁻¹ * (cutAt s * rndAt ε s)) (sqDist (x - y))
    from rfl, lapR_radial (hasDerivAt_source hε) (hasDerivAt_sourceSlope hε), smallBall, rest]
  set s := sqDist (x - y) with hs
  have hs0 : 0 ≤ s := sqDist_nonneg _
  have hl := rndAt_lap hε s
  have e2 : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le h1
  have e1 : cutAt s * ((ε ^ 3)⁻¹ * (15 / 2 * max (1 - s / ε ^ 2) 0)) = (ε ^ 3)⁻¹ * (15 / 2 * max (1 - s / ε ^ 2) 0) := by
    rcases le_or_gt s 1 with h | h
    · rw [cutAt_one h, one_mul]
    · have : 1 ≤ s / ε ^ 2 := (one_le_div (by positivity)).2 (e2.trans h.le)
      rw [max_eq_right (by linarith)]
      ring
  have e3 : 6 * (deriv cutAt s * rndAt ε s) + 4 * s * (deriv (deriv cutAt) s * rndAt ε s) +
      8 * s * (deriv cutAt s * rndAt' ε s) = (√s)⁻¹ * (2 * deriv cutAt s + 4 * s * deriv (deriv cutAt) s) := by
    rcases lt_or_ge s 1 with h | h
    · obtain ⟨d1, d2⟩ := deriv_cutAt_eq_zero (Or.inl h)
      rw [d1, d2]; ring
    · obtain ⟨d1, d2⟩ := rndAt_eq hε (e2.trans h)
      rw [d1, d2]
      have : 0 < s := by linarith
      field_simp
      ring
  rw [restAt, sourceSlope, sourceCurv, ← e1, ← e3]
  linear_combination sourceMass⁻¹ * cutAt s * hl

end Source

lemma contDiff_restAt : ContDiff ℝ 2 restAt := by
  rw [contDiff_iff_contDiffAt]
  intro s
  rcases lt_or_ge s 1 with h | h
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds h] with t ht
    obtain ⟨d1, d2⟩ := deriv_cutAt_eq_zero (Or.inl ht)
    rw [restAt, d1, d2]; ring
  · have h0 : 0 < s := by linarith
    have c1 : ContDiffAt ℝ 2 (deriv cutAt) s := (contDiff_deriv_cutAt (n := 2)).contDiffAt
    have c2 : ContDiffAt ℝ 2 (deriv (deriv cutAt)) s := (contDiff_deriv2_cutAt (n := 2)).contDiffAt
    have c3 : ContDiffAt ℝ 2 (fun s => (√s)⁻¹) s :=
      ((contDiffAt_id (x := s)).sqrt h0.ne').inv (Real.sqrt_pos.2 h0).ne'
    exact (contDiffAt_const.mul (c3.mul ((contDiffAt_const.mul c1).add
      ((contDiffAt_const.mul contDiffAt_id).mul c2)))).neg

lemma isTest_rest : IsTest rest where
  smooth := contDiff_restAt.comp contDiff_sqDist
  support := compactSupport_of_sqDist fun x hx => by
    obtain ⟨d1, d2⟩ := deriv_cutAt_eq_zero (Or.inr hx)
    rw [rest, restAt, d1, d2]; ring

/-! ## D. The small ball -/

section Ball

variable {ε : ℝ} (hε : 0 < ε)
include hε

lemma smallBall_eq (x : Pos 3) : smallBall ε x = sourceMass⁻¹ * ((ε ^ 3)⁻¹ * ballWeight (ε⁻¹ • x)) := by
  have : sqDist (ε⁻¹ • x) = sqDist x / ε ^ 2 := by
    rw [sqDist, sqDist, sum_div]
    refine sum_congr rfl fun a _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
  rw [smallBall, ballWeight, this]

lemma continuous_smallBall : Continuous (smallBall ε) := by
  rw [funext (smallBall_eq hε)]
  exact continuous_const.mul (continuous_const.mul (continuous_ballWeight.comp (continuous_const_smul _)))

lemma smallBall_nonneg (x : Pos 3) : 0 ≤ smallBall ε x := by
  rw [smallBall_eq hε]
  exact mul_nonneg (inv_nonneg.2 sourceMass_pos.le) (mul_nonneg (by positivity) (ballWeight_nonneg _))

lemma smallBall_le (x : Pos 3) : smallBall ε x ≤ sourceMass⁻¹ * ((ε ^ 3)⁻¹ * (15 / 2)) := by
  rw [smallBall]
  have : 0 ≤ sqDist x / ε ^ 2 := div_nonneg (sqDist_nonneg _) (sq_nonneg _)
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (inv_nonneg.2 sourceMass_pos.le)
  have h : max (1 - sqDist x / ε ^ 2) 0 ≤ 1 := max_le (by linarith) zero_le_one
  linarith

lemma smallBall_eq_zero {x : Pos 3} (hx : ε < ‖x‖) : smallBall ε x = 0 := by
  have h1 : ε ^ 2 ≤ sqDist x := (pow_le_pow_left₀ hε.le hx.le 2).trans (norm_sq_le_sqDist x)
  have : 1 ≤ sqDist x / ε ^ 2 := (one_le_div (by positivity)).2 h1
  rw [smallBall, max_eq_right (by linarith)]
  ring

lemma compactSupport_smallBall : HasCompactSupport (smallBall ε) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Pos 3) ε) fun x hx => smallBall_eq_zero hε (by
    rwa [mem_closedBall_zero_iff, not_le] at hx)

lemma integral_smallBall : ∫ x, smallBall ε x = 1 := by
  simp only [smallBall_eq hε]
  rw [integral_const_mul, integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume ballWeight hε.le,
    ← sourceMass, smul_eq_mul]
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have := sourceMass_pos
  field_simp

end Ball

/-! ## E. Bounds near the source -/

/-- `1/|x|²` within the cut-off. -/
noncomputable def invSq (x : Pos 3) : ℝ := if sqDist x ≤ 2 then (sqDist x)⁻¹ else 0

lemma invSq_nonneg (x : Pos 3) : 0 ≤ invSq x := by
  rw [invSq]; split_ifs
  · exact inv_nonneg.2 (sqDist_nonneg _)
  · exact le_rfl

lemma measurable_invSq : Measurable invSq :=
  Measurable.ite (measurableSet_le (contDiff_sqDist (n := 1)).continuous.measurable measurable_const)
    (contDiff_sqDist (n := 1)).continuous.measurable.inv measurable_const

/-- `1/|x|²` is integrable near the source. -/
lemma integrable_invSq : Integrable invSq := by
  have h1 : Integrable fun x : Pos 3 => (Set.Ioc (0 : ℝ) 2).indicator (fun r => (r ^ 2)⁻¹) ‖x‖ := by
    rw [integrable_fun_norm_addHaar volume (f := (Set.Ioc (0 : ℝ) 2).indicator fun r => (r ^ 2)⁻¹)]
    have h2 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioc 0 2) := integrableOn_const (by simp)
    have h3 : Integrable ((Set.Ioc (0 : ℝ) 2).indicator fun _ => (1 : ℝ)) := h2.integrable_indicator measurableSet_Ioc
    refine h3.integrableOn.congr_fun (fun r (hr : 0 < r) => ?_) measurableSet_Ioi
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, smul_eq_mul]
    by_cases h : r ∈ Set.Ioc (0 : ℝ) 2
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      field_simp
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
  refine h1.mono' measurable_invSq.aestronglyMeasurable ?_
  have h0 : ∀ᵐ x : Pos 3, x ≠ 0 := by simp [ae_iff, measure_singleton]
  filter_upwards [h0] with x hx
  have hn := norm_pos_iff.2 hx
  have h2 := norm_sq_le_sqDist x
  rw [Real.norm_of_nonneg (invSq_nonneg x), invSq]
  split_ifs with h
  · have h3 : ‖x‖ ∈ Set.Ioc (0 : ℝ) 2 := ⟨hn, by nlinarith⟩
    rw [Set.indicator_of_mem h3]
    exact inv_anti₀ (by positivity) h2
  · exact Set.indicator_nonneg (fun r _ => by positivity) _

/-- The wave of the point source itself, cut off. -/
noncomputable def source₀ (x : Pos 3) : ℝ := sourceMass⁻¹ * (cutAt (sqDist x) * (√(sqDist x))⁻¹)

/-- The slope of the wave of the point source itself. -/
noncomputable def slope₀ (a : Fin 3) (x : Pos 3) : ℝ := 2 * x a * (sourceMass⁻¹ *
  (deriv cutAt (sqDist x) * (√(sqDist x))⁻¹ + cutAt (sqDist x) * -((√(sqDist x))⁻¹ / (2 * sqDist x))))

lemma fderiv_source {ε : ℝ} (hε : 0 < ε) (y x : Pos 3) (a : Fin 3) :
    fderiv ℝ (fun x => source ε (x - y)) x (Pi.single a 1) = 2 * (x a - y a) * sourceSlope ε (sqDist (x - y)) :=
  fderiv_radial (hasDerivAt_source hε _) a

lemma source_nonneg {ε : ℝ} (hε : 0 < ε) (x : Pos 3) : 0 ≤ source ε x :=
  mul_nonneg (inv_nonneg.2 sourceMass_pos.le) (mul_nonneg (cutAt_nonneg _) (rndAt_nonneg hε _))

/-- Away from the source, nothing is rounded off. -/
lemma source_eq {ε : ℝ} (hε : 0 < ε) {x : Pos 3} (hx : ε ^ 2 ≤ sqDist x) : source ε x = source₀ x ∧
    ∀ a, 2 * x a * sourceSlope ε (sqDist x) = slope₀ a x := by
  obtain ⟨h1, h2⟩ := rndAt_eq hε hx
  exact ⟨by rw [source, source₀, h1], fun a => by rw [sourceSlope, slope₀, h1, h2]⟩

/-- **Bounds that do not depend on `ε`.** -/
lemma exists_source_le : ∃ C, 0 ≤ C ∧ (∀ ε > 0, ∀ x ≠ 0, source ε x ^ 2 ≤ C * invSq x ∧ source ε x ≤ C * invSq x ∧
    ∀ a, |2 * x a * sourceSlope ε (sqDist x)| ≤ C * invSq x) := by
  obtain ⟨Z, hZ0, hZ⟩ := exists_deriv_cutAt_le
  have hm := sourceMass_pos
  set k := sourceMass⁻¹ with hk
  have hk0 : 0 < k := inv_pos.2 hm
  refine ⟨4 * k ^ 2 + 4 * k + k * (8 * Z + 4), by positivity, fun ε hε x hx => ?_⟩
  have hs := sqDist_pos hx
  set s := sqDist x with hsd
  have hr := Real.sqrt_pos.2 hs
  have hr2 := Real.sq_sqrt hs.le
  rw [invSq, source, sourceSlope, ← hsd, ← hk]
  split_ifs with h
  · set r := √s with hrd
    have p0 := rndAt_nonneg hε s
    have p1 := rndAt_le hε hs
    have p2 := abs_rndAt'_le hε hs
    rw [← hrd] at p1 p2
    have c0 := cutAt_nonneg s
    have c1 := cutAt_le_one s
    have q0 : 0 ≤ cutAt s * rndAt ε s := mul_nonneg c0 p0
    have q1 : cutAt s * rndAt ε s ≤ 2 * r⁻¹ := (mul_le_of_le_one_left p0 c1).trans p1
    have hsi : 0 < s⁻¹ := inv_pos.2 hs
    have e1 : r⁻¹ ^ 2 = s⁻¹ := by rw [inv_pow, hr2]
    have e2 : r⁻¹ ≤ 2 * s⁻¹ := by
      rw [← e1]
      have h1 : r ≤ 2 := by nlinarith
      have h2 : 2⁻¹ ≤ r⁻¹ := inv_anti₀ hr h1
      nlinarith [inv_pos.2 hr]
    refine ⟨?_, ?_, fun a => ?_⟩
    · have h1 := pow_le_pow_left₀ q0 q1 2
      have h2 : (2 * r⁻¹) ^ 2 = 4 * s⁻¹ := by rw [mul_pow, e1]; norm_num
      rw [h2] at h1
      have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg k)
      have h4 : 0 ≤ (4 * k + k * (8 * Z + 4)) * s⁻¹ := by positivity
      linarith
    · have h3 := mul_le_mul_of_nonneg_left (q1.trans (mul_le_mul_of_nonneg_left e2 two_pos.le)) hk0.le
      have h4 : 0 ≤ (4 * k ^ 2 + k * (8 * Z + 4)) * s⁻¹ := by positivity
      linarith
    · have h1 : |deriv cutAt s * rndAt ε s + cutAt s * rndAt' ε s| ≤ Z * (2 * r⁻¹) + 2 * (r⁻¹ / s) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_nonneg p0]
          exact mul_le_mul (hZ s) p1 p0 hZ0
        · rw [abs_mul, abs_of_nonneg c0]
          exact (mul_le_of_le_one_left (abs_nonneg _) c1).trans p2
      have h2 : |2 * x a| ≤ 2 * r := by
        rw [abs_mul, abs_two]
        exact mul_le_mul_of_nonneg_left (abs_apply_le x a) two_pos.le
      rw [abs_mul, abs_mul k, abs_of_pos hk0]
      have h3 := mul_le_mul h2 (mul_le_mul_of_nonneg_left h1 hk0.le) (by positivity) (by positivity)
      refine h3.trans ?_
      have h5 : 2 * r * (k * (Z * (2 * r⁻¹) + 2 * (r⁻¹ / s))) = k * (4 * Z + 4 * s⁻¹) := by
        field_simp
        ring
      rw [h5]
      have h6 : 1 ≤ 2 * s⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hs]; linarith
      have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ k * (4 * Z))
      have h8 : 0 ≤ (4 * k ^ 2 + 4 * k) * s⁻¹ := by positivity
      linarith
  · push Not at h
    obtain ⟨d1, -⟩ := deriv_cutAt_eq_zero (Or.inr h)
    simp [cutAt_zero h.le, d1]

end PhyslibColdAtoms.DiluteGas
