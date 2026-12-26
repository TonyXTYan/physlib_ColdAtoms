/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.MeanFlight
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Smooth waves that reach far out

## Overview

The energy of two atoms is given on smooth functions that are zero except on a bounded region beyond the core. Here it is
extended to smooth waves that reach far out, if the wave, its slopes and its curvature are square integrable and it is
zero near the core: cut off at larger and larger distances they come close to the whole wave together with their energy.

## Key results

* `laplacian_product` : the curvature of a product.
* `tendsto_toLp_of_eventually_eq` : functions that reach their limit at every place, below a square-integrable bound.
* `LongTail.resolvent_smooth` : **the inverse of the energy undoes `-Δ + U` on such a wave**.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter Laplacian
open scoped Topology ContDiff

/-! ## A. Products -/

section Product

variable {f g : Space3 → ℂ}

lemma fderiv_product (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x v : Space3) :
    fderiv ℝ (fun y => f y * g y) x v = f x * fderiv ℝ g x v + fderiv ℝ f x v * g x := by
  have h1 : HasFDerivAt (fun y => f y * g y) (f x • fderiv ℝ g x + g x • fderiv ℝ f x) x :=
    ((hf.differentiable (by simp)) x).hasFDerivAt.mul ((hg.differentiable (by simp)) x).hasFDerivAt
  rw [h1.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]; ring

/-- **The curvature of a product.** -/
lemma laplacian_product (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Space3) :
    (Δ fun y => f y * g y) x = f x * (Δ g) x + 2 * ∑ i, fderiv ℝ f x (axis i) * fderiv ℝ g x (axis i) + (Δ f) x * g x := by
  rw [laplacian_axes' (hf.mul hg), laplacian_axes' hf, laplacian_axes' hg, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hf1 := contDiff_along hf (axis i)
  have hg1 := contDiff_along hg (axis i)
  rw [show (fun y => fderiv ℝ (fun y => f y * g y) y (axis i)) = fun y => f y * fderiv ℝ g y (axis i) + fderiv ℝ f y (axis i) * g y from
    funext fun y => fderiv_product hf hg y _]
  have h1 : HasFDerivAt (fun y => f y * fderiv ℝ g y (axis i)) _ x := (((hf.mul hg1).differentiable (by simp)) x).hasFDerivAt
  have h2 : HasFDerivAt (fun y => fderiv ℝ f y (axis i) * g y) _ x := (((hf1.mul hg).differentiable (by simp)) x).hasFDerivAt
  have h3 : HasFDerivAt (fun y => f y * fderiv ℝ g y (axis i) + fderiv ℝ f y (axis i) * g y) _ x := h1.add h2
  rw [h3.fderiv, add_apply, fderiv_product hf hg1, fderiv_product hf1 hg]
  ring

/-- A function of a scaled place. -/
lemma along_scaled (hf : ContDiff ℝ ∞ f) (a : ℝ) (x v : Space3) : fderiv ℝ (fun y => f (a • y)) x v = a * fderiv ℝ f (a • x) v := by
  have h1 : HasFDerivAt (fun y : Space3 => a • y) (a • ContinuousLinearMap.id ℝ Space3) x := (hasFDerivAt_id x).const_smul a
  have h2 : HasFDerivAt (fun y => f (a • y)) ((fderiv ℝ f (a • x)).comp (a • ContinuousLinearMap.id ℝ Space3)) x :=
    HasFDerivAt.comp x ((hf.differentiable (by simp)) (a • x)).hasFDerivAt h1
  rw [h2.fderiv]; simp

lemma laplacian_scaled (hf : ContDiff ℝ ∞ f) (a : ℝ) (x : Space3) : (Δ fun y => f (a • y)) x = (a : ℂ) ^ 2 * (Δ f) (a • x) := by
  have hs : ContDiff ℝ ∞ fun y : Space3 => f (a • y) := hf.comp (contDiff_const_smul a)
  rw [laplacian_axes' hs, laplacian_axes' hf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hf1 := contDiff_along hf (axis i)
  rw [show (fun y => fderiv ℝ (fun y => f (a • y)) y (axis i)) = fun y => (a : ℂ) * (fun z => fderiv ℝ f z (axis i)) (a • y) from
    funext fun y => along_scaled hf a y _]
  have h1 : DifferentiableAt ℝ (fun y => (fun z => fderiv ℝ f z (axis i)) (a • y)) x := ((hf1.comp (contDiff_const_smul a)).differentiable (by simp)) x
  rw [fderiv_const_mul h1, smul_apply, along_scaled hf1, smul_eq_mul]
  ring

end Product

/-! ## B. Cutting a wave off far out -/

/-- One up to the distance `1`, zero beyond `2`, and smooth. -/
noncomputable def farBump : ContDiffBump (0 : Space3) := ⟨1, 2, one_pos, one_lt_two⟩

/-- One up to the distance `n + 1` and zero beyond twice that. -/
noncomputable def farCut (n : ℕ) (x : Space3) : ℂ := (farBump (((n : ℝ) + 1)⁻¹ • x) : ℝ)

private lemma smooth_bump : ContDiff ℝ ∞ fun x : Space3 => ((farBump x : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp farBump.contDiff

private lemma compact_bump : HasCompactSupport fun x : Space3 => ((farBump x : ℝ) : ℂ) := farBump.hasCompactSupport.comp_left (g := ((↑) : ℝ → ℂ)) (by simp)

lemma smooth_farCut (n : ℕ) : ContDiff ℝ ∞ (farCut n) := smooth_bump.comp (contDiff_const_smul _)

lemma farCut_facts (n : ℕ) (x : Space3) : ‖farCut n x - 1‖ ≤ 1 ∧ ‖farCut n x‖ ≤ 1 := by
  have h1 := farBump.nonneg (x := ((n : ℝ) + 1)⁻¹ • x)
  have h2 := farBump.le_one (x := ((n : ℝ) + 1)⁻¹ • x)
  constructor
  · rw [farCut, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
  · rw [farCut, Complex.norm_real, Real.norm_of_nonneg h1]; exact h2

lemma compact_farCut (n : ℕ) : HasCompactSupport (farCut n) :=
  compact_bump.comp_smul (c := ((n : ℝ) + 1)⁻¹) (by positivity)

/-- Around every place it is one in the end. -/
lemma farCut_eq_one (x : Space3) : ∀ᶠ n : ℕ in atTop, farCut n =ᶠ[𝓝 x] fun _ => 1 := by
  filter_upwards [eventually_ge_atTop ⌈‖x‖⌉₊] with n hn
  have h1 : ‖x‖ < (n : ℝ) + 1 := (Nat.ceil_le.1 hn).trans_lt (lt_add_one _)
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h1] with y hy
  have hy' : ‖y‖ < (n : ℝ) + 1 := hy
  rw [farCut, farBump.one_of_mem_closedBall, Complex.ofReal_one]
  rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
  change ‖y‖ ≤ ((n : ℝ) + 1) * 1
  linarith

/-- One bound for its slopes and its curvature. -/
lemma exists_farCut_bound : ∃ B, 0 ≤ B ∧ ∀ n x, (∀ i, ‖fderiv ℝ (farCut n) x (axis i)‖ ≤ B) ∧ ‖(Δ (farCut n)) x‖ ≤ B := by
  have h1 : ∀ i, ∃ B, ∀ x, ‖fderiv ℝ (fun x : Space3 => ((farBump x : ℝ) : ℂ)) x (axis i)‖ ≤ B := fun i =>
    (compact_along compact_bump (axis i)).exists_bound_of_continuous (contDiff_along smooth_bump _).continuous
  choose B hB using h1
  obtain ⟨B', hB'⟩ := (HasCompactSupport.intro compact_bump fun x hx => laplacian_eq_zero_outside hx).exists_bound_of_continuous
    (continuous_laplacian_smooth smooth_bump)
  have hn : ∀ n : ℕ, 0 ≤ ((n : ℝ) + 1)⁻¹ ∧ ((n : ℝ) + 1)⁻¹ ≤ 1 := fun n => ⟨by positivity, inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have B0 : ∀ i, 0 ≤ B i := fun i => (norm_nonneg _).trans (hB i 0)
  have B0' : 0 ≤ B' := (norm_nonneg _).trans (hB' 0)
  have hS : 0 ≤ ∑ i, B i := Finset.sum_nonneg fun i _ => B0 i
  refine ⟨∑ i, B i + B', by positivity, fun n x => ⟨fun i => ?_, ?_⟩⟩
  · obtain ⟨n0, n1⟩ := hn n
    have e : fderiv ℝ (farCut n) x (axis i) = _ := along_scaled smooth_bump _ x _
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg n0]
    have h2 := Finset.single_le_sum (f := B) (fun i _ => B0 i) (Finset.mem_univ i)
    exact (mul_le_of_le_one_left (norm_nonneg _) n1).trans ((hB i _).trans (by linarith))
  · obtain ⟨n0, n1⟩ := hn n
    have e : (Δ (farCut n)) x = _ := laplacian_scaled smooth_bump _ x
    rw [e, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg n0]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ n0 n1)).trans ((hB' _).trans (by linarith))

/-! ## C. Limits in the mean square -/

section Limit

variable {μ : Measure Space3}

lemma norm_toLp_sq_measure {f : Space3 → ℂ} (hf : MemLp f 2 μ) : ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have h1 : ‖hf.toLp f‖ ^ 2 = (inner ℂ (hf.toLp f) (hf.toLp f)).re := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [h1, L2.inner_def]
  have h2 : ∫ x, inner ℂ (hf.toLp f x) (hf.toLp f x) ∂μ = ∫ x, ((‖f x‖ ^ 2 : ℝ) : ℂ) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx, inner_self_eq_norm_sq_to_K]; norm_cast
  rw [h2, integral_complex_ofReal, Complex.ofReal_re]

/-- Functions that reach their limit at every place, below a square-integrable bound, come close to it in the mean square. -/
lemma tendsto_toLp_of_eventually_eq {f : ℕ → Space3 → ℂ} {g : Space3 → ℂ} {G : Space3 → ℝ} (hf : ∀ n, MemLp (f n) 2 μ) (hg : MemLp g 2 μ)
    (hG : MemLp G 2 μ) (hb : ∀ n x, ‖f n x - g x‖ ≤ G x) (he : ∀ x, ∀ᶠ n in atTop, f n x = g x) :
    Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have e : ∀ n, ‖(hf n).toLp (f n) - hg.toLp g‖ = √(∫ x, ‖f n x - g x‖ ^ 2 ∂μ) := fun n => by
    rw [← MemLp.toLp_sub, ← Real.sqrt_sq (norm_nonneg _), norm_toLp_sq_measure]; rfl
  simp only [e]
  have h0 : ∫ _x, (0 : ℝ) ∂μ = 0 := integral_zero _ _
  have h1 : Tendsto (fun n => ∫ x, ‖f n x - g x‖ ^ 2 ∂μ) atTop (𝓝 (∫ _x, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => G x ^ 2)
      (fun n => (((hf n).aestronglyMeasurable.sub hg.aestronglyMeasurable).norm.pow 2)) hG.integrable_sq
      (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hb n x) 2
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [he x] with n hn
      rw [hn, sub_self, norm_zero]; norm_num
  rw [h0] at h1
  simpa using h1.sqrt

end Limit

/-! ## D. The energy of a wave that reaches far out -/

lemma memLp_beyond {f : Space3 → ℂ} (hf : MemLp f 2) (c : ℝ) : MemLp f 2 (beyondCore c) := hf.mono_measure Measure.restrict_le_self

/-- The energy of a product. -/
lemma energyOf_product (W : ℝ → ℝ) {f g : Space3 → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Space3) :
    energyOf W (fun y => f y * g y) x = f x * energyOf W g x - 2 * (∑ i, fderiv ℝ f x (axis i) * fderiv ℝ g x (axis i)) - (Δ f) x * g x := by
  rw [energyOf, laplacian_product hf hg, energyOf]; ring

lemma memLp_energyOf_smooth {W : ℝ → ℝ} {M c : ℝ} (hW : BoundedBy W M) {w : Space3 → ℂ} (m0 : MemLp w 2) (m2 : MemLp (Δ w) 2) :
    MemLp (energyOf W w) 2 (beyondCore c) := by
  have h2 : MemLp (fun x => (W ‖x‖ : ℂ) * w x) 2 := by
    refine m0.of_le_mul (c := M) ?_ (ae_of_all _ fun x => ?_)
    · exact (Complex.measurable_ofReal.comp (hW.meas.comp measurable_norm)).aestronglyMeasurable.mul m0.aestronglyMeasurable
    · rw [norm_mul, Complex.norm_real]; exact mul_le_mul_of_nonneg_right (hW.abs_le _) (norm_nonneg _)
  exact (m2.neg.add h2).mono_measure Measure.restrict_le_self

/-- **The inverse of the energy undoes `-Δ + U`** on a smooth wave that is zero near the core, if the wave, its slopes and its
curvature are square integrable. -/
theorem LongTail.resolvent_smooth (L : LongTail) {w : Space3 → ℂ} (hw : ContDiff ℝ ∞ w) (hs : tsupport w ⊆ {x | L.core < ‖x‖}) (m0 : MemLp w 2)
    (m1 : ∀ i, MemLp (fun x => fderiv ℝ w x (axis i)) 2) (m2 : MemLp (Δ w) 2) :
    (memLp_beyond m0 L.core).toLp w =
      L.energyOn.resolvent ((memLp_energyOf_smooth L.lifted_boundedBy m0 m2).toLp (energyOf L.lifted w)) := by
  obtain ⟨B, B0, hB⟩ := exists_farCut_bound
  have r : ∀ {f : Space3 → ℂ}, MemLp f 2 → MemLp f 2 (beyondCore L.core) := fun hf => memLp_beyond hf _
  -- the wave, cut off far out
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℕ → testFunctions L.core, ∀ n, (ζ n : Space3 → ℂ) = fun x => farCut n x * w x :=
    ⟨fun n => ⟨fun x => farCut n x * w x, (smooth_farCut n).mul hw, (compact_farCut n).mul_right, (closure_mono (Function.support_mul_subset_right _ _)).trans hs⟩,
      fun _ => rfl⟩
  have mE := memLp_energyOf_smooth (c := L.core) L.lifted_boundedBy m0 m2
  have l1 : Tendsto (fun n => L.energyOn.ι (ζ n)) atTop (𝓝 ((r m0).toLp w)) := by
    refine tendsto_toLp_of_eventually_eq (fun n => memLp_test (ζ n)) (r m0) (r m0).norm (fun n x => ?_) fun x => ?_
    · rw [hζ, show farCut n x * w x - w x = (farCut n x - 1) * w x by ring, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (farCut_facts n x).1
    · filter_upwards [farCut_eq_one x] with n hn
      rw [hζ]; beta_reduce
      rw [hn.self_of_nhds, one_mul]
  have l2 : Tendsto (fun n => L.energyOn.T (ζ n)) atTop (𝓝 (mE.toLp _)) := by
    refine tendsto_toLp_of_eventually_eq (fun n => memLp_energyOf L.lifted_boundedBy (ζ n)) mE
      (G := fun x => ‖energyOf L.lifted w x‖ + 2 * (∑ i, B * ‖fderiv ℝ w x (axis i)‖) + B * ‖w x‖) ?_ (fun n x => ?_) fun x => ?_
    · exact (mE.norm.add ((memLp_finsetSum _ fun i _ => (r (m1 i)).norm.const_mul B).const_mul 2)).add ((r m0).norm.const_mul B)
    · rw [hζ, energyOf_product _ (smooth_farCut n) hw]
      have ring1 : ∀ a b s d v : ℂ, a * b - 2 * s - d * v - b = (a - 1) * b + -(2 * s) + -(d * v) := fun a b s d v => by ring
      rw [ring1]
      refine norm_add₃_le.trans ?_
      rw [norm_neg, norm_neg, norm_mul, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
      refine add_le_add (add_le_add (mul_le_of_le_one_left (norm_nonneg _) (farCut_facts n x).1) (mul_le_mul_of_nonneg_left ?_ two_pos.le))
        (mul_le_mul_of_nonneg_right (hB n x).2 (norm_nonneg _))
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((hB n x).1 i) (norm_nonneg _)
    · filter_upwards [farCut_eq_one x] with n hn
      have h1 : (fun x => farCut n x * w x) =ᶠ[𝓝 x] w := by filter_upwards [hn] with y hy; rw [hy, one_mul]
      rw [hζ, energyOf, energyOf, (InnerProductSpace.laplacian_congr_nhds h1).self_of_nhds, hn.self_of_nhds, one_mul]
  have l3 := (L.energyOn.resolvent.continuous.tendsto _).comp l2
  refine tendsto_nhds_unique l1 (l3.congr fun n => ?_)
  exact L.energyOn.resolvent_T (ζ n)

end PhyslibColdAtoms.Scattering
