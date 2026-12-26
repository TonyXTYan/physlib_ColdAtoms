/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.TwoSlopes

/-!
# An integral equation with a kernel that depends smoothly on a parameter

## Overview

The two factors of a partial wave obey `x(r) = x₀ + ∫_a^r m(s) x(s) ds` along the tail of the potential, and `x₀` and the kernel
`m` depend on the wave number. If the kernel is a smooth function of the wave number with values in the integrable functions, so
is the limit of `x` far away.

## Key results

* `accum`, `total` : the integral up to `r`, and the whole one, as bilinear maps.
* `farValue` : the limit of the solution, for a kernel with an integral below `1`; `tendsto_farValue` : that it is the limit.
* `contDiffAt_farValue` : **it depends smoothly on a parameter**.
* `farValue_slopes` : bounds of its first two slopes.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open scoped Topology Interval BoundedContinuousFunction

namespace Volterra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {a : ℝ}

/-- The integrable kernels beyond `a`. -/
noncomputable abbrev Kernel (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (a : ℝ) := Lp (E →L[ℝ] E) 1 (volume.restrict (Ioi a))

omit [CompleteSpace E] in
lemma integrable_apply (m : Kernel E a) (x : ℝ →ᵇ E) : IntegrableOn (fun s => m s (x s)) (Ioi a) := by
  have h1 : Integrable m (volume.restrict (Ioi a)) := L1.integrable_coeFn m
  refine Integrable.mono' (h1.norm.mul_const ‖x‖) ?_ (ae_of_all _ fun s =>
    ((m s).le_opNorm _).trans (mul_le_mul_of_nonneg_left (x.norm_coe_le_norm s) (norm_nonneg _)))
  exact isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
    (h1.aestronglyMeasurable.prodMk x.continuous.aestronglyMeasurable)

/-- The integral of the kernel times a function, up to `r`. -/
noncomputable def accumFun (m : Kernel E a) (x : ℝ →ᵇ E) (r : ℝ) : E := ∫ s in a..r, (Ioi a).indicator (fun s => m s (x s)) s

omit [CompleteSpace E] in
lemma integrable_indicator (m : Kernel E a) (x : ℝ →ᵇ E) : Integrable ((Ioi a).indicator fun s => m s (x s)) :=
  (integrable_indicator_iff measurableSet_Ioi).2 (integrable_apply m x)

omit [CompleteSpace E] in
lemma integral_norm_apply_le (m : Kernel E a) (x : ℝ →ᵇ E) : ∫ s in Ioi a, ‖m s (x s)‖ ≤ ‖m‖ * ‖x‖ := by
  rw [L1.norm_eq_integral_norm, ← integral_mul_const]
  exact integral_mono (integrable_apply m x).norm ((L1.integrable_coeFn m).norm.mul_const _) fun s =>
    ((m s).le_opNorm _).trans (mul_le_mul_of_nonneg_left (x.norm_coe_le_norm s) (norm_nonneg _))

omit [CompleteSpace E] in
lemma norm_accumFun_le (m : Kernel E a) (x : ℝ →ᵇ E) (r : ℝ) : ‖accumFun m x r‖ ≤ ‖m‖ * ‖x‖ := by
  refine (intervalIntegral.norm_integral_le_integral_norm_uIoc).trans ?_
  refine (setIntegral_le_integral (integrable_indicator m x).norm (ae_of_all _ fun s => norm_nonneg _)).trans ?_
  simp_rw [norm_indicator_eq_indicator_norm]
  rw [integral_indicator measurableSet_Ioi]
  exact integral_norm_apply_le m x

omit [CompleteSpace E] in
lemma continuous_accumFun (m : Kernel E a) (x : ℝ →ᵇ E) : Continuous (accumFun m x) :=
  intervalIntegral.continuous_primitive (fun _ _ => (integrable_indicator m x).intervalIntegrable) a

omit [CompleteSpace E] in
lemma ae_add (m m' : Kernel E a) : ∀ᵐ s ∂volume.restrict (Ioi a), (m + m') s = m s + m' s := Lp.coeFn_add m m'

omit [CompleteSpace E] in
lemma ae_smul (c : ℝ) (m : Kernel E a) : ∀ᵐ s ∂volume.restrict (Ioi a), (c • m) s = c • m s := Lp.coeFn_smul c m

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma ae_ind {f g : ℝ → E} (h : ∀ᵐ s ∂volume.restrict (Ioi a), f s = g s) :
    (Ioi a).indicator f =ᵐ[volume] (Ioi a).indicator g := by
  rw [ae_restrict_iff' measurableSet_Ioi] at h
  filter_upwards [h] with s hs
  by_cases h1 : s ∈ Ioi a
  · rw [indicator_of_mem h1, indicator_of_mem h1, hs h1]
  · rw [indicator_of_notMem h1, indicator_of_notMem h1]

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma ind_add (f g : ℝ → E) (s : ℝ) :
    (Ioi a).indicator (fun s => f s + g s) s = (Ioi a).indicator f s + (Ioi a).indicator g s := by
  by_cases h : s ∈ Ioi a
  · simp only [indicator_of_mem h]
  · simp only [indicator_of_notMem h, add_zero]

omit [CompleteSpace E] in
private lemma ind_smul (c : ℝ) (f : ℝ → E) (s : ℝ) : (Ioi a).indicator (fun s => c • f s) s = c • (Ioi a).indicator f s := by
  by_cases h : s ∈ Ioi a
  · simp only [indicator_of_mem h]
  · simp only [indicator_of_notMem h, smul_zero]

/-- **The integral up to `r`** as a bilinear map of the kernel and the function. -/
noncomputable def accum : Kernel E a →L[ℝ] (ℝ →ᵇ E) →L[ℝ] (ℝ →ᵇ E) :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ (fun (m : Kernel E a) (x : ℝ →ᵇ E) =>
      BoundedContinuousFunction.ofNormedAddCommGroup (accumFun m x) (continuous_accumFun m x) (‖m‖ * ‖x‖) (norm_accumFun_le m x))
    (fun m m' x => by
      ext r
      change accumFun (m + m') x r = accumFun m x r + accumFun m' x r
      rw [accumFun, accumFun, accumFun, ← intervalIntegral.integral_add (integrable_indicator m x).intervalIntegrable
        (integrable_indicator m' x).intervalIntegrable]
      refine intervalIntegral.integral_congr_ae ?_
      have := ae_ind (f := fun s => (m + m') s (x s)) (g := fun s => m s (x s) + m' s (x s))
        ((ae_add m m').mono fun s hs => by rw [hs]; rfl)
      filter_upwards [this] with s hs _
      rw [hs, ind_add])
    (fun c m x => by
      ext r
      change accumFun (c • m) x r = c • accumFun m x r
      rw [accumFun, accumFun, ← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr_ae ?_
      have := ae_ind (f := fun s => (c • m) s (x s)) (g := fun s => c • m s (x s)) ((ae_smul c m).mono fun s hs => by rw [hs]; rfl)
      filter_upwards [this] with s hs _
      rw [hs, ind_smul])
    (fun m x y => by
      ext r
      change accumFun m (x + y) r = accumFun m x r + accumFun m y r
      rw [accumFun, accumFun, accumFun, ← intervalIntegral.integral_add (integrable_indicator m x).intervalIntegrable
        (integrable_indicator m y).intervalIntegrable]
      refine intervalIntegral.integral_congr fun s _ => ?_
      rw [← ind_add]
      congr 1; funext s; exact map_add _ _ _)
    (fun c m x => by
      ext r
      change accumFun m (c • x) r = c • accumFun m x r
      rw [accumFun, accumFun, ← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr fun s _ => ?_
      rw [← ind_smul]
      congr 1; funext s; exact map_smul _ _ _)) 1 fun m x => by
    rw [one_mul]
    exact (BoundedContinuousFunction.norm_le (by positivity)).2 fun r => norm_accumFun_le m x r

/-- **The whole integral** as a bilinear map. -/
noncomputable def total : Kernel E a →L[ℝ] (ℝ →ᵇ E) →L[ℝ] E :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ (fun (m : Kernel E a) (x : ℝ →ᵇ E) => ∫ s in Ioi a, m s (x s))
    (fun m m' x => by
      rw [← integral_add (integrable_apply m x) (integrable_apply m' x)]
      exact integral_congr_ae ((ae_add m m').mono fun s hs => by simp only [hs]; rfl))
    (fun c m x => by
      rw [← integral_smul]
      exact integral_congr_ae ((ae_smul c m).mono fun s hs => by simp only [hs]; rfl))
    (fun m x y => by
      rw [← integral_add (integrable_apply m x) (integrable_apply m y)]
      simp)
    (fun c m x => by
      rw [← integral_smul]
      simp)) 1 fun m x => by
    rw [one_mul]
    exact (norm_integral_le_integral_norm _).trans (integral_norm_apply_le m x)

omit [CompleteSpace E] in
lemma accum_apply (m : Kernel E a) (x : ℝ →ᵇ E) (r : ℝ) : accum m x r = accumFun m x r := rfl

omit [CompleteSpace E] in
lemma total_apply (m : Kernel E a) (x : ℝ →ᵇ E) : total m x = ∫ s in Ioi a, m s (x s) := rfl

omit [CompleteSpace E] in
lemma norm_accum_le (m : Kernel E a) (x : ℝ →ᵇ E) : ‖accum m x‖ ≤ ‖m‖ * ‖x‖ :=
  (BoundedContinuousFunction.norm_le (by positivity)).2 fun r => norm_accumFun_le m x r

omit [CompleteSpace E] in
lemma norm_accum_le' (m : Kernel E a) : ‖accum m‖ ≤ ‖m‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (norm_accum_le m)

omit [CompleteSpace E] in
lemma norm_total_le (m : Kernel E a) (x : ℝ →ᵇ E) : ‖total m x‖ ≤ ‖m‖ * ‖x‖ :=
  (norm_integral_le_integral_norm _).trans (integral_norm_apply_le m x)

/-- The solution of `x = x₀ + ∫ m x`. -/
noncomputable def solution (m : Kernel E a) (x₀ : E) : ℝ →ᵇ E :=
  Ring.inverse (1 - accum m) (BoundedContinuousFunction.const ℝ x₀)

/-- **The value of the solution far away.** -/
noncomputable def farValue (m : Kernel E a) (x₀ : E) : E := x₀ + total m (solution m x₀)

lemma isUnit_one_sub {m : Kernel E a} (hm : ‖m‖ < 1) : IsUnit (1 - accum m : (ℝ →ᵇ E) →L[ℝ] (ℝ →ᵇ E)) :=
  isUnit_one_sub_of_norm_lt_one ((norm_accum_le' m).trans_lt hm)

lemma solution_eq {m : Kernel E a} (hm : ‖m‖ < 1) (x₀ : E) :
    solution m x₀ = BoundedContinuousFunction.const ℝ x₀ + accum m (solution m x₀) := by
  have h1 := Ring.mul_inverse_cancel _ (isUnit_one_sub hm)
  have h2 := congrArg (fun T : (ℝ →ᵇ E) →L[ℝ] (ℝ →ᵇ E) => T (BoundedContinuousFunction.const ℝ x₀)) h1
  simp only [mul_apply_eq_comp, sub_apply, one_apply_eq_self] at h2
  exact sub_eq_iff_eq_add.1 h2

lemma solution_unique {m : Kernel E a} (hm : ‖m‖ < 1) {x₀ : E} {x : ℝ →ᵇ E}
    (hx : x = BoundedContinuousFunction.const ℝ x₀ + accum m x) : x = solution m x₀ := by
  have h1 := Ring.inverse_mul_cancel _ (isUnit_one_sub hm)
  have h2 := congrArg (fun T : (ℝ →ᵇ E) →L[ℝ] (ℝ →ᵇ E) => T x) h1
  simp only [mul_apply_eq_comp, sub_apply, one_apply_eq_self] at h2
  rw [solution, ← h2]
  congr 1
  exact sub_eq_iff_eq_add.2 hx

omit [CompleteSpace E] in
lemma tendsto_accumFun (m : Kernel E a) (x : ℝ →ᵇ E) : Tendsto (accumFun m x) atTop (𝓝 (total m x)) := by
  have h1 := intervalIntegral_tendsto_integral_Ioi a (integrable_apply m x) tendsto_id
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop a] with r hr
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs => ?_)
  rw [id, uIoc_of_le hr] at hs
  rw [indicator_of_mem (mem_Ioi.2 hs.1)]

/-- **A bounded solution of the integral equation tends to `farValue`.** -/
theorem tendsto_farValue {m : Kernel E a} (hm : ‖m‖ < 1) {x₀ : E} {x : ℝ → E} (hc : ContinuousOn x (Ici a)) {B : ℝ}
    (hB : ∀ r, a ≤ r → ‖x r‖ ≤ B) (hx : ∀ r, a ≤ r → x r = x₀ + ∫ s in a..r, m s (x s)) :
    Tendsto x atTop (𝓝 (farValue m x₀)) := by
  have hmax : Continuous fun r => max a r := by fun_prop
  let y : ℝ →ᵇ E := BoundedContinuousFunction.ofNormedAddCommGroup (fun r => x (max a r))
    (hc.comp_continuous hmax fun r => mem_Ici.2 (le_max_left _ _)) B fun r => hB _ (le_max_left _ _)
  have hy : ∀ r, a ≤ r → y r = x r := fun r hr => by
    change x (max a r) = x r
    rw [max_eq_right hr]
  have e : ∀ r, a ≤ r → accumFun m y r = ∫ s in a..r, m s (x s) := fun r hr => by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs => ?_)
    rw [uIoc_of_le hr] at hs
    rw [indicator_of_mem (mem_Ioi.2 hs.1), hy s hs.1.le]
  have h1 : y = solution m x₀ := by
    refine solution_unique hm ?_
    ext r
    change x (max a r) = x₀ + accumFun m y r
    rw [hx _ (le_max_left _ _), ← e _ (le_max_left _ _)]
    congr 1
    rcases le_total a r with hr | hr
    · rw [max_eq_right hr]
    · rw [max_eq_left hr, accumFun, accumFun, intervalIntegral.integral_same, intervalIntegral.integral_symm,
        intervalIntegral.integral_of_le hr, setIntegral_eq_zero_of_forall_eq_zero, neg_zero]
      exact fun s hs => indicator_of_notMem (not_lt.2 hs.2) _
  rw [farValue, ← h1]
  refine ((tendsto_accumFun m y).const_add x₀).congr' ?_
  filter_upwards [eventually_ge_atTop a] with r hr
  rw [e r hr, ← hx r hr]

/-! ## Dependence on a parameter -/

variable {m : ℝ → Kernel E a} {x₀ : ℝ → E} {k₀ : ℝ}

/-- The constants as a linear map. -/
noncomputable def constL : E →L[ℝ] (ℝ →ᵇ E) :=
  LinearMap.mkContinuous { toFun := BoundedContinuousFunction.const ℝ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } 1
    fun x => by rw [one_mul]; exact BoundedContinuousFunction.norm_const_le x

omit [CompleteSpace E] in
lemma constL_apply (x : E) : constL x = BoundedContinuousFunction.const ℝ x := rfl

omit [CompleteSpace E] in
lemma norm_constL_le (x : E) : ‖constL x‖ ≤ ‖x‖ := BoundedContinuousFunction.norm_const_le x

lemma contDiffAt_solution {n : WithTop ℕ∞} (hm : ContDiffAt ℝ n m k₀) (hx : ContDiffAt ℝ n x₀ k₀) (h1 : ‖m k₀‖ < 1) :
    ContDiffAt ℝ n (fun k => solution (m k) (x₀ k)) k₀ := by
  obtain ⟨u, hu⟩ := isUnit_one_sub h1
  have h2 : ContDiffAt ℝ n (fun k => Ring.inverse (1 - accum (m k) : (ℝ →ᵇ E) →L[ℝ] (ℝ →ᵇ E))) k₀ := by
    have h3 : ContDiffAt ℝ n (fun k => (1 - accum (m k) : (ℝ →ᵇ E) →L[ℝ] (ℝ →ᵇ E))) k₀ :=
      contDiffAt_const.sub ((accum (E := E) (a := a)).contDiff.contDiffAt.comp k₀ hm)
    have h4 := contDiffAt_ringInverse ℝ (n := n) u
    rw [hu] at h4
    exact h4.comp k₀ h3
  exact h2.clm_apply ((constL (E := E)).contDiff.contDiffAt.comp k₀ hx)

/-- **The value far away depends smoothly on the parameter.** -/
theorem contDiffAt_farValue {n : WithTop ℕ∞} (hm : ContDiffAt ℝ n m k₀) (hx : ContDiffAt ℝ n x₀ k₀) (h1 : ‖m k₀‖ < 1) :
    ContDiffAt ℝ n (fun k => farValue (m k) (x₀ k)) k₀ :=
  hx.add (((total (E := E) (a := a)).contDiff.contDiffAt.comp k₀ hm).clm_apply (contDiffAt_solution hm hx h1))

/-- **Bounds of the first two slopes**: with an integral `μ ≤ 1/2` of the kernel, the value far away differs from `x₀` by a
function with the bound `48 μ X` and the same scale. -/
theorem farValue_slopes {μ X L : ℝ} (hL : 0 ≤ L) (hm : SlopesLe m k₀ μ L) (hμ : μ ≤ 1 / 2) (hx : SlopesLe x₀ k₀ X L) :
    SlopesLe (fun k => total (m k) (solution (m k) (x₀ k))) k₀ (48 * (μ * X)) L := by
  have h1 : ‖m k₀‖ < 1 := hm.size.trans_lt (by linarith)
  have hs := contDiffAt_solution hm.smooth hx.smooth h1
  have hX := hx.nonneg
  have hμ0 := hm.nonneg
  set s : ℝ → (ℝ →ᵇ E) := fun k => solution (m k) (x₀ k) with hsdef
  have ev : ∀ᶠ k in 𝓝 k₀, s k = constL (x₀ k) + accum (m k) (s k) := by
    filter_upwards [hm.smooth.continuousAt.norm.eventually_lt_const h1] with k hk using solution_eq hk _
  have hc := hx.clm (constL (E := E)) zero_le_one fun x => by rw [one_mul]; exact norm_constL_le x
  rw [one_mul] at hc
  have hsum : ContDiffAt ℝ 2 (fun k => accum (m k) (s k)) k₀ := SlopesLe.contDiffAt_bilin _ hm.smooth hs
  obtain ⟨c1, c2⟩ := eventually_hasDerivAt hc.smooth
  obtain ⟨a1, a2⟩ := eventually_hasDerivAt hsum
  obtain ⟨e1, e2⟩ := deriv_eq_of_eventually ((c1.and a1).mono fun k hk => hk.1.add hk.2) (c2.add a2)
  have e3 : s =ᶠ[𝓝 k₀] (fun k => constL (x₀ k)) + fun k => accum (m k) (s k) := ev
  obtain ⟨b1, b2⟩ := SlopesLe.bilin_formula accum hm.smooth hs
  rw [← e3.deriv_eq] at e1
  rw [← e3.deriv.deriv_eq] at e2
  rw [b1] at e1
  rw [b2] at e2
  have t : ∀ {k : Kernel E a} {y : ℝ →ᵇ E} {p q : ℝ}, ‖k‖ ≤ p → ‖y‖ ≤ q → ‖accum k y‖ ≤ p * q := fun {k y p q} h1 h2 =>
    (norm_accum_le k y).trans (mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1))
  have half : ∀ {y : ℝ →ᵇ E}, ‖accum (m k₀) y‖ ≤ ‖y‖ / 2 := fun {y} =>
    (t (hm.size.trans hμ) le_rfl).trans (by linarith)
  have s0 : ‖s k₀‖ ≤ 2 * X := by
    have h2 := norm_add_le (constL (x₀ k₀)) (accum (m k₀) (s k₀))
    rw [← ev.self_of_nhds] at h2
    have := hc.size
    have := half (y := s k₀)
    linarith
  have hXL : 0 ≤ X * L := by positivity
  have hXL2 : 0 ≤ X * L ^ 2 := by positivity
  have s1 : ‖deriv s k₀‖ ≤ 4 * (X * L) := by
    have h2 : ‖deriv s k₀‖ ≤ X * L + (μ * L * (2 * X) + ‖deriv s k₀‖ / 2) := by
      conv_lhs => rw [e1]
      exact (norm_add_le _ _).trans (add_le_add hc.slope ((norm_add_le _ _).trans (add_le_add (t hm.slope s0) half)))
    nlinarith
  have s2 : ‖deriv (deriv s) k₀‖ ≤ 12 * (X * L ^ 2) := by
    have h2 : ‖deriv (deriv s) k₀‖ ≤ X * L ^ 2 + (μ * L ^ 2 * (2 * X) + μ * L * (4 * (X * L)) +
        (μ * L * (4 * (X * L)) + ‖deriv (deriv s) k₀‖ / 2)) := by
      conv_lhs => rw [e2]
      exact (norm_add_le _ _).trans (add_le_add hc.slope₂ ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (t hm.slope₂ s0) (t hm.slope s1)))
        ((norm_add_le _ _).trans (add_le_add (t hm.slope s1) half)))))
    nlinarith
  have hS : SlopesLe s k₀ (12 * X) L := ⟨hs, by linarith, by nlinarith, by nlinarith⟩
  have := SlopesLe.bilin (total (E := E) (a := a)) norm_total_le hL hm hS
  convert this using 1
  ring

end Volterra

end PhyslibColdAtoms.Scattering
