/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.DiluteGas.PointSource
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.MeasureTheory.Covering.DensityTheorem

/-!
# The field of many point sources is smooth

## Overview

Sources of density `g` make the field `F(x) = ∫g(t) S(x - t)dt`, with `S` the wave of one point source. The field
has one derivative more than its sources have: it is `C¹` when `g` is bounded, and `C²` when `g` is `C¹`.

## Key results

* `contDiff_field_one` : bounded sources make a `C¹` field.
* `contDiff_field_two` : `C¹` sources make a `C²` field.
* `tendsto_smallBall` : the average over a small ball goes to the value, at almost every point.

## References

* E. H. Lieb, M. Loss, *Analysis*, 2nd ed. (2001), theorem 10.2.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, section 4.1.
-/

namespace PhyslibColdAtoms.DiluteGas

open MeasureTheory Finset Function Filter
open ManyAtoms (Pos gradSq partialD)
open scoped Topology ENNReal Convolution

/-! ## A. Two limits of integrals -/

/-- The radius `1/(n+1)` of the small ball. -/
noncomputable def tiny (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

lemma tiny_pos (n : ℕ) : 0 < tiny n := Nat.one_div_pos_of_nat

lemma tiny_le_one (n : ℕ) : tiny n ≤ 1 := by
  rw [tiny, div_le_one (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) n]

lemma tendsto_tiny : Tendsto tiny atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

lemma eventually_source_eq {x : Pos 3} (hx : x ≠ 0) : ∀ᶠ n in atTop, source (tiny n) x = source₀ x ∧
    ∀ a, 2 * x a * sourceSlope (tiny n) (sqDist x) = slope₀ a x := by
  have h1 : Tendsto (fun n => tiny n ^ 2) atTop (𝓝 0) := by simpa using tendsto_tiny.pow 2
  filter_upwards [h1.eventually (gt_mem_nhds (sqDist_pos hx))] with n hn using source_eq (tiny_pos n) hn.le

lemma ae_ne_zero : ∀ᵐ x : Pos 3, x ≠ 0 := by simp [ae_iff, measure_singleton]

/-- If functions with one integrable bound become equal to `f` at every point but the source, then the integral
of the difference goes to zero. -/
lemma tendsto_integral_abs_sub {f : ℕ → Pos 3 → ℝ} {f₀ : Pos 3 → ℝ} {C : ℝ} (hf : ∀ n, Continuous (f n))
    (hC : ∀ n, ∀ x ≠ 0, |f n x| ≤ C * invSq x) (h : ∀ x ≠ 0, ∀ᶠ n in atTop, f n x = f₀ x) :
    Integrable f₀ ∧ Tendsto (fun n => ∫ x, |f n x - f₀ x|) atTop (𝓝 0) := by
  have hlim : ∀ᵐ x, Tendsto (fun n => f n x) atTop (𝓝 (f₀ x)) := by
    filter_upwards [ae_ne_zero] with x hx
    exact tendsto_const_nhds.congr' ((h x hx).mono fun n hn => hn.symm)
  have hm : AEStronglyMeasurable f₀ volume :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hf n).aestronglyMeasurable) hlim
  have hb : ∀ x ≠ 0, |f₀ x| ≤ C * invSq x := fun x hx => by
    obtain ⟨n, hn⟩ := (h x hx).exists
    rw [← hn]; exact hC n x hx
  have hI := integrable_invSq.const_mul C
  refine ⟨hI.mono' hm (by filter_upwards [ae_ne_zero] with x hx using hb x hx), ?_⟩
  have h1 := tendsto_integral_of_dominated_convergence (F := fun n x => |f n x - f₀ x|) (f := fun _ => 0)
    (fun x => 2 * (C * invSq x)) (fun n => ((hf n).aestronglyMeasurable.sub hm).norm) (hI.const_mul 2) (fun n => by
      filter_upwards [ae_ne_zero] with x hx
      rw [Real.norm_eq_abs, abs_abs]
      exact (abs_sub _ _).trans (by linarith [hC n x hx, hb x hx])) (by
      filter_upwards [ae_ne_zero] with x hx
      exact tendsto_const_nhds.congr' ((h x hx).mono fun n hn => by
        show 0 = |f n x - f₀ x|
        rw [hn, sub_self, abs_zero]))
  simpa using h1

lemma fderiv_source_zero {ε : ℝ} (hε : 0 < ε) (x : Pos 3) (a : Fin 3) :
    fderiv ℝ (source ε) x (Pi.single a 1) = 2 * x a * sourceSlope ε (sqDist x) := by
  simpa using fderiv_source hε 0 x a

lemma source_limit : Integrable source₀ ∧
    Tendsto (fun n => ∫ x, |source (tiny n) x - source₀ x|) atTop (𝓝 0) := by
  obtain ⟨C, -, hC⟩ := exists_source_le
  refine tendsto_integral_abs_sub (C := C) (fun n => (isTest_source (tiny_pos n)).smooth.continuous)
    (fun n x hx => ?_) fun x hx => (eventually_source_eq hx).mono fun n hn => hn.1
  rw [abs_of_nonneg (source_nonneg (tiny_pos n) x)]
  exact (hC _ (tiny_pos n) x hx).2.1

lemma slope_limit (a : Fin 3) : Integrable (slope₀ a) ∧
    Tendsto (fun n => ∫ x, |fderiv ℝ (source (tiny n)) x (Pi.single a 1) - slope₀ a x|) atTop (𝓝 0) := by
  obtain ⟨C, -, hC⟩ := exists_source_le
  refine tendsto_integral_abs_sub (C := C)
    (fun n => (contDiff_slope (isTest_source (tiny_pos n)).smooth a).continuous) (fun n x hx => ?_)
    fun x hx => (eventually_source_eq hx).mono fun n hn => ?_
  · rw [fderiv_source_zero (tiny_pos n)]
    exact (hC _ (tiny_pos n) x hx).2.2 a
  · rw [fderiv_source_zero (tiny_pos n)]
    exact hn.2 a

/-! ## B. Bounded sources -/

/-- The field of sources with density `g`. -/
noncomputable def field (g : Pos 3 → ℝ) (x : Pos 3) : ℝ := ∫ t, g t * source₀ (x - t)

lemma field_sub_le {g : Pos 3 → ℝ} (hg : AEStronglyMeasurable g volume) {A : ℝ} (hA : ∀ t, |g t| ≤ A)
    {k k₀ : Pos 3 → ℝ} (hk : Integrable k) (hk₀ : Integrable k₀) (x : Pos 3) :
    |(∫ t, g t * k (x - t)) - ∫ t, g t * k₀ (x - t)| ≤ A * ∫ z, |k z - k₀ z| := by
  have i1 : Integrable fun t => g t * k (x - t) :=
    (hk.comp_sub_left x).bdd_mul hg (ae_of_all _ hA)
  have i2 : Integrable fun t => g t * k₀ (x - t) :=
    (hk₀.comp_sub_left x).bdd_mul hg (ae_of_all _ hA)
  have i3 : Integrable fun t => |k (x - t) - k₀ (x - t)| := ((hk.sub hk₀).abs).comp_sub_left x
  rw [← integral_sub i1 i2, ← integral_sub_left_eq_self (fun z => |k z - k₀ z|) volume x, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono (i1.sub i2).abs (i3.const_mul A) fun t => ?_)
  simp only
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_right (hA t) (abs_nonneg _)

/-- The norm of a linear form from its values on the axes. -/
lemma norm_le_sum_axes (D : Pos 3 →L[ℝ] ℝ) : ‖D‖ ≤ ∑ a, |D (Pi.single a 1)| := by
  refine D.opNorm_le_bound (sum_nonneg fun _ _ => abs_nonneg _) fun v => ?_
  have h : D v = ∑ a, v a * D (Pi.single a 1) := by
    conv_lhs => rw [← Finset.univ_sum_single v, map_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  rw [h, Real.norm_eq_abs, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v a) (abs_nonneg _)

/-- **Bounded sources make a `C¹` field.** -/
theorem contDiff_field_one {g : Pos 3 → ℝ} (hg : Integrable g) {A : ℝ} (hA : ∀ t, |g t| ≤ A) :
    ContDiff ℝ 1 (field g) := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0)
  set L := ContinuousLinearMap.mul ℝ ℝ with hL
  set f : ℕ → Pos 3 → ℝ := fun n => g ⋆[L] source (tiny n) with hf
  set f' : ℕ → Pos 3 → (Pos 3 →L[ℝ] ℝ) := fun n => g ⋆[L.precompR (Pos 3)] fderiv ℝ (source (tiny n)) with hf'
  have hs := fun n => isTest_source (tiny_pos n)
  have hs1 : ∀ n, ContDiff ℝ 1 (source (tiny n)) := fun n => (hs n).smooth.of_le (by norm_num)
  have d1 : ∀ n x, HasFDerivAt (f n) (f' n x) x := fun n x =>
    (hs n).support.hasFDerivAt_convolution_right L hg.locallyIntegrable (hs1 n) x
  have d2 : ∀ n x a, f' n x (Pi.single a 1) = ∫ t, g t * fderiv ℝ (source (tiny n)) (x - t) (Pi.single a 1) :=
    fun n x a => convolution_precompR_apply L hg.locallyIntegrable ((hs n).support.fderiv ℝ)
      ((hs1 n).continuous_fderiv one_ne_zero) x _
  set G' : Pos 3 → (Pos 3 →L[ℝ] ℝ) := fun x => ∑ a, (∫ t, g t * slope₀ a (x - t)) •
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) a with hG'
  have d3 : ∀ x a, G' x (Pi.single a 1) = ∫ t, g t * slope₀ a (x - t) := fun x a => by
    simp [hG', Pi.single_apply]
  have iS : ∀ n a, Integrable fun x => fderiv ℝ (source (tiny n)) x (Pi.single a 1) := fun n a =>
    (contDiff_slope (hs n).smooth a).continuous.integrable_of_hasCompactSupport ((hs n).support.fderiv_apply ℝ _)
  have b1 : ∀ n x, ‖f' n x - G' x‖ ≤
      ∑ a, A * ∫ z, |fderiv ℝ (source (tiny n)) z (Pi.single a 1) - slope₀ a z| := fun n x => by
    refine (norm_le_sum_axes _).trans (sum_le_sum fun a _ => ?_)
    rw [_root_.sub_apply, d2, d3]
    exact field_sub_le hg.1 hA (iS n a) (slope_limit a).1 x
  have t1 : Tendsto (fun n => ∑ a, A * ∫ z, |fderiv ℝ (source (tiny n)) z (Pi.single a 1) - slope₀ a z|)
      atTop (𝓝 0) := by
    have := tendsto_finsetSum univ fun a _ => (slope_limit a).2.const_mul A
    simpa using this
  have u1 : TendstoUniformly f' G' atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro δ hδ
    filter_upwards [t1.eventually (gt_mem_nhds hδ)] with n hn x
    rw [dist_comm, dist_eq_norm]
    exact (b1 n x).trans_lt hn
  have p1 : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (field g x)) := fun x => by
    rw [← tendsto_sub_nhds_zero_iff]
    have t2 : Tendsto (fun n => A * ∫ z, |source (tiny n) z - source₀ z|) atTop (𝓝 0) := by
      simpa using source_limit.2.const_mul A
    refine squeeze_zero_norm (fun n => ?_) t2
    exact field_sub_le hg.1 hA ((hs n).smooth.continuous.integrable_of_hasCompactSupport (hs n).support)
      source_limit.1 x
  have c1 : ∀ n, Continuous (f' n) := fun n => by
    have h1 : ContDiff ℝ 1 (f n) :=
      (hs n).support.contDiff_convolution_right (n := 1) L hg.locallyIntegrable (hs1 n)
    have h2 : f' n = fderiv ℝ (f n) := funext fun x => (d1 n x).fderiv.symm
    rw [h2]
    exact h1.continuous_fderiv one_ne_zero
  exact contDiff_one_iff_hasFDerivAt.2 ⟨G', u1.continuous (Frequently.of_forall c1),
    fun x => hasFDerivAt_of_tendstoUniformly u1 d1 p1 x⟩

/-- **Smooth sources make a field with two derivatives.** -/
theorem contDiff_field_two {g : Pos 3 → ℝ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    ContDiff ℝ 2 (field g) := by
  set L := ContinuousLinearMap.mul ℝ ℝ with hL
  have h0 : ∀ f : Pos 3 → ℝ, field f = source₀ ⋆[L.flip] f := fun f => by
    rw [convolution_flip]
    rfl
  have hl := source_limit.1.locallyIntegrable
  have d1 : ∀ x, HasFDerivAt (field g) ((source₀ ⋆[L.flip.precompR (Pos 3)] fderiv ℝ g) x) x := fun x => by
    rw [h0]
    exact hc.hasFDerivAt_convolution_right L.flip hl hg x
  have d2 : ∀ v, (fun x => fderiv ℝ (field g) x v) = field fun t => fderiv ℝ g t v := fun v => funext fun x => by
    rw [(d1 x).fderiv, h0]
    exact convolution_precompR_apply L.flip hl (hc.fderiv ℝ) (hg.continuous_fderiv one_ne_zero) x v
  have h2 : (1 : WithTop ℕ∞) + 1 = 2 := by norm_num
  rw [← h2]
  refine contDiff_succ_iff_fderiv_apply.2 ⟨fun x => (d1 x).differentiableAt, nofun, fun v => ?_⟩
  rw [d2 v]
  have c1 : Continuous fun t => fderiv ℝ g t v := (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have c2 : HasCompactSupport fun t => fderiv ℝ g t v := hc.fderiv_apply ℝ v
  obtain ⟨A, hA⟩ := c1.bounded_above_of_compact_support c2
  exact contDiff_field_one (c1.integrable_of_hasCompactSupport c2) hA

/-! ## C. Sources that are only bounded nearby -/

lemma source₀_eq_zero {x : Pos 3} (hx : 2 < ‖x‖) : source₀ x = 0 := by
  have h : 2 ≤ sqDist x := by nlinarith [norm_sq_le_sqDist x]
  rw [source₀, cutAt_zero h, zero_mul, mul_zero]

/-- Near a point, the field needs the nearby sources only. -/
lemma field_eq_cutoff (g : Pos 3 → ℝ) (x₀ : Pos 3) :
    field g =ᶠ[𝓝 x₀] field fun t => cutoff (‖x₀‖ + 3) t * g t := by
  filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with x hx
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only
  by_cases h : 2 < ‖x - t‖
  · rw [source₀_eq_zero h, mul_zero, mul_zero]
  · push Not at h
    have h1 : ‖t‖ ≤ ‖x₀‖ + 3 := by
      have h2 : ‖x - x₀‖ < 1 := by rwa [mem_ball_iff_norm] at hx
      have h3 : t = x₀ + (x - x₀) - (x - t) := by abel
      rw [h3]
      refine (norm_sub_le _ _).trans ?_
      linarith [norm_add_le x₀ (x - x₀)]
    rw [cutoff_eq_one (by positivity) h1, one_mul]

/-- Cut off, sources that are bounded on every bounded set are bounded and integrable. -/
lemma cutoff_sources {g : Pos 3 → ℝ} (hg : AEStronglyMeasurable g volume)
    (hb : ∀ R, ∃ A, ∀ t, ‖t‖ ≤ R → |g t| ≤ A) {R : ℝ} (hR0 : 0 < R) :
    ∃ A, (∀ t, |cutoff R t * g t| ≤ A) ∧ Integrable fun t => cutoff R t * g t := by
  have hs := compactSupport_cutoff hR0
  obtain ⟨R', hR'⟩ := hs.isBounded.subset_closedBall 0
  obtain ⟨A, hA⟩ := hb R'
  have h1 : ∀ t, |cutoff R t * g t| ≤ max A 0 := fun t => by
    by_cases ht : t ∈ tsupport (cutoff R)
    · rw [abs_mul, abs_of_nonneg (cutoff_nonneg R t)]
      exact ((mul_le_of_le_one_left (abs_nonneg _) (cutoff_le_one R t)).trans
        (hA t (mem_closedBall_zero_iff.1 (hR' ht)))).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport ht, zero_mul, abs_zero]
      exact le_max_right _ _
  refine ⟨_, h1, ?_⟩
  have h3 : Integrable fun t => (tsupport (cutoff R)).indicator (fun _ => max A 0) t :=
    (integrableOn_const hs.isCompact.measure_lt_top.ne).integrable_indicator hs.isCompact.isClosed.measurableSet
  refine h3.mono' ((contDiff_cutoff R).continuous.aestronglyMeasurable.mul hg) (ae_of_all _ fun t => ?_)
  by_cases ht : t ∈ tsupport (cutoff R)
  · rw [Set.indicator_of_mem ht]; exact h1 t
  · rw [Set.indicator_of_notMem ht, image_eq_zero_of_notMem_tsupport ht, zero_mul, norm_zero]

/-- Sources that are bounded on every bounded set make a `C¹` field. -/
lemma contDiff_field_one_of_local {g : Pos 3 → ℝ} (hg : AEStronglyMeasurable g volume)
    (hb : ∀ R, ∃ A, ∀ t, ‖t‖ ≤ R → |g t| ≤ A) : ContDiff ℝ 1 (field g) := by
  rw [contDiff_iff_contDiffAt]
  intro x₀
  obtain ⟨A, h1, h2⟩ := cutoff_sources hg hb (by positivity : 0 < ‖x₀‖ + 3)
  exact (contDiff_field_one h2 h1).contDiffAt.congr_of_eventuallyEq (field_eq_cutoff g x₀)

/-- The field of the rounded sources goes to the field of the sources. -/
lemma tendsto_field_of_local {g : Pos 3 → ℝ} (hg : AEStronglyMeasurable g volume)
    (hb : ∀ R, ∃ A, ∀ t, ‖t‖ ≤ R → |g t| ≤ A) (x : Pos 3) :
    Tendsto (fun n => ∫ t, g t * source (tiny n) (x - t)) atTop (𝓝 (field g x)) := by
  obtain ⟨A, h1, h2⟩ := cutoff_sources hg hb (by positivity : 0 < ‖x‖ + 3)
  have e : ∀ n, ∫ t, g t * source (tiny n) (x - t) =
      ∫ t, (cutoff (‖x‖ + 3) t * g t) * source (tiny n) (x - t) := fun n => by
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only
    by_cases h : 2 < ‖x - t‖
    · have h3 : 2 ≤ sqDist (x - t) := by nlinarith [norm_sq_le_sqDist (x - t)]
      rw [source, cutAt_zero h3, zero_mul, mul_zero, mul_zero, mul_zero]
    · push Not at h
      have h4 : ‖t‖ ≤ ‖x‖ + 3 := by
        have h3 : t = x - (x - t) := by abel
        rw [h3]
        exact (norm_sub_le _ _).trans (by linarith)
      rw [cutoff_eq_one (by positivity) h4, one_mul]
  rw [(field_eq_cutoff g x).self_of_nhds, ← tendsto_sub_nhds_zero_iff]
  simp only [e]
  have t2 : Tendsto (fun n => A * ∫ z, |source (tiny n) z - source₀ z|) atTop (𝓝 0) := by
    simpa using source_limit.2.const_mul A
  refine squeeze_zero_norm (fun n => ?_) t2
  have hs := isTest_source (tiny_pos n)
  exact field_sub_le h2.1 h1 (hs.smooth.continuous.integrable_of_hasCompactSupport hs.support) source_limit.1 x

/-- `C¹` sources make a `C²` field. -/
lemma contDiff_field_two_of_local {g : Pos 3 → ℝ} (hg : ContDiff ℝ 1 g) : ContDiff ℝ 2 (field g) := by
  rw [contDiff_iff_contDiffAt]
  intro x₀
  exact (contDiff_field_two ((contDiff_cutoff _).mul hg)
    (compactSupport_cutoff (by positivity : 0 < ‖x₀‖ + 3)).mul_right).contDiffAt.congr_of_eventuallyEq
      (field_eq_cutoff g x₀)

/-- A field that is smoothed by a test function is smooth. -/
lemma contDiff_smooth_average {f η : Pos 3 → ℝ} (hf : LocallyIntegrable f volume) (hη : IsTest η) :
    ContDiff ℝ 2 fun x => ∫ t, f t * η (x - t) :=
  hη.support.contDiff_convolution_right (n := 2) (ContinuousLinearMap.mul ℝ ℝ) hf hη.smooth

/-! ## D. The average over a small ball -/

lemma volume_closedBall_real (x : Pos 3) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.closedBall x r) = (2 * r) ^ 3 := by
  rw [Measure.real, Real.volume_pi_closedBall x hr, ENNReal.toReal_ofReal (by positivity), Fintype.card_fin]

/-- **The average over a small ball goes to the value**, at almost every point. -/
theorem tendsto_smallBall {f : Pos 3 → ℝ} (hf : LocallyIntegrable f volume) :
    ∀ᵐ x, Tendsto (fun n => ∫ t, f t * smallBall (tiny n) (t - x)) atTop (𝓝 (f x)) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume hf 1] with x hx
  have h1 := hx (fun _ : ℕ => x) tiny
    (tendsto_nhdsWithin_iff.2 ⟨tendsto_tiny, Eventually.of_forall fun n => tiny_pos n⟩)
    (Eventually.of_forall fun n => by
      rw [one_mul]; exact Metric.mem_closedBall_self (tiny_pos n).le)
  set K := sourceMass⁻¹ * (15 / 2) * 8 with hK
  have h2 : Tendsto (fun n => K * ⨍ y in Metric.closedBall x (tiny n), ‖f y - f x‖) atTop (𝓝 0) := by
    simpa using h1.const_mul K
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm (fun n => ?_) h2
  have hr := tiny_pos n
  set r := tiny n with hrd
  have cb : Continuous fun t => smallBall r (t - x) := (continuous_smallBall hr).comp (continuous_id.sub continuous_const)
  have hz : ∀ t, t ∉ Metric.closedBall x r → smallBall r (t - x) = 0 := fun t ht => by
    rw [mem_closedBall_iff_norm, not_le] at ht
    exact smallBall_eq_zero hr ht
  have cs : HasCompactSupport fun t => smallBall r (t - x) := HasCompactSupport.intro (isCompact_closedBall x r) hz
  have i1 : Integrable fun t => f t * smallBall r (t - x) := by
    simpa only [smul_eq_mul, mul_comm] using hf.integrable_smul_left_of_hasCompactSupport cb cs
  have i2 : Integrable fun t => f x * smallBall r (t - x) := (cb.integrable_of_hasCompactSupport cs).const_mul _
  have e1 : ∫ t, f x * smallBall r (t - x) = f x := by
    rw [integral_const_mul, integral_sub_right_eq_self (smallBall r), integral_smallBall hr, mul_one]
  have iB : IntegrableOn (fun t => ‖f t - f x‖) (Metric.closedBall x r) :=
    ((hf.integrableOn_isCompact (isCompact_closedBall x r)).sub
      (integrableOn_const (isCompact_closedBall x r).measure_lt_top.ne)).norm
  have e2 : ‖(∫ t, f t * smallBall r (t - x)) - f x‖ ≤
      ∫ t in Metric.closedBall x r, sourceMass⁻¹ * ((r ^ 3)⁻¹ * (15 / 2)) * ‖f t - f x‖ := by
    conv_lhs => rw [← e1, ← integral_sub i1 i2]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.closedBall x r)
      fun t ht => by rw [hz t ht, mul_zero, mul_zero, sub_zero]]
    refine norm_integral_le_of_norm_le (iB.const_mul _) (ae_of_all _ fun t => ?_)
    rw [← sub_mul, norm_mul, mul_comm, Real.norm_of_nonneg (smallBall_nonneg hr _)]
    exact mul_le_mul_of_nonneg_right (smallBall_le hr _) (norm_nonneg _)
  refine e2.trans_eq ?_
  rw [integral_const_mul, setAverage_eq, volume_closedBall_real x hr.le, smul_eq_mul, hK]
  field_simp
  ring

end PhyslibColdAtoms.DiluteGas
