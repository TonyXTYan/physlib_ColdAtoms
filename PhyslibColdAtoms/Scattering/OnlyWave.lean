/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.AverageByParts
import PhyslibColdAtoms.Scattering.WaveUnique

/-!
# The sum of all partial waves is the only scattering wave

## Overview

The partial-wave series `LongTail.waveInSpace` is a scattering wave in the sense of
`LongTail.IsScatteringWave`, so with `WaveUnique` it is the only one, and its amplitude
`LongTail.fullAmplitude` is the only amplitude.

## Key results

* `LongTail.solvesOnAverage_shape` : each partial wave solves the equation on average.
* `LongTail.isScatteringWave_waveInSpace` : the series is a scattering wave.
* `LongTail.isScatteringWave_iff` : **it is the only one**.
* `LongTail.eq_waveInSpace_of_contDiffAt` : the same for waves with two continuous derivatives.
* `ShortRange.isScatteringWave_iff` : the same for a finite range.

## Hypotheses

Of the potential only `|U| ≤ D/r⁶` from some distance on is used, and that it is measurable and bounded
outside the core. It may jump.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter Metric InnerProductSpace
open scoped Topology ContDiff Laplacian

/-! ## A. One partial wave solves the equation on average -/

/-- What holds at almost every distance holds at almost every point. -/
lemma ae_norm {P : ℝ → Prop} (h : ∀ᵐ r, P r) : ∀ᵐ x : Space3, P ‖x‖ := by
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have hf : (fun y : ℝ => y ^ (Module.finrank ℝ Space3 - 1) • N.indicator (fun _ => (1 : ℝ)) y)
      =ᵐ[volume.restrict (Ioi 0)] fun _ => 0 := by
    refine ae_restrict_of_ae ?_
    have h1 : ∀ᵐ y, y ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
    filter_upwards [h1] with y hy
    simp [hy]
  have hi : Integrable (fun x : Space3 => N.indicator (fun _ => (1 : ℝ)) ‖x‖) :=
    (integrable_fun_norm_addHaar volume).2 ((integrable_zero _ _ _).congr hf.symm)
  have h0 : ∫ x : Space3, N.indicator (fun _ => (1 : ℝ)) ‖x‖ = 0 := by
    rw [integral_fun_norm_addHaar volume, integral_congr_ae hf]
    simp
  have h2 := (integral_eq_zero_iff_of_nonneg (fun x => indicator_nonneg (fun _ _ => zero_le_one) _) hi).1 h0
  filter_upwards [h2] with x hx
  by_contra h3
  have h4 : ‖x‖ ∈ N := hN h3
  simp [h4] at hx

/-- The slope of a partial wave has bounded slopes close to every point. -/
private lemma exists_boundedLip_waveForm {e : Space3} (l : ℕ) {G G' : ℝ → ℝ} {I : Set ℝ} {M : ℝ}
    (h0 : BoundedLip I G M) (h1 : BoundedLip I G' M) {x : Space3} (hx : x ≠ 0) (hI : I ∈ 𝓝 ‖x‖) :
    ∃ C : ℝ, ∀ᶠ t in (𝓝 x).smallSets, BoundedLip t (waveForm e l G G') C := by
  have hn : ContDiffAt ℝ 1 (fun y : Space3 => ‖y‖⁻¹) x :=
    (contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.2 hx)
  have hn3 : ContDiffAt ℝ 1 (fun y : Space3 => (‖y‖ ^ 3)⁻¹) x :=
    ((contDiffAt_norm ℝ hx).pow 3).inv (pow_ne_zero 3 (norm_ne_zero_iff.2 hx))
  have hin : ContDiffAt ℝ 1 (fun y : Space3 => inner ℝ e y) x :=
    ((innerSL ℝ e).contDiff).contDiffAt
  have hid : ContDiffAt ℝ 1 (fun y : Space3 => innerSL ℝ y) x :=
    ((innerSL ℝ (E := Space3)).contDiff).contDiffAt
  have hcos : ContDiffAt ℝ 1 (cosAngle e) x := hin.mul hn
  have hP : ContDiff ℝ 1 (legendre l) := contDiff_infty.1 (contDiff_legendre l) 1
  have hP' : ContDiff ℝ 1 (legendre' l) := by
    have h := Polynomial.contDiff_aeval (𝕜 := ℝ) (Polynomial.derivative (legendreP l)) 1
    simp only [Polynomial.coe_aeval_eq_eval] at h
    exact h
  obtain ⟨C₂, -, k₂⟩ := BoundedLip.exists_of_contDiffAt (hn.smul hid : ContDiffAt ℝ 1 radialForm x)
  obtain ⟨C₃, -, k₃⟩ := BoundedLip.exists_of_contDiffAt
    ((hn.smul contDiffAt_const).sub ((hin.mul hn3).smul hid) : ContDiffAt ℝ 1 (angleForm e) x)
  obtain ⟨C₄, -, k₄⟩ := BoundedLip.exists_of_contDiffAt (hP.contDiffAt.comp x hcos)
  obtain ⟨C₅, -, k₅⟩ := BoundedLip.exists_of_contDiffAt (hP'.contDiffAt.comp x hcos)
  have k₆ : ∀ᶠ t in (𝓝 x).smallSets, t ⊆ {y | ‖y‖ ∈ I} := eventually_smallSets_subset.2
    (continuous_norm.continuousAt.preimage_mem_nhds hI)
  refine ⟨2 * (2 * M * C₄) * C₂ + 2 * (2 * M * C₅) * C₃, ?_⟩
  filter_upwards [k₂, k₃, k₄, k₅, k₆] with t b₂ b₃ b₄ b₅ ht
  exact (((h1.radial ht).smul b₄).smul b₂).add (((h0.radial ht).smul b₅).smul b₃)

namespace LongTail

variable {L : LongTail} {D R k : ℝ}

/-- The shape of one partial wave in space: `u_l(r)/r P_l`. -/
noncomputable def shape (L : LongTail) (l : ℕ) (k : ℝ) (e x : Space3) : ℝ :=
  L.radial l k ‖x‖ / ‖x‖ * legendre l (cosAngle e x)

/-- **Each partial wave solves the equation on average**, wherever the potential jumps. -/
theorem solvesOnAverage_shape {e : Space3} (he : ‖e‖ = 1) (l : ℕ) (k : ℝ) :
    SolvesOnAverage (L.coeff k) L.core (L.shape l k e) := by
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = fun r => L.radial l k r / r := ⟨_, rfl⟩
  obtain ⟨G', hG'⟩ : ∃ G' : ℝ → ℝ, G' = fun r => L.radialSlope l k r / r - L.radial l k r / r ^ 2 :=
    ⟨_, rfl⟩
  have hs : L.shape l k e = fun y => G ‖y‖ * legendre l (cosAngle e y) := by rw [hG]; rfl
  have hu := L.radialSolution l k
  have hdG : ∀ r, L.core < r → HasDerivAt G (G' r) r := fun r hr => by
    have hr0 := (L.core_nonneg.trans_lt hr).ne'
    rw [hG, hG']
    refine ((hu.hasDerivAt r hr).div (hasDerivAt_id' r) hr0).congr_deriv ?_
    field_simp
  have hne : ∀ x : Space3, L.core < ‖x‖ → x ≠ 0 := fun x hx =>
    norm_pos_iff.1 (L.core_nonneg.trans_lt hx)
  have hder : ∀ x, L.core < ‖x‖ → HasFDerivAt (L.shape l k e) (waveForm e l G G' x) x := fun x hx => by
    rw [hs]; exact hasFDerivAt_wave e l (hne x hx) (hdG _ hx)
  have hΩ : IsOpen {x : Space3 | L.core < ‖x‖} := isOpen_lt continuous_const continuous_norm
  have hev : ∀ x, L.core < ‖x‖ → fderiv ℝ (L.shape l k e) =ᶠ[𝓝 x] waveForm e l G G' := fun x hx => by
    filter_upwards [hΩ.mem_nhds hx] with y hy using (hder y hy).fderiv
  refine solvesOnAverage_of_ae (fun x hx => (hder x hx).differentiableAt) (fun x hx => ?_) ?_
  · obtain ⟨a, ha, hax⟩ := exists_between hx
    have ha0 := L.core_nonneg.trans_lt ha
    have hxb : ‖x‖ < ‖x‖ + 1 := lt_add_one _
    have hab : a ≤ ‖x‖ + 1 := (hax.trans hxb).le
    obtain ⟨C, hC0, hC⟩ := TailWave.exists_boundedLip (U := L.U) (k := k) ha0 hab
      (W := L.bound + k ^ 2) (fun r => (L.coeff_boundedBy k).abs_le r)
    have hT := L.tailWave l k ha
    have cu : ContinuousOn (L.radial l k) (Icc a (‖x‖ + 1)) := fun r hr =>
      (hT.hasDerivAt r hr.1).continuousAt.continuousWithinAt
    have cp : ContinuousOn (L.radialSlope l k) (Icc a (‖x‖ + 1)) := by
      have := (hT.ac _ hab).continuousOn
      rwa [uIcc_of_le hab] at this
    obtain ⟨C₁, h₁⟩ := isCompact_Icc.exists_bound_of_continuousOn cu
    obtain ⟨C₂, h₂⟩ := isCompact_Icc.exists_bound_of_continuousOn cp
    obtain ⟨b0, b1⟩ := hC l _ _ (max 0 (max C₁ C₂)) hT (le_max_left _ _) fun r hr =>
      ⟨(h₁ r hr).trans ((le_max_left _ _).trans (le_max_right _ _)),
        (h₂ r hr).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
    rw [← hG] at b0
    rw [← hG'] at b1
    obtain ⟨K, hK⟩ := exists_boundedLip_waveForm (e := e) l b0 b1 (hne x hx) (Ioo_mem_nhds hax hxb)
    refine ⟨K, ?_⟩
    filter_upwards [hK, eventually_smallSets_subset.2 (hev x hx)] with t ht hts
    exact ⟨fun y hy => by rw [show fderiv ℝ (L.shape l k e) y = _ from hts hy]; exact ht.le y hy,
      fun y hy z hz => by
        rw [show fderiv ℝ (L.shape l k e) y = _ from hts hy,
          show fderiv ℝ (L.shape l k e) z = _ from hts hz]
        exact ht.lip y hy z hz⟩
  · filter_upwards [ae_norm hu.eq] with x hx hcx
    have hr0 := (L.core_nonneg.trans_lt hcx).ne'
    have hG2 : HasDerivAt G' ((l * (l + 1) / ‖x‖ ^ 2 + L.coeff k ‖x‖) * L.radial l k ‖x‖ / ‖x‖ -
        2 * L.radialSlope l k ‖x‖ / ‖x‖ ^ 2 + 2 * L.radial l k ‖x‖ / ‖x‖ ^ 3) ‖x‖ := by
      rw [hG']
      refine (((hx hcx).div (hasDerivAt_id' _) hr0).sub ((hu.hasDerivAt _ hcx).div
        (hasDerivAt_pow 2 _) (pow_ne_zero 2 hr0))).congr_deriv ?_
      push_cast
      field_simp
      ring
    obtain ⟨h1, h2⟩ := laplacian_partialWave e he l (hne x hcx) (G := G) (G' := G')
      (by filter_upwards [lt_mem_nhds hcx] with r hr using hdG r hr) hG2
    rw [← hs] at h1 h2
    refine ⟨h1.fderiv, h2.trans ?_⟩
    rw [shape, hG, hG']
    field_simp
    ring

/-! ## B. Sizes from the core on -/

section Sizes

variable (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6) (hk : 0 < k)
include hR hD hk

/-- **Sizes for every wave from the core on**, up to a given distance, with a convergent sum. -/
lemma exists_sizes_start {b : ℝ} (hb : L.core < b) : ∃ Q : ℕ → ℝ, (∀ l, 0 ≤ Q l) ∧
    (∀ l, ∀ r ∈ Ioc L.core b, |L.radial l k r| ≤ Q l * L.farNorm l k) ∧
    Summable fun l : ℕ => 2 * ((l : ℝ) + 1) * Q l := by
  obtain ⟨D', hD'⟩ := exists_tail_const hR hD
  have hb0 := L.core_nonneg.trans_lt hb
  obtain ⟨K, hKe⟩ : ∃ K, K = 3 * (8 * k * b) ^ 10 := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hKe]; positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 (exists_value_bound_start hD' hk hb0)
  -- any single wave
  have h1 : ∀ l, ∃ q, 0 ≤ q ∧ ∀ r ∈ Ioc L.core b, |L.radial l k r| ≤ q * L.farNorm l k := fun l => by
    obtain ⟨u0, -, -⟩ := L.radial_begins l k
    have h2 : ∀ᶠ r in 𝓝[>] L.core, |L.radial l k r| < 1 := by
      have := u0.abs
      rw [abs_zero] at this
      exact this.eventually_lt_const one_pos
    obtain ⟨a, ha, ha'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 h2
    have ha : L.core < a := ha
    obtain ⟨a₁, ha1, ha2⟩ := exists_between ha
    have cu : ContinuousOn (L.radial l k) (Icc a₁ b) := fun r hr =>
      ((L.radialSolution l k).hasDerivAt r (ha1.trans_le hr.1)).continuousAt.continuousWithinAt
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn cu
    have hn := farNorm_pos hR hD hk l
    refine ⟨max 1 C / L.farNorm l k, by positivity, fun r hr => ?_⟩
    rw [div_mul_cancel₀ _ hn.ne']
    rcases le_or_gt a₁ r with h | h
    · exact (hC r ⟨h, hr.2⟩).trans (le_max_right _ _)
    · have h3 : |L.radial l k r| < 1 := ha' ⟨hr.1, h.trans ha2⟩
      exact h3.le.trans (le_max_left _ _)
  choose q hq0 hq using h1
  refine ⟨fun l => if N ≤ l then K * (((l : ℝ) + 1) ^ 9)⁻¹ else q l, fun l => ?_, fun l r hr => ?_, ?_⟩
  · dsimp only; split_ifs
    · positivity
    · exact hq0 l
  · dsimp only; split_ifs with h
    · rw [hKe]; exact hN l h r hr.1 (by linarith [hr.2])
    · exact hq l r hr
  · have h2 : Summable fun l : ℕ => 2 * K * (((l : ℝ) + 1) ^ 8)⁻¹ := by
      have h3 := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (show 1 < 8 by norm_num))
      refine (h3.mul_left (2 * K)).congr fun l => ?_
      push_cast
      rw [one_div]
    refine h2.congr_atTop ?_
    filter_upwards [eventually_ge_atTop N] with l hl
    rw [ite_eq_left hl]
    field_simp

variable {e : Space3} (he : ‖e‖ = 1)
include he

/-- The size of each term of the series, from the core on. -/
lemma exists_spaceTerm_bound {b : ℝ} (hb : L.core < b) : ∃ q : ℕ → ℝ, Summable q ∧ (∀ l, 0 ≤ q l) ∧
    ∀ l x, L.core < ‖x‖ → ‖x‖ ≤ b → ‖x‖ * ‖L.spaceTerm k e l x‖ ≤ q l := by
  obtain ⟨Q, hQ0, hQ, hQs⟩ := exists_sizes_start hR hD hk hb
  refine ⟨fun l => k⁻¹ * (2 * ((l : ℝ) + 1) * Q l), hQs.mul_left _, fun l => ?_, fun l x hx hxb => ?_⟩
  · have := hQ0 l; positivity
  have hr0 := L.core_nonneg.trans_lt hx
  have hn := farNorm_pos hR hD hk l
  have h1 := hQ l ‖x‖ ⟨hx, hxb⟩
  have h2 := abs_legendre_le_one l (abs_cosAngle_le he x)
  have h3 : ‖(2 * (l : ℂ) + 1)‖ = 2 * (l : ℝ) + 1 := by
    rw [show (2 * (l : ℂ) + 1) = ((2 * (l : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [spaceTerm, norm_mul, norm_div, norm_mul, h3, norm_pow, Complex.norm_I, one_pow, mul_one,
    norm_farFactor, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (mul_pos hk hr0)]
  have h4 : 0 ≤ Q l * L.farNorm l k / (k * ‖x‖) := by have := hQ0 l; positivity
  calc ‖x‖ * ((2 * l + 1) / L.farNorm l k * (|L.radial l k ‖x‖| / (k * ‖x‖) * |legendre l (cosAngle e x)|))
      ≤ ‖x‖ * ((2 * l + 1) / L.farNorm l k * (Q l * L.farNorm l k / (k * ‖x‖) * 1)) := by gcongr
    _ = k⁻¹ * ((2 * l + 1) * Q l) := by field_simp
    _ ≤ k⁻¹ * (2 * ((l : ℝ) + 1) * Q l) := by
        have := hQ0 l
        gcongr
        linarith

omit hR hD he in
/-- The terms are continuous beyond the core. -/
lemma continuousOn_spaceTerm (l : ℕ) : ContinuousOn (L.spaceTerm k e l) {x | L.core < ‖x‖} := by
  intro x hx
  have hx : L.core < ‖x‖ := hx
  have hr0 : ‖x‖ ≠ 0 := (L.core_nonneg.trans_lt hx).ne'
  have c1 : ContinuousAt (fun x : Space3 => L.radial l k ‖x‖) x :=
    ((L.radialSolution l k).hasDerivAt _ hx).continuousAt.comp continuous_norm.continuousAt
  have c2 : ContinuousAt (fun x : Space3 => legendre l (cosAngle e x)) x :=
    (continuous_legendre l).continuousAt.comp
      (hasFDerivAt_cosAngle e (norm_ne_zero_iff.1 hr0)).continuousAt
  have c3 : ContinuousAt (fun x : Space3 => k * ‖x‖) x := by fun_prop
  have c4 : ContinuousAt (fun x : Space3 => L.radial l k ‖x‖ / (k * ‖x‖) * legendre l (cosAngle e x)) x :=
    (c1.div c3 (mul_ne_zero hk.ne' hr0)).mul c2
  have c5 : ContinuousAt (fun x : Space3 => ((L.radial l k ‖x‖ / (k * ‖x‖) *
      legendre l (cosAngle e x) : ℝ) : ℂ)) x := Complex.continuous_ofReal.continuousAt.comp c4
  refine ContinuousAt.continuousWithinAt ?_
  unfold spaceTerm
  exact continuousAt_const.mul c5

/-! ## C. The series is a scattering wave -/

/-- **The sum of all partial waves is a scattering wave**, wherever the potential jumps. -/
theorem isScatteringWave_waveInSpace :
    L.IsScatteringWave k e (L.waveInSpace k e) (L.fullAmplitude k e) where
  far := tendstoUniformly_waveInSpace hR hD hk he
  continuousOn := by
    intro x hx
    have hx : L.core < ‖x‖ := hx
    obtain ⟨a, ha, hax⟩ := exists_between hx
    have ha0 := L.core_nonneg.trans_lt ha
    obtain ⟨q, hq, hq0, hb⟩ := exists_spaceTerm_bound hR hD hk he (hx.trans (lt_add_one _))
    have h1 : ContinuousOn (L.waveInSpace k e) {y | a < ‖y‖ ∧ ‖y‖ < ‖x‖ + 1} := by
      refine continuousOn_tsum (u := fun l => a⁻¹ * q l) (fun l =>
        (continuousOn_spaceTerm hk l).mono fun y hy => ha.trans hy.1) (hq.mul_left _)
        fun l y hy => ?_
      have h2 := hb l y (ha.trans hy.1) hy.2.le
      rw [le_inv_mul_iff₀ ha0]
      exact (mul_le_mul_of_nonneg_right hy.1.le (norm_nonneg _)).trans h2
    refine (h1.continuousAt ?_).continuousWithinAt
    exact ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨hax, show ‖x‖ < ‖x‖ + 1 from lt_add_one _⟩
  core := by
    have hb : L.core < L.core + 1 := lt_add_one _
    obtain ⟨q, hq, hq0, hqb⟩ := exists_spaceTerm_bound hR hD hk he hb
    have hev : ∀ᶠ x : Space3 in comap norm (𝓝[>] L.core), L.core < ‖x‖ ∧ ‖x‖ ≤ L.core + 1 := by
      refine Filter.Eventually.comap (p := fun r => L.core < r ∧ r ≤ L.core + 1) ?_ _
      filter_upwards [Ioo_mem_nhdsGT hb] with r hr using ⟨hr.1, hr.2.le⟩
    have hterm : ∀ l, Tendsto (fun x : Space3 => (‖x‖ : ℂ) * L.spaceTerm k e l x)
        (comap norm (𝓝[>] L.core)) (𝓝 0) := fun l => by
      obtain ⟨u0, -, -⟩ := L.radial_begins l k
      obtain ⟨A, hA⟩ : ∃ A, A = ‖(2 * (l : ℂ) + 1) * Complex.I ^ l / L.farFactor l k‖ := ⟨_, rfl⟩
      have hA0 : 0 ≤ A := by rw [hA]; positivity
      have h1 : Tendsto (fun x : Space3 => A * k⁻¹ * |L.radial l k ‖x‖|) (comap norm (𝓝[>] L.core))
          (𝓝 0) := by
        have h2 := ((u0.comp (tendsto_comap (f := fun x : Space3 => ‖x‖))).abs).const_mul (A * k⁻¹)
        rw [abs_zero, mul_zero] at h2
        exact h2
      refine squeeze_zero_norm' ?_ h1
      filter_upwards [hev] with x hx
      have hr0 := L.core_nonneg.trans_lt hx.1
      have h2 := abs_legendre_le_one l (abs_cosAngle_le he x)
      rw [spaceTerm, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hr0.le,
        Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (mul_pos hk hr0)]
      rw [← hA]
      calc ‖x‖ * (A * (|L.radial l k ‖x‖| / (k * ‖x‖) * |legendre l (cosAngle e x)|))
          ≤ ‖x‖ * (A * (|L.radial l k ‖x‖| / (k * ‖x‖) * 1)) := by gcongr
        _ = A * k⁻¹ * |L.radial l k ‖x‖| := by field_simp
    have hsum := tendsto_tsum_of_dominated_convergence (f := fun (x : Space3) l =>
      (‖x‖ : ℂ) * L.spaceTerm k e l x) (g := fun _ => 0) hq hterm (by
        filter_upwards [hev] with x hx l
        rw [norm_mul, Complex.norm_real, norm_norm]
        exact hqb l x hx.1 hx.2)
    rw [tsum_zero] at hsum
    have h2 := hsum.norm
    rw [norm_zero] at h2
    refine h2.congr fun x => ?_
    rw [tsum_mul_left, norm_mul, Complex.norm_real, norm_norm, waveInSpace]
  equation := by
    intro ζ hζ
    -- a shell that holds the test function
    obtain ⟨a, b, ha, hab, hsh⟩ : ∃ a b, L.core < a ∧ a < b ∧ ∀ x ∈ tsupport ζ, a ≤ ‖x‖ ∧ ‖x‖ ≤ b := by
      rcases (tsupport ζ).eq_empty_or_nonempty with h | h
      · exact ⟨L.core + 1, L.core + 2, by linarith, by linarith, fun x hx => by rw [h] at hx; exact hx.elim⟩
      · obtain ⟨y, hy, hy'⟩ := hζ.compact.isCompact.exists_isMinOn h continuous_norm.continuousOn
        obtain ⟨z, hz, hz'⟩ := hζ.compact.isCompact.exists_isMaxOn h continuous_norm.continuousOn
        have h1 : ‖y‖ ≤ ‖z‖ := hy' hz
        exact ⟨‖y‖, ‖z‖ + 1, hζ.beyond hy, by linarith, fun x hx => ⟨hy' hx, (hz' hx).trans (by linarith)⟩⟩
    have ha0 := L.core_nonneg.trans_lt ha
    obtain ⟨q, hq, hq0, hqb⟩ := exists_spaceTerm_bound hR hD hk he (ha.trans hab)
    obtain ⟨Z, hZ⟩ : ∃ Z : Space3 → ℝ, Z = fun x => (Δ ζ) x - L.coeff k ‖x‖ * ζ x := ⟨_, rfl⟩
    have hZ0 : ∀ x, x ∉ tsupport ζ → Z x = 0 := fun x hx => by
      rw [hZ]
      simp only [laplacian_eq_zero_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, mul_zero, sub_zero]
    have hZi : Integrable Z := by
      have h1 := hζ.integrable (L.coeff_boundedBy k) (φ := fun _ => (1 : ℝ)) continuousOn_const
      simpa only [smul_eq_mul, mul_one, ← hZ] using h1
    have hbound : ∀ l x, x ∈ tsupport ζ → ‖L.spaceTerm k e l x‖ ≤ a⁻¹ * q l := fun l x hx => by
      obtain ⟨h1, h2⟩ := hsh x hx
      rw [le_inv_mul_iff₀ ha0]
      exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans (hqb l x (ha.trans_le h1) h2)
    have hterm : ∀ l, Integrable (fun x => Z x • L.spaceTerm k e l x) ∧
        ∫ x, Z x • L.spaceTerm k e l x = 0 := fun l => by
      constructor
      · have h1 := hζ.integrable (L.coeff_boundedBy k) (continuousOn_spaceTerm (e := e) hk l)
        rw [hZ]; exact h1
      · have h1 := solvesOnAverage_shape (L := L) he l k ζ hζ
        have e1 : ∀ x, Z x • L.spaceTerm k e l x =
            ((2 * l + 1) * Complex.I ^ l / L.farFactor l k * (k⁻¹ : ℝ)) *
              ((((Δ ζ) x - L.coeff k ‖x‖ * ζ x) • L.shape l k e x : ℝ) : ℂ) := fun x => by
          rw [hZ, spaceTerm, shape, Complex.real_smul, smul_eq_mul,
            show L.radial l k ‖x‖ / (k * ‖x‖) = k⁻¹ * (L.radial l k ‖x‖ / ‖x‖) by
              rw [div_mul_eq_div_div_swap]; ring]
          push_cast
          ring
        simp only [e1]
        rw [integral_const_mul, integral_complex_ofReal, h1, Complex.ofReal_zero, mul_zero]
    have hs := hasSum_integral_of_dominated_convergence (μ := (volume : Measure Space3))
      (F := fun l x => Z x • L.spaceTerm k e l x) (f := fun x => Z x • L.waveInSpace k e x)
      (fun l x => ‖Z x‖ * (a⁻¹ * q l)) (fun l => (hterm l).1.aestronglyMeasurable)
      (fun l => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => (hq.mul_left _).mul_left _) ?_
      (ae_of_all _ fun x => ?_)
    · simp only [(hterm _).2] at hs
      have h1 := hs.unique hasSum_zero
      rw [hZ] at h1
      exact h1
    · rw [norm_smul]
      by_cases hx : x ∈ tsupport ζ
      · exact mul_le_mul_of_nonneg_left (hbound l x hx) (norm_nonneg _)
      · rw [hZ0 x hx]; simp
    · simp only [tsum_mul_left]
      exact hZi.norm.mul_const _
    · by_cases hx : x ∈ tsupport ζ
      · exact (Summable.of_norm_bounded (hq.mul_left a⁻¹) fun l => hbound l x hx).hasSum.const_smul (Z x)
      · simp only [hZ0 x hx, zero_smul]
        exact hasSum_zero

/-- **The sum of all partial waves is the only scattering wave.** A wave that solves the equation on
average beyond the core, with `rψ → 0` at the core and the form `e^{ik·x} + f(n)e^{ikr}/r` far away
in every direction at once, is this sum, and `f` is its amplitude. There is no condition on the
energy, and none on the potential other than the tail. -/
theorem isScatteringWave_iff {ψ : Space3 → ℂ} {f : Direction → ℂ} :
    L.IsScatteringWave k e ψ f ↔
      (∀ x, L.core < ‖x‖ → ψ x = L.waveInSpace k e x) ∧ f = L.fullAmplitude k e := by
  have h0 := isScatteringWave_waveInSpace hR hD hk he
  refine ⟨fun h => h.unique hR hD hk h0, fun ⟨h1, h2⟩ => ⟨h0.continuousOn.congr h1, ?_, ?_, ?_⟩⟩
  · refine h0.core.congr' ?_
    have : ∀ᶠ x : Space3 in comap norm (𝓝[>] L.core), L.core < ‖x‖ :=
      Filter.Eventually.comap (p := fun r => L.core < r) self_mem_nhdsWithin _
    filter_upwards [this] with x hx
    rw [h1 x hx]
  · intro ζ hζ
    rw [← h0.equation ζ hζ]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ tsupport ζ
    · simp only [h1 x (hζ.beyond hx)]
    · simp only [laplacian_eq_zero_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, mul_zero,
        sub_zero, zero_smul]
  · rw [h2]
    refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformly_iff.1 h0.far ε hε, eventually_gt_atTop L.core] with r hr hrc n
    have h3 : ‖r • (n : Space3)‖ = r := by
      rw [norm_smul, norm_direction, Real.norm_of_nonneg (L.core_nonneg.trans_lt hrc).le, mul_one]
    rw [h1 _ (by rw [h3]; exact hrc)]
    exact hr n

/-- **The same for a classical solution**, with two continuous derivatives and `Δψ = (U - k²)ψ` at
every point beyond the core. -/
theorem eq_waveInSpace_of_contDiffAt {ψ : Space3 → ℂ} {f : Direction → ℂ}
    (hψ : ∀ x, L.core < ‖x‖ → ContDiffAt ℝ 2 ψ x)
    (heq : ∀ x, L.core < ‖x‖ → (Δ ψ) x = (L.coeff k ‖x‖ : ℝ) * ψ x)
    (hcore : Tendsto (fun x => ‖x‖ * ‖ψ x‖) (comap norm (𝓝[>] L.core)) (𝓝 0))
    (hfar : TendstoUniformly (fun (r : ℝ) (n : Direction) =>
      r * Complex.exp (-(Complex.I * (k * r : ℝ))) * (ψ (r • (n : Space3)) -
        Complex.exp (Complex.I * (k * r * inner ℝ e (n : Space3) : ℝ)))) f atTop) :
    (∀ x, L.core < ‖x‖ → ψ x = L.waveInSpace k e x) ∧ f = L.fullAmplitude k e :=
  (isScatteringWave_iff hR hD hk he).1
    ⟨fun x hx => (hψ x hx).continuousAt.continuousWithinAt, hcore,
      solvesOnAverage_of_contDiffAt (L.coeff_boundedBy k) hψ heq, hfar⟩

end Sizes

end LongTail

/-- **For a potential of finite range** the sum of all partial waves is the only scattering wave. -/
theorem ShortRange.isScatteringWave_iff (S : ShortRange) (hcR : S.core < S.range) {k : ℝ} (hk : 0 < k)
    {e : Space3} (he : ‖e‖ = 1) {ψ : Space3 → ℂ} {f : Direction → ℂ} :
    (LongTail.ofShortRange S).IsScatteringWave k e ψ f ↔
      (∀ x, S.core < ‖x‖ → ψ x = S.waveInSpace k e x) ∧ f = S.fullAmplitude k e := by
  rw [← ShortRange.fullAmplitude_ofShortRange S hk hcR e]
  exact LongTail.isScatteringWave_iff (ShortRange.core_lt_ofShortRange S)
    (ShortRange.tail_ofShortRange S) hk he

end PhyslibColdAtoms.Scattering
