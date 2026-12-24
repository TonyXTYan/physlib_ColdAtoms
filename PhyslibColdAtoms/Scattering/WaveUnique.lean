/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.WaveFarAway
import PhyslibColdAtoms.Scattering.WeakWave

/-!
# There is only one scattering wave

## Overview

A scattering wave solves `Δψ = (U - k²)ψ` beyond the core, `rψ` vanishes at the core, and far away it is
`e^{ik·x} + f(n)e^{ikr}/r` in every direction at once. Two such waves are the same. Their difference has
no plane wave left. Its projection on any `P_l` about any axis solves the radial equation and vanishes
at the core, so it is a multiple of the regular wave, which is a standing wave far away. The
difference only goes out, so the multiple is zero, and the projections leave nothing out.

## Key results

* `LongTail.IsScatteringWave` : what a scattering wave is.
* `LongTail.eq_zero_of_only_outgoing` : a wave that only goes out is zero.
* `LongTail.IsScatteringWave.unique` : there is at most one scattering wave.

## Hypotheses

The equation is asked for on average (`SolvesOnAverage`), which allows a potential that jumps. For no
core, `rψ → 0` at the centre rules out waves that start like `1/r`.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter Metric
open scoped Topology Laplacian

/-- **A scattering wave** of the relative motion at wave number `k` for a beam along `e`, with the
amplitude `f(n)`. Beyond the core it is continuous and solves `Δψ = (U - k²)ψ` on average, `rψ`
vanishes at the core, and far away it is `e^{ik·x} + f(n)e^{ikr}/r` in every direction at once. -/
structure LongTail.IsScatteringWave (L : LongTail) (k : ℝ) (e : Space3) (ψ : Space3 → ℂ)
    (f : Direction → ℂ) : Prop where
  continuousOn : ContinuousOn ψ {x | L.core < ‖x‖}
  core : Tendsto (fun x => ‖x‖ * ‖ψ x‖) (comap norm (𝓝[>] L.core)) (𝓝 0)
  equation : SolvesOnAverage (L.coeff k) L.core ψ
  far : TendstoUniformly (fun (r : ℝ) (n : Direction) => r * Complex.exp (-(Complex.I * (k * r : ℝ))) *
    (ψ (r • (n : Space3)) - Complex.exp (Complex.I * (k * r * inner ℝ e (n : Space3) : ℝ)))) f atTop

namespace LongTail

variable {L : LongTail} {D R k : ℝ}

/-- The regular partial wave as a solution of the radial equation. -/
lemma radialSolution (l : ℕ) (k : ℝ) :
    RadialSolution (fun r => l * (l + 1) / r ^ 2 + L.coeff k r) L.core (L.radial l k)
      (L.radialSlope l k) where
  hasDerivAt r hr := by
    obtain ⟨b, hb, hbr⟩ := exists_between hr
    exact (L.tailWave l k hb).hasDerivAt r hbr.le
  ac x hx y hy := by
    obtain ⟨b, hb, hbr⟩ := exists_between (lt_min hx hy)
    have h := L.tailWave l k hb
    have hm : b ≤ max x y := hbr.le.trans ((min_le_left x y).trans (le_max_left x y))
    refine (h.ac (max x y) hm).mono fun z hz => ?_
    rw [uIcc_of_le hm]
    exact ⟨hbr.le.trans hz.1, hz.2⟩
  eq := by
    have h1 : ∀ n : ℕ, ∀ᵐ r, L.core + ((n : ℝ) + 1)⁻¹ < r → HasDerivAt (L.radialSlope l k)
        ((l * (l + 1) / r ^ 2 + (L.U r - k ^ 2)) * L.radial l k r) r := fun n =>
      (L.tailWave l k (lt_add_of_pos_right _ (by positivity))).eq
    filter_upwards [ae_all_iff.2 h1] with r hr hcr
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hcr)
    refine hr n ?_
    rw [one_div] at hn
    linarith

/-- How the regular partial wave starts at the core. -/
lemma radial_begins (l : ℕ) (k : ℝ) : Tendsto (L.radial l k) (𝓝[>] L.core) (𝓝 0) ∧
    (∃ P, Tendsto (L.radialSlope l k) (𝓝[>] L.core) (𝓝 P)) ∧ ∀ᶠ r in 𝓝[>] L.core, 0 < L.radial l k r := by
  have hb : L.core ≤ L.core + 1 := by linarith
  have h := (L.cut (L.core + 1) hb).radialFrom_radial l k
  have hev : ∀ᶠ r in 𝓝[>] L.core, r ∈ Icc L.core (L.core + 1) := by
    filter_upwards [Ioo_mem_nhdsGT (show L.core < L.core + 1 by linarith)] with r hr
      using ⟨hr.1.le, hr.2.le⟩
  refine ⟨h.start.congr' ?_, ?_, ?_⟩
  · filter_upwards [hev] with r hr using (radial_eq_cut hb l k hr).1.symm
  · obtain ⟨P, hP⟩ := h.slope
    refine ⟨P, hP.congr' ?_⟩
    filter_upwards [hev] with r hr using (radial_eq_cut hb l k hr).2.symm
  · filter_upwards [hev, h.pos] with r hr hp
    rwa [(radial_eq_cut hb l k hr).1]

section Zero

variable {φ : Space3 → ℂ} {g : Direction → ℂ}

/-- A bound close to the core, in every direction at once. -/
private lemma eventually_small (h0 : Tendsto (fun x => ‖x‖ * ‖φ x‖) (comap norm (𝓝[>] L.core)) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] L.core, ∀ n : Direction, r * ‖φ (r • (n : Space3))‖ < ε := by
  have h1 := h0.eventually_lt_const hε
  rw [eventually_comap] at h1
  filter_upwards [h1, self_mem_nhdsWithin] with r hr hcr n
  have hr0 : 0 < r := L.core_nonneg.trans_lt hcr
  have hn : ‖r • (n : Space3)‖ = r := by
    rw [norm_smul, norm_direction, Real.norm_of_nonneg hr0.le, mul_one]
  have := hr _ hn
  rwa [hn] at this

lemma continuous_shell {E : Type*} [NormedAddCommGroup E] {φ : Space3 → E}
    (hc : ContinuousOn φ {x | L.core < ‖x‖}) {r : ℝ} (hr : L.core < r) :
    Continuous fun n : Direction => φ (r • (n : Space3)) := by
  have hr0 : 0 < r := L.core_nonneg.trans_lt hr
  refine hc.comp_continuous (continuous_subtype_val.const_smul r) fun n => ?_
  rw [mem_ofPred_eq, norm_smul, norm_direction, Real.norm_of_nonneg hr0.le, mul_one]
  exact hr

/-- One real part of a wave: every projection is a multiple of the regular partial wave. -/
private lemma projection_eq {φ : Space3 → ℝ} (hc : ContinuousOn φ {x | L.core < ‖x‖})
    (h0 : ∀ ε, 0 < ε → ∀ᶠ r in 𝓝[>] L.core, ∀ n : Direction, r * ‖φ (r • (n : Space3))‖ < ε)
    (hs : SolvesOnAverage (L.coeff k) L.core φ) (l : ℕ) (m : Direction)
    (hne : ∀ r, L.core < r → L.radial l k r ≠ 0 ∨ L.radialSlope l k r ≠ 0) :
    ∃ C : ℝ, ∀ r, L.core < r → projection l m φ r = C * L.radial l k r := by
  have hcp : ContinuousOn (projection l m φ) (Ioi L.core) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : LocallyCompactSpace (Ioi L.core) := isOpen_Ioi.locallyCompactSpace
    have h1 : Continuous fun r : Ioi L.core => ∫ n : Direction, φ ((r : ℝ) • (n : Space3)) *
        legendre l (inner ℝ (n : Space3) (m : Space3)) ∂solidAngle := by
      have h2 := continuous_parametric_integral_of_continuous (μ := solidAngle)
        (f := fun (r : Ioi L.core) (n : Direction) => φ ((r : ℝ) • (n : Space3)) *
          legendre l (inner ℝ (n : Space3) (m : Space3))) (s := univ) ?_ isCompact_univ
      · simpa only [Measure.restrict_univ] using h2
      · refine Continuous.mul ?_ ((continuous_legendre l).comp
          ((continuous_subtype_val.comp continuous_snd).inner continuous_const))
        refine hc.comp_continuous ((continuous_subtype_val.comp continuous_fst).smul
          (continuous_subtype_val.comp continuous_snd)) fun y => ?_
        have hr : L.core < (y.1 : ℝ) := y.1.2
        rw [mem_ofPred_eq, norm_smul, norm_direction,
          Real.norm_of_nonneg (L.core_nonneg.trans_lt hr).le, mul_one]
        exact hr
    exact continuous_subtype_val.mul h1
  have hW : LocallyIntegrableOn (fun r => l * (l + 1) / r ^ 2 + L.coeff k r) (Ioi L.core) := by
    refine LocallyIntegrableOn.add ?_ ?_
    · refine ContinuousOn.locallyIntegrableOn ?_ measurableSet_Ioi
      exact ContinuousOn.div continuousOn_const (continuous_pow 2).continuousOn
        fun r hr => pow_ne_zero 2 (L.core_nonneg.trans_lt hr).ne'
    · refine LocallyIntegrable.locallyIntegrableOn ?_ _
      refine (locallyIntegrable_const (L.bound + k ^ 2)).mono
        (L.coeff_boundedBy k).meas.aestronglyMeasurable (ae_of_all _ fun r => ?_)
      exact ((L.coeff_boundedBy k).abs_le r).trans (le_abs_self _)
  obtain ⟨a', ha⟩ := exists_radialSolution hcp hW fun τ hτ =>
    integral_projection_mul L.core_nonneg (L.coeff_boundedBy k) hc hs l m hτ
  have ha0 : Tendsto (projection l m φ) (𝓝[>] L.core) (𝓝 0) := by
    obtain ⟨M, hM⟩ : ∃ M, ∀ n : Direction, |legendre l (inner ℝ (n : Space3) (m : Space3))| ≤ M :=
      ⟨1, fun n => abs_legendre_le_one l (abs_inner_directions_le n m)⟩
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨A, hA⟩ : ∃ A, A = (|M| + 1) * (solidAngle.real univ + 1) := ⟨_, rfl⟩
    have hs0 : 0 ≤ solidAngle.real univ := measureReal_nonneg
    have hA0 : 0 < A := by rw [hA]; positivity
    filter_upwards [h0 (ε / A) (by positivity), self_mem_nhdsWithin] with r hr hcr
    have hr0 : 0 < r := L.core_nonneg.trans_lt hcr
    rw [dist_zero_right, projection, ← integral_const_mul]
    have h2 : ‖∫ n : Direction, r * (φ (r • (n : Space3)) *
        legendre l (inner ℝ (n : Space3) (m : Space3))) ∂solidAngle‖ ≤
        ε / A * (|M| + 1) * solidAngle.real univ := by
      refine norm_integral_le_of_norm_le_const (ae_of_all _ fun n => ?_)
      rw [← mul_assoc, norm_mul, norm_mul, Real.norm_of_nonneg hr0.le]
      exact mul_le_mul (hr n).le ((hM n).trans ((le_abs_self M).trans (by linarith)))
        (norm_nonneg _) (by positivity)
    refine h2.trans_lt ?_
    have h3 : ε = ε / A * (|M| + 1) * (solidAngle.real univ + 1) := by
      rw [mul_assoc, ← hA]; field_simp
    have h4 : 0 < ε / A * (|M| + 1) := by positivity
    calc _ < ε / A * (|M| + 1) * (solidAngle.real univ + 1) := by
          exact mul_lt_mul_of_pos_left (lt_add_one _) h4
      _ = ε := h3.symm
  obtain ⟨u0, ⟨P, hP⟩, upos⟩ := L.radial_begins l k
  exact ha.exists_eq_mul (L.radialSolution l k)
    (fun r hr => ha.wronskian_eq_zero (L.radialSolution l k) u0 upos hP ha0 hr) hne

variable (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6) (hk : 0 < k)
include hR hD hk

/-- **A wave without a beam is zero**: if `φ` solves the equation, `rφ` vanishes at the core and
`φ` only goes out far away, there is nothing. -/
theorem eq_zero_of_only_outgoing (hc : ContinuousOn φ {x | L.core < ‖x‖})
    (h0 : Tendsto (fun x => ‖x‖ * ‖φ x‖) (comap norm (𝓝[>] L.core)) (𝓝 0))
    (hs : SolvesOnAverage (L.coeff k) L.core φ)
    (hf : TendstoUniformly (fun (r : ℝ) (n : Direction) =>
      r * Complex.exp (-(Complex.I * (k * r : ℝ))) * φ (r • (n : Space3))) g atTop)
    {x : Space3} (hx : L.core < ‖x‖) : φ x = 0 := by
  have hcr : ContinuousOn (fun x => (φ x).re) {x | L.core < ‖x‖} := Complex.continuous_re.comp_continuousOn hc
  have hci : ContinuousOn (fun x => (φ x).im) {x | L.core < ‖x‖} := Complex.continuous_im.comp_continuousOn hc
  have hsr : SolvesOnAverage (L.coeff k) L.core fun x => (φ x).re := fun ζ hζ => by
    have h1 := congrArg Complex.reCLM (hs ζ hζ)
    rw [← ContinuousLinearMap.integral_comp_comm _ (hζ.integrable (L.coeff_boundedBy k) hc)] at h1
    simpa using h1
  have hsi : SolvesOnAverage (L.coeff k) L.core fun x => (φ x).im := fun ζ hζ => by
    have h1 := congrArg Complex.imCLM (hs ζ hζ)
    rw [← ContinuousLinearMap.integral_comp_comm _ (hζ.integrable (L.coeff_boundedBy k) hc)] at h1
    simpa using h1
  have hsm := fun ε (hε : 0 < ε) => eventually_small h0 hε
  have hproj : ∀ (l : ℕ) (m : Direction) (r : ℝ), L.core < r →
      ∫ n : Direction, φ (r • (n : Space3)) * (legendre l (inner ℝ (n : Space3) (m : Space3)) : ℝ)
        ∂solidAngle = 0 := by
    intro l m
    have hne : ∀ r, L.core < r → L.radial l k r ≠ 0 ∨ L.radialSlope l k r ≠ 0 := fun r hr => by
      obtain ⟨b, hb, hbr⟩ := exists_between hr
      exact (L.tailWave l k hb).ne r hbr.le
    obtain ⟨C₁, h1⟩ := projection_eq hcr (fun ε hε => by
      filter_upwards [hsm ε hε, self_mem_nhdsWithin] with r hr hcr n
      exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _)
        (L.core_nonneg.trans_lt hcr).le).trans_lt (hr n)) hsr l m hne
    obtain ⟨C₂, h2⟩ := projection_eq hci (fun ε hε => by
      filter_upwards [hsm ε hε, self_mem_nhdsWithin] with r hr hcr n
      exact (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _)
        (L.core_nonneg.trans_lt hcr).le).trans_lt (hr n)) hsi l m hne
    obtain ⟨Z, hZ⟩ : ∃ Z : ℂ, Z = C₁ + C₂ * Complex.I := ⟨_, rfl⟩
    have hcP : Continuous fun n : Direction => (legendre l (inner ℝ (n : Space3) (m : Space3))) :=
      (continuous_legendre l).comp (continuous_inner_direction _)
    have key : ∀ r, L.core < r → (r : ℂ) * ∫ n : Direction, φ (r • (n : Space3)) *
        (legendre l (inner ℝ (n : Space3) (m : Space3)) : ℝ) ∂solidAngle = Z * L.radial l k r := by
      intro r hr
      have hi : Integrable (fun n : Direction => φ (r • (n : Space3)) *
          (legendre l (inner ℝ (n : Space3) (m : Space3)) : ℝ)) solidAngle :=
        integrable_direction ((continuous_shell hc hr).mul (Complex.continuous_ofReal.comp hcP))
      have e1 := h1 r hr
      have e2 := h2 r hr
      rw [projection] at e1 e2
      have r1 := ContinuousLinearMap.integral_comp_comm Complex.reCLM hi
      have r2 := ContinuousLinearMap.integral_comp_comm Complex.imCLM hi
      simp only [Complex.reCLM_apply, Complex.imCLM_apply, Complex.re_mul_ofReal,
        Complex.im_mul_ofReal] at r1 r2
      rw [r1] at e1
      rw [r2] at e2
      rw [hZ]
      apply Complex.ext
      · simpa using e1
      · simpa using e2
    -- far away
    have hcg : Continuous g := hf.continuous (Eventually.frequently (by
      filter_upwards [eventually_gt_atTop L.core] with r hr
      exact continuous_const.mul (continuous_shell hc hr)))
    obtain ⟨M, hM⟩ := (isCompact_range hcg).isBounded.exists_norm_le
    have hlim := tendsto_integral_filter_of_norm_le_const (μ := solidAngle) (l := atTop)
      (F := fun (r : ℝ) (n : Direction) => r * Complex.exp (-(Complex.I * (k * r : ℝ))) *
        φ (r • (n : Space3)) * (legendre l (inner ℝ (n : Space3) (m : Space3)) : ℝ))
      (f := fun n => g n * (legendre l (inner ℝ (n : Space3) (m : Space3)) : ℝ))
      (by
        filter_upwards [eventually_gt_atTop L.core] with r hr
        exact ((continuous_const.mul (continuous_shell hc hr)).mul
          (Complex.continuous_ofReal.comp hcP)).aestronglyMeasurable)
      ⟨M + 1, by
        filter_upwards [Metric.tendstoUniformly_iff.1 hf 1 one_pos] with r hr
        refine ae_of_all _ fun n => ?_
        rw [norm_mul]
        have b1 : ‖((legendre l (inner ℝ (n : Space3) (m : Space3)) : ℝ) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real]
          exact abs_legendre_le_one l (abs_inner_directions_le n m)
        have b2 := hr n
        rw [dist_eq_norm] at b2
        have b3 := hM _ ⟨n, rfl⟩
        have b4 := norm_sub_norm_le (r * Complex.exp (-(Complex.I * (k * r : ℝ))) *
          φ (r • (n : Space3))) (g n)
        rw [norm_sub_rev] at b4
        refine (mul_le_of_le_one_right (norm_nonneg _) b1).trans ?_
        linarith⟩
      (ae_of_all _ fun n => (hf.tendsto_at n).mul_const _)
    have hout : Tendsto (fun r : ℝ => Z * L.radial l k r * Complex.exp (-(Complex.I * (k * r : ℝ))))
        atTop (𝓝 (∫ n, g n * (legendre l (inner ℝ (n : Space3) (m : Space3)) : ℝ) ∂solidAngle)) := by
      refine hlim.congr' ?_
      filter_upwards [eventually_gt_atTop L.core] with r hr
      rw [← key r hr, ← integral_const_mul, ← integral_mul_const]
      exact integral_congr_ae (ae_of_all _ fun n => by ring)
    have hZ0 := eq_zero_of_outgoing hk (tendsto_radial_sub hR hD hk l)
      (tendsto_factors hR hD hk l).2.2 hout
    intro r hr
    have h3 := key r hr
    rw [hZ0, zero_mul] at h3
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (L.core_nonneg.trans_lt hr).ne'
    exact (mul_eq_zero.1 h3).resolve_left hr0
  have h1 := eq_zero_of_integral_legendre (continuous_shell hc hx) fun l m => hproj l m _ hx
  have hx0 : ‖x‖ ≠ 0 := (L.core_nonneg.trans_lt hx).ne'
  have h2 := congrFun h1 ⟨‖x‖⁻¹ • x, by simp [norm_smul, hx0]⟩
  simpa [smul_smul, hx0] using h2

/-- **There is at most one scattering wave**: two of them agree beyond the core, and so do their
amplitudes. -/
theorem IsScatteringWave.unique {e : Space3} {ψ₁ ψ₂ : Space3 → ℂ} {f₁ f₂ : Direction → ℂ}
    (h₁ : L.IsScatteringWave k e ψ₁ f₁) (h₂ : L.IsScatteringWave k e ψ₂ f₂) :
    (∀ x, L.core < ‖x‖ → ψ₁ x = ψ₂ x) ∧ f₁ = f₂ := by
  have h3 : ∀ x, L.core < ‖x‖ → ψ₁ x = ψ₂ x := fun x hx => by
    refine sub_eq_zero.1 (eq_zero_of_only_outgoing (φ := fun x => ψ₁ x - ψ₂ x)
      (g := fun n => f₁ n - f₂ n) hR hD hk (h₁.continuousOn.sub h₂.continuousOn) ?_ ?_ ?_ hx)
    · have h4 := h₁.core.add h₂.core
      rw [add_zero] at h4
      refine squeeze_zero (fun x => by positivity) (fun x => ?_) h4
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
    · intro ζ hζ
      simp only [smul_sub]
      rw [integral_sub (hζ.integrable (L.coeff_boundedBy k) h₁.continuousOn)
        (hζ.integrable (L.coeff_boundedBy k) h₂.continuousOn), h₁.equation ζ hζ, h₂.equation ζ hζ,
        sub_zero]
    · refine cast (congrArg (fun F => TendstoUniformly F _ _) (funext fun r => funext fun n => ?_))
        (h₁.far.sub h₂.far)
      simp only [Pi.sub_apply]
      ring
  refine ⟨h3, funext fun n => ?_⟩
  refine tendsto_nhds_unique (h₁.far.tendsto_at n) ((h₂.far.tendsto_at n).congr' ?_)
  filter_upwards [eventually_gt_atTop L.core] with r hr
  rw [h3]
  rw [norm_smul, norm_direction, Real.norm_of_nonneg (L.core_nonneg.trans_lt hr).le, mul_one]
  exact hr

end Zero

end LongTail

end PhyslibColdAtoms.Scattering
