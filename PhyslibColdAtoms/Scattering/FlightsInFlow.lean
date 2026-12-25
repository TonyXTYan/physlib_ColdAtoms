/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.MeanFlight
import PhyslibColdAtoms.Scattering.NearCore
import PhyslibColdAtoms.Scattering.NoBoundState
import PhyslibColdAtoms.Scattering.OnlyFlight

/-!
# The solutions known point by point are part of the flow

## Overview

`IsFlight` describes a solution that is continuous beyond the core and vanishes there point by point. `MeanFlight` has
exactly one solution in the mean square for every start. This file shows that every solution of the first kind is one
of the second kind. Its mean over a stretch of time solves the equation with a source, and so does the inverse of the
energy, applied to that source. The partial waves of the difference solve `u'' = W u` with `W > 0` and vanish at the
core, so they are zero.

## Key results

* `LongTail.eq_zero_of_smallNearCore` : only zero solves the lifted equation without a source.
* `LongTail.IsFlight.isMeanFlight` : **every solution known point by point is one in the mean square**.
* `LongTail.IsFlight.ae_eq_meanFlight` : it is where the flow takes its start.
* `LongTail.isMeanFlight_flight` : **the colliding packets are part of the flow**, for every square-integrable
  amplitude, Gaussians among them.

## Hypotheses

The potential is bounded beyond the core. For the colliding packets, `|U| ≤ D/r⁶` from some distance on.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter Laplacian InnerProductSpace
open scoped Topology ContDiff ComplexConjugate ENNReal

namespace LongTail

variable {L : LongTail} {c : ℝ}

/-- The test function `τ(r)/r P_l` about the axis `m`. -/
noncomputable def probe {τ : ℝ → ℝ} (hτ : IsTest L.core τ) (l : ℕ) (m : Direction) : testFunctions L.core :=
  realTest (hτ.inSpace L.core_nonneg l m)

/-- A wave function, zero in the core. -/
noncomputable def filled (D : Waves L.core) : Space3 → ℂ := {x : Space3 | L.core < ‖x‖}.indicator D

lemma measurable_filled (D : Waves L.core) : Measurable (filled D) :=
  (Lp.stronglyMeasurable D).measurable.indicator (measurableSet_beyond L.core)

lemma memLp_filled (D : Waves L.core) : MemLp (filled D) 2 volume :=
  (memLp_indicator_iff_restrict (measurableSet_beyond L.core).nullMeasurableSet).2 (Lp.memLp D)

lemma integral_filled (D : Waves L.core) {ζ : Space3 → ℝ} : ∫ x, ζ x • D x ∂(beyondCore L.core) = ∫ x, ζ x • filled D x := by
  rw [← integral_indicator (measurableSet_beyond L.core)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ {x : Space3 | L.core < ‖x‖}
  · simp only [filled, indicator_of_mem hx]
  · simp only [filled, indicator_of_notMem hx, smul_zero]

lemma integrable_smul_filled (D : Waves L.core) {ζ : Space3 → ℝ} (hζ : MemLp ζ 2 volume) : Integrable fun x => ζ x • filled D x := by
  have h1 := (hζ.ofReal (K := ℂ)).integrable_mul (memLp_filled D)
  refine h1.congr (ae_of_all _ fun x => ?_)
  simp only [Pi.mul_apply, Complex.real_smul]; rfl

/-- An average over a shape is an average of the partial wave. -/
lemma inner_shape (D : Waves L.core) {τ : ℝ → ℝ} (hτ : IsTest L.core τ) (l : ℕ) (m : Direction) :
    ⟪L.energyOn.ι (probe hτ l m), D⟫_ℂ = ∫ r, τ r • partOf l m (filled D) r := by
  have hζ := hτ.inSpace L.core_nonneg l m
  rw [probe, inner_realTest, integral_filled]
  exact integral_shape L.core_nonneg l m (fun r hr => image_eq_zero_of_notMem_tsupport fun h => absurd (hτ.beyond h) (not_lt.2 hr))
    (integrable_smul_filled D (hζ.smooth.continuous.memLp_of_hasCompactSupport hζ.compact))

lemma memLp_partOf (D : Waves L.core) (l : ℕ) (m : Direction) : MemLp (partOf l m (filled D)) 2 (volume.restrict (Ioi 0)) := by
  refine memLp_two_of_lintegral (measurable_partOf (measurable_filled D) l m).aestronglyMeasurable
    ((lintegral_sq_partOf_le (measurable_filled D) l m).trans_lt ?_)
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  have h1 := memLp_filled D
  rw [lintegral_sq_eq ((memLp_two_iff_integrable_sq_norm h1.aestronglyMeasurable).1 h1)]
  exact ENNReal.ofReal_lt_top

/-- The equation without a source, for one partial wave. -/
lemma partOf_equation {D : Waves L.core} (h0 : ∀ z, ⟪L.energyOn.T z, D⟫_ℂ = 0) {τ : ℝ → ℝ} (hτ : IsTest L.core τ) (l : ℕ) (m : Direction) :
    ∫ r, ((l * (l + 1) / r ^ 2 + L.lifted r) * τ r - deriv (deriv τ) r) • partOf l m (filled D) r = 0 := by
  have hc0 := L.core_nonneg
  have hζ := hτ.inSpace hc0 l m
  have h1 := h0 (probe hτ l m)
  have hz : ∀ r, r ≤ L.core → τ r = 0 := fun r hr =>
    image_eq_zero_of_notMem_tsupport fun h => absurd (hτ.beyond h) (not_lt.2 hr)
  have hz2 : ∀ r, r ≤ L.core → deriv (deriv τ) r = 0 := fun r hr =>
    image_eq_zero_of_notMem_tsupport fun h => absurd (hτ.derivative.derivative.beyond h) (not_lt.2 hr)
  obtain ⟨ζ, hζe⟩ : ∃ ζ : Space3 → ℝ, ζ = fun x => τ ‖x‖ * ‖x‖⁻¹ * legendre l (cosAngle (m : Space3) x) := ⟨_, rfl⟩
  rw [← hζe] at hζ
  obtain ⟨A, hA⟩ : ∃ A : Space3 → ℝ, A = fun x => L.lifted ‖x‖ * ζ x - (Δ ζ) x := ⟨_, rfl⟩
  have hAm : MemLp A 2 volume := by
    rw [hA]
    have m1 : MemLp ζ 2 (volume : Measure Space3) := hζ.smooth.continuous.memLp_of_hasCompactSupport hζ.compact
    have m2 : MemLp (Δ ζ) 2 (volume : Measure Space3) := hζ.continuous_laplacian.memLp_of_hasCompactSupport
      (HasCompactSupport.intro hζ.compact fun x hx => laplacian_eq_zero_of_notMem hx)
    refine MemLp.sub (m1.of_le_mul (c := 2 * L.bound + 1) ?_ (ae_of_all _ fun x => ?_)) m2
    · exact (L.lifted_boundedBy.meas.comp measurable_norm).aestronglyMeasurable.mul m1.aestronglyMeasurable
    · exact (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_right (L.lifted_boundedBy.abs_le _) (norm_nonneg _))
  have e0 : ∫ x, A x • filled D x = 0 := by
    rw [← integral_filled, ← h1, inner_energy]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have h2 : (Δ (probe hτ l m : Space3 → ℂ)) x = ((Δ ζ) x : ℂ) := by
      rw [hζe]; exact ContDiffAt.laplacian_CLM_comp_left (l := Complex.ofRealCLM) ((hτ.inSpace hc0 l m).smooth.contDiffAt.of_le (by simp))
    have h3 : (probe hτ l m : Space3 → ℂ) x = (ζ x : ℂ) := by rw [hζe]; rfl
    simp only [energyOf, h2, h3, hA, map_add, map_neg, map_mul, Complex.conj_ofReal, Complex.real_smul]
    push_cast; ring
  have hx0 : ∀ᵐ x : Space3, x ≠ 0 := by rw [ae_iff]; simp
  have e2 : (fun x : Space3 => A x • filled D x) =ᵐ[volume]
      fun x => (((l * (l + 1) / ‖x‖ ^ 2 + L.lifted ‖x‖) * τ ‖x‖ - deriv (deriv τ) ‖x‖) * ‖x‖⁻¹ *
        legendre l (cosAngle (m : Space3) x)) • filled D x := by
    filter_upwards [hx0] with x hx
    rw [hA, hζe]
    simp only
    rw [hτ.laplacian_inSpace l m hx]
    congr 1; ring
  have i2 := (integrable_smul_filled D hAm).congr e2
  have e3 := integral_shape hc0 l m (κ := fun r => (l * (l + 1) / r ^ 2 + L.lifted r) * τ r - deriv (deriv τ) r)
    (fun r hr => by simp only [hz r hr, hz2 r hr, mul_zero, sub_zero]) i2
  rw [← e3, ← integral_congr_ae e2, e0]

/-- A wave function whose partial waves are small near the core, on average. -/
def SmallNearCore (D : Waves L.core) : Prop := ∀ (l : ℕ) (m : Direction) (ε : ℝ), 0 < ε → ∃ δ, 0 < δ ∧
  ∀ (τ : ℝ → ℝ) (hτ : IsTest L.core τ), tsupport τ ⊆ Ioo L.core (L.core + δ) →
    ‖⟪L.energyOn.ι (probe hτ l m), D⟫_ℂ‖ ≤ ε * ∫ r, |τ r|

lemma SmallNearCore.sub {D D' : Waves L.core} (h : SmallNearCore D) (h' : SmallNearCore D') : SmallNearCore (D - D') := fun l m ε hε => by
  obtain ⟨δ, hδ, h1⟩ := h l m (ε / 2) (by positivity)
  obtain ⟨δ', hδ', h2⟩ := h' l m (ε / 2) (by positivity)
  refine ⟨min δ δ', lt_min hδ hδ', fun τ hτ hs => ?_⟩
  have h3 := h1 τ hτ (hs.trans (Ioo_subset_Ioo_right (by gcongr; exact min_le_left _ _)))
  have h4 := h2 τ hτ (hs.trans (Ioo_subset_Ioo_right (by gcongr; exact min_le_right _ _)))
  rw [inner_sub_right]
  refine (norm_sub_le _ _).trans ((add_le_add h3 h4).trans (le_of_eq (by ring)))

/-- An average of something small is small. -/
lemma norm_integral_test_le {τ : ℝ → ℝ} (hτ : IsTest L.core τ) {δ ε : ℝ} (hs : tsupport τ ⊆ Ioo L.core (L.core + δ)) {v : ℝ → ℂ}
    (hv : ∀ r ∈ Ioo L.core (L.core + δ), ‖v r‖ ≤ ε) : ‖∫ r, τ r • v r‖ ≤ ε * ∫ r, |τ r| := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hτ.integrable.abs.const_mul ε) (ae_of_all _ fun r => ?_)
  by_cases hr : r ∈ tsupport τ
  · rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hv r (hs hr)) (abs_nonneg _)
  · rw [image_eq_zero_of_notMem_tsupport hr]; simp

/-- A wave function that vanishes at the core in the mean is small near it. -/
lemma smallNearCore_of_vanishes {D : Waves L.core} (h : VanishesAtCore D) : SmallNearCore D := by
  obtain ⟨ζ, h1, h2⟩ := h
  intro l m ε hε
  obtain ⟨N, hN⟩ := h2 1 one_pos
  -- the slopes stay bounded
  obtain ⟨S, hS0, hS⟩ : ∃ S, 0 < S ∧ ∀ n, N ≤ n → slopeSq (ζ n) ≤ S := by
    refine ⟨2 * slopeSq (ζ N) + 2 + 1, ?_, fun n hn => ?_⟩
    · have : 0 ≤ slopeSq (ζ N) := Finset.sum_nonneg fun i _ => integral_nonneg fun x => sq_nonneg _
      linarith
    · have h3 := hN n hn N le_rfl
      have hi : ∀ (ξ : testFunctions L.core) i, Integrable fun x => ‖fderiv ℝ (ξ : Space3 → ℂ) x (axis i)‖ ^ 2 := fun ξ i => by
        have h1 : Continuous fun x => ‖fderiv ℝ (ξ : Space3 → ℂ) x (axis i)‖ ^ 2 := (contDiff_along ξ.2.1 _).continuous.norm.pow 2
        exact h1.integrable_of_hasCompactSupport (HasCompactSupport.intro (compact_along ξ.2.2.1 (axis i)) fun x hx => by
          rw [image_eq_zero_of_notMem_tsupport hx]; simp)
      have h4 : slopeSq (ζ n) ≤ 2 * slopeSq (ζ N) + 2 * slopeSq (ζ n - ζ N : testFunctions L.core) := by
        rw [slopeSq, slopeSq, slopeSq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((hi _ i).const_mul 2) ((hi _ i).const_mul 2)]
        refine integral_mono (hi _ i) (((hi _ i).const_mul 2).add ((hi _ i).const_mul 2)) fun x => ?_
        have h5 : fderiv ℝ ((ζ n - ζ N : testFunctions L.core) : Space3 → ℂ) x (axis i) =
            fderiv ℝ (ζ n : Space3 → ℂ) x (axis i) - fderiv ℝ (ζ N : Space3 → ℂ) x (axis i) := by
          rw [Submodule.coe_sub, fderiv_sub ((ζ n).2.1.differentiable (by simp) x) ((ζ N).2.1.differentiable (by simp) x)]; rfl
        simp only [h5]
        generalize fderiv ℝ (ζ n : Space3 → ℂ) x (axis i) = a
        generalize fderiv ℝ (ζ N : Space3 → ℂ) x (axis i) = b
        have h6 : ‖a‖ ≤ ‖b‖ + ‖a - b‖ := by simpa using norm_add_le b (a - b)
        have h7 := pow_le_pow_left₀ (norm_nonneg _) h6 2
        nlinarith [sq_nonneg (‖b‖ - ‖a - b‖)]
      linarith
  have hpi := Real.pi_pos
  refine ⟨ε ^ 2 / (4 * Real.pi * S), by positivity, fun τ hτ hs => ?_⟩
  have h3 : Tendsto (fun n => ‖⟪L.energyOn.ι (probe hτ l m), ((memLp_test (ζ n)).toLp _ : Waves L.core)⟫_ℂ‖) atTop
      (𝓝 ‖⟪L.energyOn.ι (probe hτ l m), D⟫_ℂ‖) := (tendsto_const_nhds.inner h1).norm
  refine le_of_tendsto h3 (eventually_atTop.2 ⟨N, fun n hn => ?_⟩)
  have hζ := hτ.inSpace L.core_nonneg l m
  have h4 : ⟪L.energyOn.ι (probe hτ l m), ((memLp_test (ζ n)).toLp _ : Waves L.core)⟫_ℂ = ∫ r, τ r • partOf l m (ζ n) r := by
    rw [probe, inner_realTest, ← integral_shape L.core_nonneg l m
      (fun r hr => image_eq_zero_of_notMem_tsupport fun h => absurd (hτ.beyond h) (not_lt.2 hr))
      ((hζ.smooth.continuous.smul (ζ n).2.1.continuous).integrable_of_hasCompactSupport (hζ.compact.smul_right)),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := {x : Space3 | L.core < ‖x‖})
        (f := fun x => (τ ‖x‖ * ‖x‖⁻¹ * legendre l (cosAngle (m : Space3) x)) • (ζ n : Space3 → ℂ) x) fun x hx => by
        rw [testFunctions_zero (ζ n) hx, smul_zero]]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_test (ζ n)).coeFn_toLp] with x hx
    rw [hx]
  rw [h4]
  refine norm_integral_test_le hτ hs fun r hr => ?_
  refine le_of_sq_le_sq ((sq_partOf_test_le L.core_nonneg (ζ n) l m hr.1).trans ?_) hε.le
  have h5 : r - L.core ≤ ε ^ 2 / (4 * Real.pi * S) := by linarith [hr.2]
  calc 4 * Real.pi * ((r - L.core) * slopeSq (ζ n)) ≤ 4 * Real.pi * (ε ^ 2 / (4 * Real.pi * S) * S) := by
        gcongr
        · exact Finset.sum_nonneg fun i _ => integral_nonneg fun x => sq_nonneg _
        · exact hS n hn
    _ = ε ^ 2 := by field_simp

/-- A continuous function whose averages are small is small. -/
lemma abs_le_of_averages {κ δ ε : ℝ} {b : ℝ → ℝ} (hb : ContinuousOn b (Ioi κ))
    (h : ∀ τ, IsTest κ τ → tsupport τ ⊆ Ioo κ (κ + δ) → |∫ r, τ r * b r| ≤ ε * ∫ r, |τ r|) {r : ℝ} (hr : r ∈ Ioo κ (κ + δ)) :
    |b r| ≤ ε := by
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨s, hs, hsb⟩ : ∃ s : ℝ, |s| = 1 ∧ ε < s * b r := by
    rcases abs_cases (b r) with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact ⟨1, by simp, by linarith⟩
    · exact ⟨-1, by simp, by linarith⟩
  have hbc : ContinuousAt b r := hb.continuousAt (Ioi_mem_nhds hr.1)
  have hev : ∀ᶠ x in 𝓝 r, ε < s * b x ∧ x ∈ Ioo κ (κ + δ) :=
    ((hbc.const_mul s).eventually_const_lt hsb).and (Ioo_mem_nhds hr.1 hr.2)
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  let φ : ContDiffBump r := ⟨η / 4, η / 2, by positivity, by linarith⟩
  have hsupp : tsupport φ ⊆ Metric.ball r η := by
    rw [φ.tsupport_eq]; exact Metric.closedBall_subset_ball (by show η / 2 < η; linarith)
  have hτ : IsTest κ φ := ⟨φ.contDiff, φ.hasCompactSupport, fun x hx => (hball x (hsupp hx)).2.1⟩
  have h1 := h φ hτ fun x hx => (hball x (hsupp hx)).2
  have hint : 0 < ∫ x, φ x := φ.integral_pos
  have habs : ∫ x, |φ x| = ∫ x, φ x := integral_congr_ae (ae_of_all _ fun x => abs_of_nonneg φ.nonneg)
  rw [habs] at h1
  have hli := hb.locallyIntegrableOn (μ := volume) measurableSet_Ioi
  have i1 : Integrable fun x => φ x * b x := by simpa only [mul_comm] using hτ.integrable_mul hli
  have h2 : 0 < ∫ x, φ x * (s * b x - ε) := by
    have hle : ∀ x, 0 ≤ φ x * (s * b x - ε) := fun x => by
      by_cases hx : x ∈ tsupport φ
      · exact mul_nonneg φ.nonneg (sub_nonneg.2 (hball x (hsupp hx)).1.le)
      · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
    have hi : Integrable fun x => φ x * (s * b x - ε) := by
      refine ((i1.const_mul s).sub (hτ.integrable.const_mul ε)).congr (ae_of_all _ fun x => ?_)
      simp only [Pi.sub_apply]; ring
    rw [integral_pos_iff_support_of_nonneg hle hi]
    have hsub : Metric.ball r (η / 4) ⊆ Function.support fun x => φ x * (s * b x - ε) := fun x hx => by
      have h3 : φ x = 1 := φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
      have h4 := (hball x (Metric.ball_subset_ball (by linarith) hx)).1
      rw [Function.mem_support, h3, one_mul]; exact (sub_pos.2 h4).ne'
    exact (Metric.measure_ball_pos volume r (by positivity)).trans_le (measure_mono hsub)
  have h5 : ∫ x, φ x * (s * b x - ε) = s * (∫ x, φ x * b x) - ε * ∫ x, φ x := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (i1.const_mul s) (hτ.integrable.const_mul ε)]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  have h6 : s * (∫ x, φ x * b x) ≤ |∫ x, φ x * b x| := by
    refine (le_abs_self _).trans (le_of_eq ?_); rw [abs_mul, hs, one_mul]
  linarith

/-- **Only zero solves the equation without a source**, among the wave functions that are small near the core. -/
theorem eq_zero_of_smallNearCore {D : Waves L.core} (h0 : ∀ z, ⟪L.energyOn.T z, D⟫_ℂ = 0) (hs : SmallNearCore D) : D = 0 := by
  have hc0 := L.core_nonneg
  have key : ∀ l m (P : ℂ →L[ℝ] ℝ), (∀ z, |P z| ≤ ‖z‖) → ∀ᵐ r, L.core < r → P (partOf l m (filled D) r) = 0 := fun l m P hP => by
    obtain ⟨v, hv⟩ : ∃ v, v = partOf l m (filled D) := ⟨_, rfl⟩
    have hv2 : MemLp v 2 (volume.restrict (Ioi L.core)) := by
      rw [hv]; exact (memLp_partOf D l m).mono_measure (Measure.restrict_mono (Ioi_subset_Ioi hc0) le_rfl)
    have hloc : ∀ {w : ℝ → ℂ}, MemLp w 2 (volume.restrict (Ioi L.core)) → LocallyIntegrableOn w (Ioi L.core) := fun hw =>
      locallyIntegrableOn_of_locallyIntegrable_restrict (hw.locallyIntegrable (by norm_num))
    obtain ⟨W, hW⟩ : ∃ W : ℝ → ℝ, W = fun r => l * (l + 1) / r ^ 2 + L.lifted r := ⟨_, rfl⟩
    have hv3 : LocallyIntegrableOn (fun r => W r • v r) (Ioi L.core) := by
      have h1 : LocallyIntegrableOn (fun r => (l * (l + 1) / r ^ 2 : ℝ) • v r) (Ioi L.core) := by
        refine LocallyIntegrableOn.continuousOn_smul isOpen_Ioi.isLocallyClosed (hloc hv2) ?_
        exact ContinuousOn.div continuousOn_const (continuous_pow 2).continuousOn fun r hr => pow_ne_zero 2 (hc0.trans_lt hr).ne'
      have h2 : LocallyIntegrableOn (fun r => L.lifted r • v r) (Ioi L.core) := by
        refine hloc (hv2.of_le_mul (c := 2 * L.bound + 1) (L.lifted_boundedBy.meas.aestronglyMeasurable.smul hv2.aestronglyMeasurable)
          (ae_of_all _ fun r => ?_))
        rw [norm_smul]; exact mul_le_mul_of_nonneg_right (L.lifted_boundedBy.abs_le _) (norm_nonneg _)
      refine (h1.add h2).congr (ae_of_all _ fun r => ?_)
      rw [hW]; simp only [Pi.add_apply, add_smul]
    have hP' : ∀ {w : ℝ → ℂ}, LocallyIntegrableOn w (Ioi L.core) → LocallyIntegrableOn (fun r => P (w r)) (Ioi L.core) := fun hw x hx => by
      obtain ⟨s, hs1, hs2⟩ := hw x hx
      exact ⟨s, hs1, P.integrable_comp hs2⟩
    obtain ⟨b, b', hb1, hb2⟩ := exists_radialSolution_ae (W := W) (a := fun r => P (v r)) (hP' (hloc hv2)) (by
        refine (hP' hv3).congr (ae_of_all _ fun r => ?_)
        simp only [map_smul, smul_eq_mul]) fun τ hτ => by
      have h1 := partOf_equation h0 hτ l m
      rw [← hv] at h1
      have i1 := hτ.integrable_smul hv3
      have i2 := hτ.derivative.derivative.integrable_smul (hloc hv2)
      have h2 := P.integral_comp_comm (i2.sub i1)
      have e1 : ∫ r, (deriv (deriv τ) r • v r - τ r • W r • v r) = 0 := by
        rw [← neg_eq_zero, ← integral_neg, ← h1]
        exact integral_congr_ae (ae_of_all _ fun r => by rw [hW]; simp only [smul_smul, sub_smul, mul_comm (τ r)]; ring)
      have e2 : ∫ r, P (v r) * (deriv (deriv τ) r - W r * τ r) = ∫ r, P (deriv (deriv τ) r • v r - τ r • W r • v r) :=
        integral_congr_ae (ae_of_all _ fun r => by simp only [map_sub, map_smul, smul_eq_mul]; ring)
      rw [e2]
      refine h2.trans ?_
      rw [show (∫ r, ((fun r => deriv (deriv τ) r • v r) - fun r => τ r • W r • v r) r) = 0 from e1, map_zero]
    have hbc : ContinuousOn b (Ioi L.core) := fun r hr => (hb2.hasDerivAt r hr).continuousAt.continuousWithinAt
    have hb0 : Tendsto b (𝓝[>] L.core) (𝓝 0) := by
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      obtain ⟨δ, hδ, h1⟩ := hs l m (ε / 2) (by positivity)
      filter_upwards [Ioo_mem_nhdsGT (show L.core < L.core + δ by linarith)] with r hr
      rw [Real.dist_eq, sub_zero]
      refine (abs_le_of_averages (ε := ε / 2) hbc (fun τ hτ hsup => ?_) hr).trans_lt (by linarith)
      refine le_trans ?_ (h1 τ hτ hsup)
      rw [inner_shape, ← hv]
      have h2 := P.integral_comp_comm (hτ.integrable_smul (hloc hv2))
      have h3 : ∫ r, τ r * b r = P (∫ r, τ r • v r) := by
        rw [← h2]
        refine integral_congr_ae ?_
        filter_upwards [hb1] with x hx
        by_cases hxc : L.core < x
        · rw [map_smul, smul_eq_mul, hx hxc]
        · rw [image_eq_zero_of_notMem_tsupport fun h => hxc (hτ.beyond h)]; simp
      rw [h3]; exact hP _
    have hb3 : IntegrableOn (fun r => b r ^ 2) (Ioi L.core) := by
      have h1 := (memLp_two_iff_integrable_sq_norm hv2.aestronglyMeasurable).1 hv2
      refine Integrable.mono' h1 ((hbc.pow 2).aestronglyMeasurable measurableSet_Ioi) ((ae_restrict_iff' measurableSet_Ioi).2 ?_)
      filter_upwards [hb1] with r hr hrc
      rw [Real.norm_of_nonneg (sq_nonneg _), ← hr hrc, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hP _) 2
    filter_upwards [hb1] with r hr hrc
    rw [← hv, hr hrc]
    refine hb2.eq_zero_of_nonneg (fun x hx => ?_) hb0 hb3 hrc
    rw [hW]
    have := zero_le_one.trans (L.one_le_lifted x)
    positivity
  have h1 : filled D =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_partOf (measurable_filled D) ?_ fun l m => (ae_restrict_iff' measurableSet_Ioi).2 ?_
    · rw [lintegral_sq_eq ((memLp_two_iff_integrable_sq_norm (memLp_filled D).aestronglyMeasurable).1 (memLp_filled D))]
      exact ENNReal.ofReal_lt_top
    · filter_upwards [key l m Complex.reCLM Complex.abs_re_le_norm, key l m Complex.imCLM Complex.abs_im_le_norm] with r h1 h2 hr
      by_cases hrc : L.core < r
      · exact Complex.ext (h1 hrc) (h2 hrc)
      · rw [partOf]
        have h3 : ∀ n : Direction, filled D (r • (n : Space3)) = 0 := fun n => indicator_of_notMem (by
          rw [mem_ofPred_eq, norm_smul, norm_direction, mul_one, Real.norm_of_nonneg (le_of_lt hr)]; exact hrc) _
        simp [h3]
  refine Lp.ext ?_
  filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem (measurableSet_beyond L.core), Lp.coeFn_zero ℂ 2 (beyondCore L.core)] with x h2 h3 h4
  rw [filled, indicator_of_mem h3] at h2
  rw [h2, h4]

/-! ## The solutions known so far -/

lemma IsFlight.memLp {Ψ : ℝ → Space3 → ℂ} (h : L.IsFlight c Ψ) (t : ℝ) : MemLp (Ψ t) 2 (beyondCore L.core) := by
  obtain ⟨M, hM⟩ := h.atoms t t
  exact (memLp_two_iff_integrable_sq_norm ((h.continuousOn_place t).aestronglyMeasurable (measurableSet_beyond _))).2
    (hM t ⟨le_rfl, le_rfl⟩).1

/-- **Every solution known point by point is one in the mean square.** -/
theorem IsFlight.isMeanFlight {Ψ : ℝ → Space3 → ℂ} (h : L.IsFlight c Ψ) (hc : c ≠ 0) :
    L.IsMeanFlight c fun t => (h.memLp t).toLp (Ψ t) := by
  obtain ⟨W, hW⟩ : ∃ W : ℝ → Waves L.core, W = fun t => (h.memLp t).toLp (Ψ t) := ⟨_, rfl⟩
  rw [← hW]
  have hWe : ∀ t, W t =ᵐ[beyondCore L.core] Ψ t := fun t => by rw [hW]; exact (h.memLp t).coeFn_toLp
  -- averages over space
  have hav : ∀ {ζ : Space3 → ℝ} t, (∀ x, x ∉ {x : Space3 | L.core < ‖x‖} → ζ x = 0) → ∫ x, ζ x • W t x ∂(beyondCore L.core) = ∫ x, ζ x • Ψ t x :=
    fun {ζ} t hz => by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := {x : Space3 | L.core < ‖x‖})
        (f := fun x => ζ x • Ψ t x) fun x hx => by rw [hz x hx, zero_smul]]
      refine integral_congr_ae ?_
      filter_upwards [hWe t] with x hx; rw [hx]
  have hbd : ∀ S T, ∃ M, 0 ≤ M ∧ ∀ t ∈ Icc S T, ‖W t‖ ≤ M := fun S T => by
    obtain ⟨M, hM⟩ := h.atoms S T
    refine ⟨√M, Real.sqrt_nonneg _, fun t ht => Real.le_sqrt_of_sq_le ?_⟩
    have h1 := inner_toLp (h.memLp t) (h.memLp t)
    rw [inner_self_eq_norm_sq_to_K] at h1
    have h2 : ∀ z : ℂ, conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [h2] at h1
    have h3 : ∫ x, ((‖Ψ t x‖ ^ 2 : ℝ) : ℂ) ∂(beyondCore L.core) = ((∫ x, ‖Ψ t x‖ ^ 2 ∂(beyondCore L.core) : ℝ) : ℂ) := integral_ofReal
    rw [h3] at h1
    have h4 : ‖W t‖ ^ 2 = ∫ x, ‖Ψ t x‖ ^ 2 ∂(beyondCore L.core) := by
      rw [hW]; exact Complex.ofReal_injective ((Complex.ofReal_pow _ _).trans h1)
    rw [h4]; exact (hM t ht).2
  have he : ∀ z t, HasDerivAt (fun t => ⟪L.energyOn.ι z, W t⟫_ℂ)
      (-(Complex.I * c) * ⟪L.energyOn.T z - ((L.bound + 1 : ℝ) : ℂ) • L.energyOn.ι z, W t⟫_ℂ) t := fun z t => by
    refine equation_of_real (fun ζ hζ => ?_) z
    have h1 : ∀ x, x ∉ {x : Space3 | L.core < ‖x‖} → ζ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hζ.beyond h)
    have h2 : ∀ x, x ∉ {x : Space3 | L.core < ‖x‖} → L.U ‖x‖ * ζ x - (Δ ζ) x = 0 := fun x hx => by
      rw [h1 x hx, laplacian_eq_zero_of_notMem fun h => hx (hζ.beyond h)]; ring
    simp only [hav _ h1, hav _ h2]
    exact h.equation ζ hζ t
  have hwc : ∀ g, Continuous fun t => ⟪g, W t⟫_ℂ := fun g => by
    refine continuous_iff_continuousAt.2 fun t => ?_
    obtain ⟨M, hM0, hM⟩ := hbd (t - 1) (t + 1)
    refine Metric.continuousAt_iff'.2 fun ε hε => ?_
    obtain ⟨z, hz⟩ := (Metric.denseRange_iff.1 L.energyOn.dense) g (ε / (3 * (M + 1))) (by positivity)
    have h1 := Metric.continuousAt_iff'.1 (he z t).continuousAt (ε / 3) (by positivity)
    filter_upwards [h1, Icc_mem_nhds (show t - 1 < t by linarith) (show t < t + 1 by linarith)] with s hs hsm
    rw [dist_eq_norm] at hz hs ⊢
    have h2 : ∀ s ∈ Icc (t - 1) (t + 1), ‖⟪g - L.energyOn.ι z, W s⟫_ℂ‖ ≤ ε / 3 := fun s hs => by
      refine (norm_inner_le_norm _ _).trans ?_
      calc ‖g - L.energyOn.ι z‖ * ‖W s‖ ≤ ε / (3 * (M + 1)) * (M + 1) := by
            refine mul_le_mul hz.le ((hM s hs).trans (by linarith)) (norm_nonneg _) (by positivity)
        _ = ε / 3 := by field_simp
    have h3 := h2 s hsm
    have h4 := h2 t ⟨by linarith, by linarith⟩
    have e : ⟪g, W s⟫_ℂ - ⟪g, W t⟫_ℂ = ⟪g - L.energyOn.ι z, W s⟫_ℂ + (⟪L.energyOn.ι z, W s⟫_ℂ - ⟪L.energyOn.ι z, W t⟫_ℂ) - ⟪g - L.energyOn.ι z, W t⟫_ℂ := by
      rw [inner_sub_left, inner_sub_left]; ring
    rw [e]
    calc _ ≤ ‖⟪g - L.energyOn.ι z, W s⟫_ℂ‖ + ‖⟪L.energyOn.ι z, W s⟫_ℂ - ⟪L.energyOn.ι z, W t⟫_ℂ‖ + ‖⟪g - L.energyOn.ι z, W t⟫_ℂ‖ :=
          (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ < ε := by linarith
  -- the means over stretches of time
  have hbu : ∀ a t, ∃ M, 0 ≤ M ∧ ∀ s ∈ uIcc a t, ‖W s‖ ≤ M := fun a t => hbd _ _
  choose X hX using fun t => (hbu 0 t).elim fun M hM => EnergyOn.exists_weak_integral hwc hM.2
  have hXd : ∀ g t, HasDerivAt (fun t => ⟪g, X t⟫_ℂ) ⟪g, W t⟫_ℂ t := fun g t => by
    simp only [hX]; exact ((hwc g).integral_hasStrictDerivAt 0 t).hasDerivAt
  have hX0 : X 0 = 0 := by
    refine ext_inner_left ℂ fun g => ?_
    rw [hX, intervalIntegral.integral_same, inner_zero_right]
  have hXs : ∀ t, SmallNearCore (X t) := fun t l m ε hε => by
    have h1 := (h.isRadialFlight l m).core (min 0 t) (max 0 t) (ε / (|t| + 1)) (by positivity)
    obtain ⟨u, hu, hu2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
    refine ⟨u - L.core, sub_pos.2 hu, fun τ hτ hs => ?_⟩
    have hζ := hτ.inSpace L.core_nonneg l m
    rw [hX]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (|t| + 1) * ∫ r, |τ r|) fun s hsm => ?_).trans ?_
    · have h2 : ⟪L.energyOn.ι (probe hτ l m), W s⟫_ℂ = ∫ r, τ r • partOf l m (Ψ s) r := by
        rw [probe, inner_realTest, hav s fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hζ.beyond h)]
        exact integral_shape L.core_nonneg l m
          (fun r hr => image_eq_zero_of_notMem_tsupport fun h => absurd (hτ.beyond h) (not_lt.2 hr)) (integrable_test hζ (h.continuousOn_place s))
      rw [h2]
      refine norm_integral_test_le hτ hs fun r hr => ?_
      rw [add_sub_cancel] at hr
      exact hu2 hr s (uIoc_subset_uIcc hsm)
    · have h3 : 0 ≤ ∫ r, |τ r| := integral_nonneg fun r => abs_nonneg _
      rw [sub_zero]
      calc ε / (|t| + 1) * (∫ r, |τ r|) * |t| ≤ ε / (|t| + 1) * (∫ r, |τ r|) * (|t| + 1) := by gcongr; linarith
        _ = ε * ∫ r, |τ r| := by field_simp
  have hXR : ∀ t, X t = L.energyOn.resolvent (((L.bound + 1 : ℝ) : ℂ) • X t + (Complex.I / c) • (W t - W 0)) := fun t => by
    refine sub_eq_zero.1 (eq_zero_of_smallNearCore (fun z => ?_)
      ((hXs t).sub (smallNearCore_of_vanishes ((isLimit_iff_vanishes _).1 (L.energyOn.isLimit_resolvent _)))))
    rw [inner_sub_right, EnergyOn.mean_equation hc hXd hX0 he t z, ← L.energyOn.resolvent_symm, L.energyOn.resolvent_T, sub_self]
  -- the solution in the mean square with the same start
  obtain ⟨Φ, ⟨hΦ, hΦ0⟩, -⟩ := L.existsUnique_meanFlight hc (W 0)
  obtain ⟨Y, hY0, hYd, hYR, hYL⟩ := (isMeanFlight_iff.1 hΦ).exists_mean hc
  have hD : ∀ t, X t - Y t = 0 := EnergyOn.mean_eq_zero (E := L.energyOn) (β := L.bound + 1) (W := fun t => W t - Φ t)
    (X := fun t => X t - Y t) (a := 0) hc (fun g t => by
      simp only [inner_sub_right]; exact (hXd g t).sub (hYd g t)) (by rw [hX0, hY0, sub_zero])
    (fun t => by
      obtain ⟨M, hM0, hM⟩ := hbd (t - 1) (t + 1)
      obtain ⟨K, hK⟩ := hYL t
      refine ⟨M + K, ?_⟩
      filter_upwards [hK, Icc_mem_nhds (show t - 1 < t by linarith) (show t < t + 1 by linarith)] with s hs hsm
      have h1 : ‖X s - X t‖ ≤ M * |s - t| := by
        refine EnergyOn.norm_le_of_inner (by positivity) fun g => ?_
        rw [inner_sub_right, hX, hX, intervalIntegral.integral_interval_sub_left ((hwc g).intervalIntegrable _ _) ((hwc g).intervalIntegrable _ _)]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖g‖ * M) fun x hx => ?_).trans (le_of_eq (by ring))
        refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hM x ?_) (norm_nonneg _))
        exact (uIcc_subset_Icc ⟨by linarith, by linarith⟩ hsm) (uIoc_subset_uIcc hx)
      rw [show X s - Y s - (X t - Y t) = (X s - X t) - (Y s - Y t) by abel, add_mul]
      exact (norm_sub_le _ _).trans (add_le_add h1 hs))
    (fun t => by
      have e1 := congrArg₂ (· - ·) (hXR t) (hYR t)
      simp only [← map_sub] at e1
      refine e1.trans (congrArg _ ?_)
      rw [hΦ0]
      module)
  have hfin : W = Φ := funext fun t => by
    refine sub_eq_zero.1 (ext_inner_left ℂ fun g => ?_)
    have h1 : HasDerivAt (fun _ : ℝ => (0 : ℂ)) (⟪g, W t⟫_ℂ - ⟪g, Φ t⟫_ℂ) t :=
      ((hXd g t).sub (hYd g t)).congr_of_eventuallyEq (Eventually.of_forall fun s => by
        rw [Pi.sub_apply, ← inner_sub_right, hD s, inner_zero_right])
    rw [inner_sub_right, inner_zero_right]
    exact h1.unique (hasDerivAt_const t 0)
  rw [hfin]; exact hΦ

/-- **A solution is where the flow takes its start.** -/
theorem IsFlight.ae_eq_meanFlight {Ψ : ℝ → Space3 → ℂ} (h : L.IsFlight c Ψ) (hc : c ≠ 0) {Φ : ℝ → Waves L.core}
    (hΦ : L.IsMeanFlight c Φ) (h0 : Φ 0 =ᵐ[beyondCore L.core] Ψ 0) (t : ℝ) : Φ t =ᵐ[beyondCore L.core] Ψ t := by
  have h1 : Φ 0 = (h.memLp 0).toLp (Ψ 0) := Lp.ext (h0.trans (h.memLp 0).coeFn_toLp.symm)
  rw [(isMeanFlight_iff.1 hΦ).eq_of_start (isMeanFlight_iff.1 (h.isMeanFlight hc)) hc h1 t]
  exact (h.memLp t).coeFn_toLp

section Packets

variable {R D : ℝ} (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6)
include hR hD

/-- **The colliding packets are part of the flow**, for every square-integrable amplitude. -/
theorem isMeanFlight_flight (hc : 0 < c) (f : SquareIntegrable) : L.IsMeanFlight c fun t =>
    LpToLpRestrictCLM Space3 ℂ ℂ (volume : Measure Space3) 2 {x : Space3 | L.core < ‖x‖} (flight hR hD hc t f) := by
  obtain ⟨U, hU0, -, -, hU⟩ := L.exists_flow hc.ne'
  obtain ⟨P, hP⟩ : ∃ P, P = LpToLpRestrictCLM Space3 ℂ ℂ (volume : Measure Space3) 2 {x : Space3 | L.core < ‖x‖} := ⟨_, rfl⟩
  rw [← hP]
  have key : ∀ t, P (flight hR hD hc t f) = U t (P (flight hR hD hc 0 f)) := fun t => by
    refine packets_induction (p := fun f => P (flight hR hD hc t f) = U t (P (flight hR hD hc 0 f)))
      (isClosed_eq (P.continuous.comp (flight hR hD hc t).continuous)
        ((U t).continuous.comp (P.continuous.comp (flight hR hD hc 0).continuous))) (fun {k₁ k₂ φ} h => ?_) f
    have hF := isFlight_packet hR hD h hc
    have h1 : ∀ s, P (flight hR hD hc s (h.memLp.toLp φ)) = (hF.memLp s).toLp (L.packet φ c s) := fun s => by
      rw [flight_toLp hR hD hc s h, hP]
      refine Lp.ext ((LpToLpRestrictCLM_coeFn ℂ _ _).trans ?_)
      filter_upwards [ae_restrict_of_ae (memLp_wholePacket (c := c) hR hD h s).coeFn_toLp, ae_restrict_mem (measurableSet_beyond L.core),
        (hF.memLp s).coeFn_toLp] with x h1 hx h2
      rw [h1, h2, wholePacket, indicator_of_mem hx]
    rw [h1, h1]
    exact (isMeanFlight_iff.1 (hF.isMeanFlight hc.ne')).eq_of_start (isMeanFlight_iff.1 (hU _)) hc.ne' (a := 0) (hU0 _).symm t
  rw [show (fun t => P (flight hR hD hc t f)) = fun t => U t (P (flight hR hD hc 0 f)) from funext key]
  exact hU _

end Packets

end LongTail
end PhyslibColdAtoms.Scattering
