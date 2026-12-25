/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.OutMomenta
import PhyslibColdAtoms.Scattering.WaveUnique

/-!
# One partial wave of a packet keeps its atoms at all times

## Overview

One partial wave of a packet is `w(r, t) = ∫ A(K) e^{-ic|K|²t} u_l(|K|, r) d³K`. The atoms in it up to the
distance `ρ` can only change by what flows through the sphere there, because `u_l = 0` at the core. For a
pair of energies this flow is `u_k u'_{k'} - u'_k u_{k'}`, divided by `k² - k'²`. Far away the waves oscillate in
`ρ` with a rate that depends on the energy, and over a range of energies the flow averages out. So the
atoms in one partial wave are the same at any two times.

## Key results

* `tendsto_integral_distance` : the Riemann-Lebesgue lemma for the distance.
* `LongTail.tendsto_integral_radial` : a partial wave and its slope, averaged over the energies, go to zero
  far away, with the whole `1/r⁶` tail.
* `LongTail.integral_radial_mul` : `(k² - k'²) ∫ u_k u_{k'} dr` up to `ρ` is the flow through the sphere.
* `LongTail.tendsto_waveAt_sub` : the count up to `ρ` at two times differs by an amount that tends to zero.
* `LongTail.lintegral_waveAt` : **one partial wave holds the same number of atoms at all times**.

## Hypotheses

The potential is bounded outside the core and `|U| ≤ D/r⁶` from some distance on. The amplitudes `A` are
integrable, with momenta in a bounded range away from zero.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter LongTail
open scoped Topology Interval ComplexConjugate

/-! ## A. Oscillations far away average out -/

/-- **The Riemann-Lebesgue lemma for the distance.** -/
theorem tendsto_integral_distance {F : Space3 → ℂ} (hF : Integrable F) :
    Tendsto (fun r : ℝ => ∫ K, Complex.exp (Complex.I * (‖K‖ * r : ℝ)) * F K) (cocompact ℝ) (𝓝 0) := by
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℂ, ∀ s, G s = s ^ 2 • ∫ n : Direction, F (s • (n : Space3)) ∂solidAngle :=
    ⟨_, fun _ => rfl⟩
  have hRL := Real.tendsto_integral_exp_smul_cocompact ((Ioi (0 : ℝ)).indicator G)
  have hc' : -(1 / (2 * Real.pi)) ≠ 0 := by have := Real.pi_pos; simp [this.ne']
  have hmap : Tendsto (fun t : ℝ => -(1 / (2 * Real.pi)) * t) (cocompact ℝ) (cocompact ℝ) :=
    (Homeomorph.mulLeft₀ _ hc').isClosedEmbedding.tendsto_cocompact
  refine (hRL.comp hmap).congr fun r => ?_
  have hi : Integrable fun K : Space3 => Complex.exp (Complex.I * (‖K‖ * r : ℝ)) * F K :=
    hF.bdd_mul (c := 1) (by fun_prop : Continuous fun K : Space3 => Complex.exp (Complex.I * (‖K‖ * r : ℝ))).aestronglyMeasurable
      (ae_of_all _ fun K => by rw [mul_comm, Complex.norm_exp_ofReal_mul_I])
  rw [integral_space_eq hi, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  dsimp only
  by_cases hs : s ∈ Ioi (0 : ℝ)
  · have hs0 : 0 < s := hs
    have e1 : ∫ n : Direction, Complex.exp (Complex.I * (‖s • (n : Space3)‖ * r : ℝ)) * F (s • (n : Space3)) ∂solidAngle =
        Complex.exp (Complex.I * (s * r : ℝ)) * ∫ n : Direction, F (s • (n : Space3)) ∂solidAngle := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun n => ?_)
      dsimp only
      rw [norm_smul, norm_direction, mul_one, Real.norm_of_nonneg hs0.le]
    rw [indicator_of_mem hs, indicator_of_mem hs, e1, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, hG, mul_smul_comm]
    congr 3
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp
  · rw [indicator_of_notMem hs, indicator_of_notMem hs, smul_zero]

/-- The same for sines and cosines with any phase. -/
lemma tendsto_integral_sin_cos {F : Space3 → ℂ} (hF : Integrable F) (b : ℝ) :
    Tendsto (fun r : ℝ => ∫ K, (Real.sin (‖K‖ * r - b) : ℂ) * F K) atTop (𝓝 0) ∧
      Tendsto (fun r : ℝ => ∫ K, (Real.cos (‖K‖ * r - b) : ℂ) * F K) atTop (𝓝 0) := by
  have h := tendsto_integral_distance hF
  have h1 := h.mono_left atTop_le_cocompact
  have h2 := (h.mono_left atBot_le_cocompact).comp tendsto_neg_atTop_atBot
  have hi : ∀ r : ℝ, Integrable fun K : Space3 => Complex.exp (Complex.I * (‖K‖ * r : ℝ)) * F K := fun r =>
    hF.bdd_mul (c := 1) (by fun_prop : Continuous fun K : Space3 => Complex.exp (Complex.I * (‖K‖ * r : ℝ))).aestronglyMeasurable
      (ae_of_all _ fun K => by rw [mul_comm, Complex.norm_exp_ofReal_mul_I])
  have key : ∀ α β : ℂ, Tendsto (fun r : ℝ => ∫ K, (α * Complex.exp (Complex.I * (‖K‖ * r : ℝ)) +
      β * Complex.exp (Complex.I * (‖K‖ * (-r) : ℝ))) * F K) atTop (𝓝 0) := fun α β => by
    have h3 := (h1.const_mul α).add (h2.const_mul β)
    simp only [mul_zero, add_zero] at h3
    refine h3.congr fun r => ?_
    simp only [Function.comp]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((hi r).const_mul α) ((hi (-r)).const_mul β)]
    exact integral_congr_ae (ae_of_all _ fun K => by ring)
  constructor
  · refine (key (-(Complex.I / 2) * Complex.exp (-(b * Complex.I))) (Complex.I / 2 * Complex.exp (b * Complex.I))).congr fun r => ?_
    refine integral_congr_ae (ae_of_all _ fun K => ?_)
    dsimp only
    congr 1
    rw [Complex.ofReal_sin, Complex.sin, mul_assoc, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    push_cast
    rw [show -(b * Complex.I) + Complex.I * (‖K‖ * r) = (‖K‖ * r - b) * Complex.I by ring,
      show b * Complex.I + Complex.I * (‖K‖ * -r) = -(‖K‖ * r - b) * Complex.I by ring]
    ring
  · refine (key (1 / 2 * Complex.exp (-(b * Complex.I))) (1 / 2 * Complex.exp (b * Complex.I))).congr fun r => ?_
    refine integral_congr_ae (ae_of_all _ fun K => ?_)
    dsimp only
    congr 1
    rw [Complex.ofReal_cos, Complex.cos, mul_assoc, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    push_cast
    rw [show -(b * Complex.I) + Complex.I * (‖K‖ * r) = (‖K‖ * r - b) * Complex.I by ring,
      show b * Complex.I + Complex.I * (‖K‖ * -r) = -(‖K‖ * r - b) * Complex.I by ring]
    ring

/-! ## B. The partial waves far away, for a range of energies -/

/-- A factor with a limit times an oscillation. -/
private lemma tendsto_mul_osc {s f g : ℝ → ℝ} {s₀ : ℝ} (hs : Tendsto s atTop (𝓝 s₀))
    (hf : Tendsto (fun r => f r - g r) atTop (𝓝 0)) (hg : ∀ r, |g r| ≤ 1) :
    Tendsto (fun r => s r * f r - s₀ * g r) atTop (𝓝 0) := by
  have h1 := (hs.abs.mul hf.abs).add ((hs.sub_const s₀).abs)
  simp only [abs_zero, mul_zero, sub_self, add_zero] at h1
  refine squeeze_zero_norm (fun r => ?_) h1
  rw [Real.norm_eq_abs, show s r * f r - s₀ * g r = s r * (f r - g r) + (s r - s₀) * g r by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  gcongr
  exact mul_le_of_le_one_right (abs_nonneg _) (hg r)

namespace LongTail

variable {L : LongTail} {D R k₁ k₂ : ℝ}

/-- Partial waves are measurable in the wave vector. -/
lemma continuous_radial_vector (l : ℕ) {r : ℝ} (hr : L.core ≤ r) :
    Continuous (fun K : Space3 => (L.radial l ‖K‖ r : ℂ)) ∧ Continuous (fun K : Space3 => (L.radialSlope l ‖K‖ r : ℂ)) := by
  obtain ⟨c1, c2⟩ := continuous_radial_energy (L := L) l hr
  exact ⟨Complex.continuous_ofReal.comp (c1.comp continuous_norm), Complex.continuous_ofReal.comp (c2.comp continuous_norm)⟩

variable (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6)
include hR hD

/-- The form of a partial wave and of its slope far away. -/
lemma tendsto_radial_osc {k : ℝ} (hk : 0 < k) (l : ℕ) :
    Tendsto (fun r => L.radial l k r - (L.farSin l k * Real.sin (k * r - l * (Real.pi / 2)) +
      L.farCos l k * Real.cos (k * r - l * (Real.pi / 2)))) atTop (𝓝 0) ∧
    Tendsto (fun r => L.radialSlope l k r - (k * L.farSin l k * Real.cos (k * r - l * (Real.pi / 2)) +
      -(k * L.farCos l k) * Real.sin (k * r - l * (Real.pi / 2)))) atTop (𝓝 0) := by
  obtain ⟨tA, tB, -⟩ := tendsto_factors hR hD hk l
  have hkr : Tendsto (fun r => k * r) atTop atTop := tendsto_id.const_mul_atTop hk
  have e : ∀ᶠ r in atTop, L.radial l k r = L.sineFactor l k r * freeS l (k * r) + L.cosineFactor l k r * freeC l (k * r) ∧
      L.radialSlope l k r = k * (L.sineFactor l k r * freeS' l (k * r) + L.cosineFactor l k r * freeC' l (k * r)) := by
    filter_upwards [eventually_gt_atTop 0] with r hr
    exact eq_freeMix l hk.ne' hr.ne' (L.radial l k) (L.radialSlope l k)
  constructor
  · have h1 := (tendsto_mul_osc tA ((tendsto_freeS l).comp hkr) fun r => Real.abs_sin_le_one _).add
      (tendsto_mul_osc tB ((tendsto_freeC l).comp hkr) fun r => Real.abs_cos_le_one _)
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [e] with r hr
    rw [hr.1]; ring
  · have h2 : Tendsto (fun r => freeC' l (k * r) - -Real.sin (k * r - l * (Real.pi / 2))) atTop (𝓝 0) :=
      ((tendsto_freeC' l).comp hkr).congr fun r => by simp only [Function.comp]; ring
    have h1 := ((tendsto_mul_osc tA ((tendsto_freeS' l).comp hkr) fun r => Real.abs_cos_le_one _).add
      (tendsto_mul_osc tB h2 fun r => by rw [abs_neg]; exact Real.abs_sin_le_one _)).const_mul k
    rw [add_zero, mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [e] with r hr
    rw [hr.2]; ring

variable (hk₁ : 0 < k₁) (hk₂ : k₁ ≤ k₂)
include hk₁ hk₂

/-- One bound for a partial wave and its slope far away. -/
lemma exists_radial_far_bound (l : ℕ) : ∃ a M, L.core < a ∧ 0 ≤ M ∧ ∀ k ∈ Icc k₁ k₂, ∀ r, a ≤ r →
    |L.radial l k r| ≤ M ∧ |L.radialSlope l k r| ≤ M := by
  obtain ⟨a₀, K, e1, e2, hK, h⟩ := exists_far_bound hR hD hk₁ l hk₂
  have b1 : ∀ᶠ x in atTop, |freeS' l x| ≤ 2 ∧ |freeC' l x| ≤ 2 := by
    filter_upwards [(tendsto_freeS' l).eventually (Metric.ball_mem_nhds 0 one_pos),
      (tendsto_freeC' l).eventually (Metric.ball_mem_nhds 0 one_pos)] with x h3 h4
    rw [dist_zero_right, Real.norm_eq_abs] at h3 h4
    have s1 := Real.abs_sin_le_one (x - l * (Real.pi / 2))
    have s2 := Real.abs_cos_le_one (x - l * (Real.pi / 2))
    constructor
    · have := abs_sub_abs_le_abs_sub (freeS' l x) (Real.cos (x - l * (Real.pi / 2)))
      linarith
    · have := abs_sub_abs_le_abs_sub (freeC' l x) (-Real.sin (x - l * (Real.pi / 2)))
      rw [abs_neg, sub_neg_eq_add] at this
      linarith
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.1 b1
  refine ⟨max a₀ (x₁ / k₁), 2 * K + k₂ * (2 * K), (hR.trans_le e1).trans_le (le_max_left _ _),
    by have := hk₁.trans_le hk₂; positivity, fun k hk r hr => ?_⟩
  have hr0 : a₀ ≤ r := (le_max_left _ _).trans hr
  have hr1 : x₁ / k₁ ≤ r := (le_max_right _ _).trans hr
  have hrp : 0 < r := by linarith
  have hk0 := hk₁.trans_le hk.1
  have hk2 := hk₁.trans_le hk₂
  have hx1 : k₁ * r ≤ k * r := mul_le_mul_of_nonneg_right hk.1 hrp.le
  obtain ⟨-, h3, h4⟩ := h k hk r hr0
  obtain ⟨f1, f2⟩ := h4 (k * r) ((mul_le_mul_of_nonneg_left hr0 hk₁.le).trans hx1)
  obtain ⟨f3, f4⟩ := hx₁ (k * r) (by rw [div_le_iff₀ hk₁] at hr1; linarith)
  obtain ⟨g1, g2⟩ := eq_freeMix l hk0.ne' hrp.ne' (L.radial l k) (L.radialSlope l k)
  have key : ∀ {x y : ℝ}, |x| ≤ 2 → |y| ≤ 2 → |L.sineFactor l k r * x + L.cosineFactor l k r * y| ≤ 2 * K := fun {x y} hx hy => by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    nlinarith [abs_nonneg (L.sineFactor l k r), abs_nonneg (L.cosineFactor l k r)]
  have u1 : |L.radial l k r| ≤ 2 * K := by rw [g1]; exact key f1 f2
  have u2 : |L.radialSlope l k r| ≤ k₂ * (2 * K) := by
    rw [g2, abs_mul, abs_of_pos hk0]
    exact mul_le_mul hk.2 (key f3 f4) (abs_nonneg _) hk2.le
  have p1 : 0 ≤ k₂ * (2 * K) := by positivity
  exact ⟨by linarith, by linarith⟩

/-- **A partial wave far away averages out over the energies**, and so does its slope. -/
theorem tendsto_integral_radial (l : ℕ) {F : Space3 → ℂ} (hF : Integrable F) (h0 : ∀ K ∉ shell k₁ k₂, F K = 0) :
    Tendsto (fun r => ∫ K, (L.radial l ‖K‖ r : ℂ) * F K) atTop (𝓝 0) ∧
      Tendsto (fun r => ∫ K, (L.radialSlope l ‖K‖ r : ℂ) * F K) atTop (𝓝 0) := by
  obtain ⟨a, M, ha, hM, hb⟩ := exists_radial_far_bound hR hD hk₁ hk₂ l
  have hsub : Icc k₁ k₂ ⊆ Ioi 0 := fun k hk => hk₁.trans_le hk.1
  obtain ⟨c1, c2⟩ := continuousOn_far hR hD l
  -- a continuous function of the energy times `F`
  have hg : ∀ {g : ℝ → ℝ}, ContinuousOn g (Ioi 0) → Integrable fun K : Space3 => (g ‖K‖ : ℂ) * F K := fun {g} hg => by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := k₁) (b := k₂)).exists_bound_of_continuousOn (hg.mono hsub)
    have hm : AEStronglyMeasurable (fun K : Space3 => (shell k₁ k₂).indicator (fun K => (g ‖K‖ : ℂ)) K) := by
      refine (aestronglyMeasurable_indicator_iff (isClosed_shell k₁ k₂).measurableSet).2 ?_
      exact (Complex.continuous_ofReal.comp_continuousOn ((hg.mono hsub).comp continuous_norm.continuousOn
        fun K hK => hK)).aestronglyMeasurable (isClosed_shell k₁ k₂).measurableSet
    refine (hF.bdd_mul (c := |C|) hm (ae_of_all _ fun K => ?_)).congr (ae_of_all _ fun K => ?_)
    · by_cases hK : K ∈ shell k₁ k₂
      · rw [indicator_of_mem hK, Complex.norm_real]; exact (hC _ hK).trans (le_abs_self _)
      · rw [indicator_of_notMem hK, norm_zero]; exact abs_nonneg _
    · dsimp only
      by_cases hK : K ∈ shell k₁ k₂
      · rw [indicator_of_mem hK]
      · rw [h0 K hK, mul_zero, mul_zero]
  have key : ∀ {v : ℝ → ℝ → ℝ} {g₁ g₂ : ℝ → ℝ}, ContinuousOn g₁ (Ioi 0) → ContinuousOn g₂ (Ioi 0) →
      (∀ r, a ≤ r → Continuous fun K : Space3 => (v ‖K‖ r : ℂ)) → (∀ k ∈ Icc k₁ k₂, ∀ r, a ≤ r → |v k r| ≤ M) →
      (∀ k ∈ Icc k₁ k₂, Tendsto (fun r => v k r - (g₁ k * Real.sin (k * r - l * (Real.pi / 2)) +
        g₂ k * Real.cos (k * r - l * (Real.pi / 2)))) atTop (𝓝 0)) →
      Tendsto (fun r => ∫ K, (v ‖K‖ r : ℂ) * F K) atTop (𝓝 0) := fun {v g₁ g₂} hg₁ hg₂ hv hvM hlim => by
    have i1 := hg hg₁
    have i2 := hg hg₂
    obtain ⟨C₁, hC₁⟩ := (isCompact_Icc (a := k₁) (b := k₂)).exists_bound_of_continuousOn (hg₁.mono hsub)
    obtain ⟨C₂, hC₂⟩ := (isCompact_Icc (a := k₁) (b := k₂)).exists_bound_of_continuousOn (hg₂.mono hsub)
    have t1 := (tendsto_integral_sin_cos i1 (l * (Real.pi / 2))).1
    have t2 := (tendsto_integral_sin_cos i2 (l * (Real.pi / 2))).2
    have cs : ∀ r : ℝ, Continuous fun K : Space3 => (Real.sin (‖K‖ * r - l * (Real.pi / 2)) : ℂ) := fun r => by fun_prop
    have cc : ∀ r : ℝ, Continuous fun K : Space3 => (Real.cos (‖K‖ * r - l * (Real.pi / 2)) : ℂ) := fun r => by fun_prop
    have j1 : ∀ r : ℝ, Integrable fun K : Space3 => (Real.sin (‖K‖ * r - l * (Real.pi / 2)) : ℂ) * ((g₁ ‖K‖ : ℂ) * F K) := fun r =>
      i1.bdd_mul (c := 1) (cs r).aestronglyMeasurable (ae_of_all _ fun K => by rw [Complex.norm_real]; exact Real.abs_sin_le_one _)
    have j2 : ∀ r : ℝ, Integrable fun K : Space3 => (Real.cos (‖K‖ * r - l * (Real.pi / 2)) : ℂ) * ((g₂ ‖K‖ : ℂ) * F K) := fun r =>
      i2.bdd_mul (c := 1) (cc r).aestronglyMeasurable (ae_of_all _ fun K => by rw [Complex.norm_real]; exact Real.abs_cos_le_one _)
    have j3 : ∀ r, a ≤ r → Integrable fun K : Space3 => (v ‖K‖ r : ℂ) * F K := fun r hr => by
      refine (hF.norm.const_mul M).mono' ((hv r hr).aestronglyMeasurable.mul hF.aestronglyMeasurable) (ae_of_all _ fun K => ?_)
      by_cases hK : K ∈ shell k₁ k₂
      · rw [norm_mul, Complex.norm_real]; exact mul_le_mul_of_nonneg_right (hvM _ hK r hr) (norm_nonneg _)
      · rw [h0 K hK]; simp
    have t3 : Tendsto (fun r => ∫ K, ((v ‖K‖ r : ℂ) * F K - ((Real.sin (‖K‖ * r - l * (Real.pi / 2)) : ℂ) * ((g₁ ‖K‖ : ℂ) * F K) +
        (Real.cos (‖K‖ * r - l * (Real.pi / 2)) : ℂ) * ((g₂ ‖K‖ : ℂ) * F K)))) atTop (𝓝 0) := by
      rw [← integral_zero Space3 ℂ (μ := volume)]
      refine tendsto_integral_filter_of_dominated_convergence (fun K => (M + (|C₁| + |C₂|)) * ‖F K‖) ?_ ?_ (hF.norm.const_mul _)
        (ae_of_all _ fun K => ?_)
      · filter_upwards [eventually_ge_atTop a] with r hr
        exact ((j3 r hr).sub ((j1 r).add (j2 r))).aestronglyMeasurable
      · filter_upwards [eventually_ge_atTop a] with r hr
        refine ae_of_all _ fun K => ?_
        by_cases hK : K ∈ shell k₁ k₂
        · have e : (v ‖K‖ r : ℂ) * F K - ((Real.sin (‖K‖ * r - l * (Real.pi / 2)) : ℂ) * ((g₁ ‖K‖ : ℂ) * F K) +
              (Real.cos (‖K‖ * r - l * (Real.pi / 2)) : ℂ) * ((g₂ ‖K‖ : ℂ) * F K)) =
              ((v ‖K‖ r - (g₁ ‖K‖ * Real.sin (‖K‖ * r - l * (Real.pi / 2)) + g₂ ‖K‖ * Real.cos (‖K‖ * r - l * (Real.pi / 2))) : ℝ) : ℂ) * F K := by
            push_cast; ring
          rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          refine (abs_sub _ _).trans (add_le_add (hvM _ hK r hr) ((abs_add_le _ _).trans (add_le_add ?_ ?_)))
          · rw [abs_mul]
            exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans ((hC₁ _ hK).trans (le_abs_self _))
          · rw [abs_mul]
            exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans ((hC₂ _ hK).trans (le_abs_self _))
        · rw [h0 K hK]; simp
      · by_cases hK : K ∈ shell k₁ k₂
        · have h1 := ((Complex.continuous_ofReal.tendsto _).comp (hlim _ hK)).mul_const (F K)
          rw [Complex.ofReal_zero, zero_mul] at h1
          refine h1.congr fun r => ?_
          simp only [Function.comp]; push_cast; ring
        · simp only [h0 K hK, mul_zero, add_zero, sub_zero]; exact tendsto_const_nhds
    have t4 := t3.add (t1.add t2)
    simp only [add_zero] at t4
    refine t4.congr' ?_
    filter_upwards [eventually_ge_atTop a] with r hr
    have j4 : Integrable fun K : Space3 => (Real.sin (‖K‖ * r - l * (Real.pi / 2)) : ℂ) * ((g₁ ‖K‖ : ℂ) * F K) +
        (Real.cos (‖K‖ * r - l * (Real.pi / 2)) : ℂ) * ((g₂ ‖K‖ : ℂ) * F K) := (j1 r).add (j2 r)
    rw [integral_sub (j3 r hr) j4, integral_add (j1 r) (j2 r)]
    ring
  refine ⟨key c1 c2 (fun r hr => (continuous_radial_vector (L := L) l (ha.le.trans hr)).1) (fun k hk r hr => (hb k hk r hr).1)
    fun k hk => (tendsto_radial_osc hR hD (hsub hk) l).1, ?_⟩
  refine key (g₁ := fun k => -(k * L.farCos l k)) (g₂ := fun k => k * L.farSin l k) (continuousOn_id.mul c2).neg (continuousOn_id.mul c1)
    (fun r hr => (continuous_radial_vector (L := L) l (ha.le.trans hr)).2) (fun k hk r hr => (hb k hk r hr).2) fun k hk => ?_
  exact (tendsto_radial_osc hR hD (hsub hk) l).2.congr fun r => by ring

/-! ## C. The flow through a sphere -/

omit hR hD hk₁ hk₂ in
lemma continuous_radial_place (l : ℕ) (k : ℝ) : Continuous (L.radial l k) :=
  (continuous_pow (l + 1)).mul (continuous_regWave (L.coeff_boundedBy k)
    ((L.cut L.core le_rfl).continuous_regStart _) L.core_nonneg)

omit hR hD hk₁ hk₂ in
/-- **What two energies have in common up to the distance `ρ` flows through the sphere there**: nothing
flows through the core. -/
theorem integral_radial_mul (l : ℕ) (k k' : ℝ) {ρ : ℝ} (hρ : L.core < ρ) :
    (k ^ 2 - k' ^ 2) * ∫ r in L.core..ρ, L.radial l k r * L.radial l k' r =
      L.radial l k ρ * L.radialSlope l k' ρ - L.radialSlope l k ρ * L.radial l k' ρ := by
  have h := L.radialSolution l k
  have h' := L.radialSolution l k'
  have cu := (continuous_radial_place (L := L) l k).mul (continuous_radial_place (L := L) l k')
  obtain ⟨W, hW⟩ : ∃ W : ℝ → ℝ, W = fun r => L.radial l k r * L.radialSlope l k' r - L.radialSlope l k r * L.radial l k' r :=
    ⟨_, rfl⟩
  have step : ∀ a ∈ Ioc L.core ρ, W ρ - W a = ∫ r in a..ρ, (k ^ 2 - k' ^ 2) * (L.radial l k r * L.radial l k' r) := fun a ha => by
    have a1 := ((h.ac_value ha.1 hρ).mul (h'.ac a ha.1 ρ hρ)).sub ((h.ac a ha.1 ρ hρ).mul (h'.ac_value ha.1 hρ))
    have e := a1.integral_deriv_eq_sub
    rw [hW]
    refine e.symm.trans (intervalIntegral.integral_congr_ae ?_)
    filter_upwards [h.eq, h'.eq] with r e1 e2 hr
    rw [uIoc_of_le ha.2] at hr
    have hr' := ha.1.trans hr.1
    refine (((h.hasDerivAt r hr').mul (e2 hr')).sub ((e1 hr').mul (h'.hasDerivAt r hr'))).deriv.trans ?_
    simp only [coeff]; ring
  have t0 : Tendsto W (𝓝[>] L.core) (𝓝 0) := by
    obtain ⟨u1, ⟨P, p1⟩, -⟩ := L.radial_begins l k
    obtain ⟨u2, ⟨P', p2⟩, -⟩ := L.radial_begins l k'
    have := (u1.mul p2).sub (p1.mul u2)
    rw [hW]
    simpa using this
  have t1 : Tendsto (fun a => ∫ r in a..ρ, (k ^ 2 - k' ^ 2) * (L.radial l k r * L.radial l k' r)) (𝓝[>] L.core)
      (𝓝 (∫ r in L.core..ρ, (k ^ 2 - k' ^ 2) * (L.radial l k r * L.radial l k' r))) := by
    have hc : Continuous fun r => (k ^ 2 - k' ^ 2) * (L.radial l k r * L.radial l k' r) := continuous_const.mul cu
    have h1 := (intervalIntegral.continuous_primitive (μ := volume) (fun a b => hc.intervalIntegrable a b) ρ).neg.tendsto L.core
    refine (h1.mono_left nhdsWithin_le_nhds).congr' (Eventually.of_forall fun a => ?_) |>.trans (le_of_eq ?_)
    · exact (intervalIntegral.integral_symm _ _).symm
    · rw [intervalIntegral.integral_symm]; rfl
  have t2 := (tendsto_const_nhds (x := W ρ)).sub t0
  rw [sub_zero] at t2
  have e := tendsto_nhds_unique (t2.congr' (by
    filter_upwards [Ioc_mem_nhdsGT hρ] with a ha using step a ha)) t1
  rw [← intervalIntegral.integral_const_mul, ← e, hW]

/-! ## D. One partial wave of a packet -/

omit hR hD hk₁ hk₂ in
variable (L) in
/-- One partial wave of a packet at the distance `r`, times `r`. -/
noncomputable def waveAt (l : ℕ) (A : Space3 → ℂ) (c t r : ℝ) : ℂ :=
  ∫ K, energyPhase c t ‖K‖ * (A K * L.radial l ‖K‖ r)

omit hR hD hk₁ hk₂ in
private lemma flow_pair_facts {v w : ℝ → ℝ} {M : ℝ} (hv : Continuous fun K : Space3 => (v ‖K‖ : ℂ))
    (hw : Continuous fun K : Space3 => (w ‖K‖ : ℂ)) (hM : 0 ≤ M)
    (bv : ∀ k ∈ Icc k₁ k₂, |v k| ≤ M) (bw : ∀ k ∈ Icc k₁ k₂, |w k| ≤ M)
    {F : Space3 × Space3 → ℂ} (hF : Integrable F) (h0 : ∀ z, z.1 ∉ shell k₁ k₂ ∨ z.2 ∉ shell k₁ k₂ → F z = 0) :
    (∀ z, ‖(v ‖z.1‖ : ℂ) * (w ‖z.2‖ : ℂ) * F z‖ ≤ M * M * ‖F z‖) ∧
      Integrable fun z : Space3 × Space3 => (v ‖z.1‖ : ℂ) * (w ‖z.2‖ : ℂ) * F z := by
  have hb : ∀ z, ‖(v ‖z.1‖ : ℂ) * (w ‖z.2‖ : ℂ) * F z‖ ≤ M * M * ‖F z‖ := fun z => by
    by_cases hz : z.1 ∈ shell k₁ k₂ ∧ z.2 ∈ shell k₁ k₂
    · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
      gcongr
      exacts [bv _ hz.1, bw _ hz.2]
    · rw [h0 z (not_and_or.1 hz)]; simp
  exact ⟨hb, (hF.norm.const_mul (M * M)).mono' (((hv.comp continuous_fst).mul (hw.comp continuous_snd)).aestronglyMeasurable.mul
      hF.aestronglyMeasurable) (ae_of_all _ hb)⟩

omit hR hD hk₁ hk₂ in
/-- The flow through a far sphere averages out over pairs of energies. -/
private lemma tendsto_flow_pair {v w : ℝ → ℝ → ℝ} {a M : ℝ} (hv : ∀ r, a ≤ r → Continuous fun K : Space3 => (v ‖K‖ r : ℂ))
    (hw : ∀ r, a ≤ r → Continuous fun K : Space3 => (w ‖K‖ r : ℂ)) (hM : 0 ≤ M)
    (bv : ∀ k ∈ Icc k₁ k₂, ∀ r, a ≤ r → |v k r| ≤ M) (bw : ∀ k ∈ Icc k₁ k₂, ∀ r, a ≤ r → |w k r| ≤ M)
    (hRL : ∀ {G : Space3 → ℂ}, Integrable G → (∀ K ∉ shell k₁ k₂, G K = 0) → Tendsto (fun r => ∫ K, (v ‖K‖ r : ℂ) * G K) atTop (𝓝 0))
    {F : Space3 × Space3 → ℂ} (hF : Integrable F) (h0 : ∀ z, z.1 ∉ shell k₁ k₂ ∨ z.2 ∉ shell k₁ k₂ → F z = 0) :
    Tendsto (fun r => ∫ z, (v ‖z.1‖ r : ℂ) * (w ‖z.2‖ r : ℂ) * F z) atTop (𝓝 0) := by
  have hb := fun r (hr : a ≤ r) => (flow_pair_facts (hv r hr) (hw r hr) hM (fun k hk => bv k hk r hr) (fun k hk => bw k hk r hr) hF h0).1
  have hi := fun r (hr : a ≤ r) => (flow_pair_facts (hv r hr) (hw r hr) hM (fun k hk => bv k hk r hr) (fun k hk => bw k hk r hr) hF h0).2
  rw [Measure.volume_eq_prod] at hF hi
  have hF' := hF.swap
  have t : Tendsto (fun r => ∫ K', ∫ K, (v ‖K‖ r : ℂ) * (w ‖K'‖ r : ℂ) * F (K, K')) atTop (𝓝 (∫ _K' : Space3, (0 : ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun K' => M * M * ∫ K, ‖F (K, K')‖) ?_ ?_
      ((hF'.integral_norm_prod_left).const_mul _) ?_
    · filter_upwards [eventually_ge_atTop a] with r hr
      exact (hi r hr).swap.integral_prod_left.aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop a] with r hr
      filter_upwards [hF'.prod_right_ae] with K' hK'
      rw [← integral_const_mul]
      exact norm_integral_le_of_norm_le (hK'.norm.const_mul _) (ae_of_all _ fun K => hb r hr (K, K'))
    · filter_upwards [hF'.prod_right_ae] with K' hK'
      by_cases hs : K' ∈ shell k₁ k₂
      · have h1 := hRL (G := fun K => F (K, K')) hK' fun K hK => h0 _ (Or.inl hK)
        have h2 := h1.norm.const_mul M
        rw [norm_zero, mul_zero] at h2
        refine squeeze_zero_norm' ?_ h2
        filter_upwards [eventually_ge_atTop a] with r hr
        have e : ∫ K, (v ‖K‖ r : ℂ) * (w ‖K'‖ r : ℂ) * F (K, K') = (w ‖K'‖ r : ℂ) * ∫ K, (v ‖K‖ r : ℂ) * F (K, K') := by
          rw [← integral_const_mul]
          exact integral_congr_ae (ae_of_all _ fun K => by ring)
        rw [e, norm_mul, Complex.norm_real]
        gcongr
        exact bw _ hs r hr
      · simp only [h0 (_, K') (Or.inr hs), mul_zero, integral_zero]; exact tendsto_const_nhds
  rw [integral_zero] at t
  refine t.congr' ?_
  filter_upwards [eventually_ge_atTop a] with r hr
  rw [Measure.volume_eq_prod, integral_prod_symm _ (hi r hr)]

omit hR hD hk₁ hk₂ in
private lemma norm_pairPhase_sub_le (c t s d : ℝ) :
    ‖Complex.exp (-(Complex.I * (c * d * t : ℝ))) - Complex.exp (-(Complex.I * (c * d * s : ℝ)))‖ ≤ |c * (t - s)| * |d| := by
  have e : Complex.exp (-(Complex.I * (c * d * t : ℝ))) - Complex.exp (-(Complex.I * (c * d * s : ℝ))) =
      Complex.exp (Complex.I * (-(c * d * s) : ℝ)) * (Complex.exp (Complex.I * (-(c * (t - s) * d) : ℝ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2 <;> push_cast <;> ring
  rw [e, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul, ← abs_mul]
  exact (Real.norm_exp_I_mul_ofReal_sub_one_le).trans (by rw [Real.norm_eq_abs, abs_neg])

/-- **The atoms in one partial wave up to a far distance** change by an amount that tends to zero. -/
theorem tendsto_waveAt_sub (l : ℕ) {A : Space3 → ℂ} (hA : Integrable A) (h0 : ∀ K ∉ shell k₁ k₂, A K = 0) (c t s : ℝ) :
    Tendsto (fun ρ => (∫ r in L.core..ρ, ‖L.waveAt l A c t r‖ ^ 2) - ∫ r in L.core..ρ, ‖L.waveAt l A c s r‖ ^ 2) atTop (𝓝 0) := by
  obtain ⟨a, M, ha, hM, hb⟩ := exists_radial_far_bound hR hD hk₁ hk₂ l
  -- pairs of wave vectors
  obtain ⟨P, hP⟩ : ∃ P : Space3 × Space3 → ℂ, P = fun z => A z.1 * conj (A z.2) := ⟨_, rfl⟩
  have iP : Integrable P (volume.prod volume) := by rw [hP]; exact hA.mul_prod ((LinearIsometryEquiv.integrable_comp_iff Complex.conjLIE).2 hA)
  have hP0 : ∀ z, z.1 ∉ shell k₁ k₂ ∨ z.2 ∉ shell k₁ k₂ → P z = 0 := fun z hz => by
    rw [hP]; rcases hz with h | h <;> simp [h0 _ h]
  obtain ⟨d, hd⟩ : ∃ d : Space3 × Space3 → ℝ, d = fun z => ‖z.1‖ ^ 2 - ‖z.2‖ ^ 2 := ⟨_, rfl⟩
  have cd : Continuous d := by rw [hd]; fun_prop
  obtain ⟨E, hE⟩ : ∃ E : ℝ → Space3 × Space3 → ℂ, E = fun t z => Complex.exp (-(Complex.I * (c * d z * t : ℝ))) := ⟨_, rfl⟩
  have cE : ∀ t, Continuous (E t) := fun t => by rw [hE]; fun_prop
  have nE : ∀ t z, ‖E t z‖ = 1 := fun t z => by
    simp only [hE]
    rw [show -(Complex.I * ((c * d z * t : ℝ) : ℂ)) = ((-(c * d z * t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  -- the count up to a distance, as an integral over pairs
  have count : ∀ t ρ, L.core < ρ → Integrable (fun z => E t z * P z *
      ((∫ r in L.core..ρ, L.radial l ‖z.1‖ r * L.radial l ‖z.2‖ r : ℝ) : ℂ)) (volume.prod volume) ∧ ((∫ r in L.core..ρ, ‖L.waveAt l A c t r‖ ^ 2 : ℝ) : ℂ) =
      ∫ z, E t z * P z * ((∫ r in L.core..ρ, L.radial l ‖z.1‖ r * L.radial l ‖z.2‖ r : ℝ) : ℂ) ∂(volume.prod volume) := fun t ρ hρ => by
    obtain ⟨v, hv⟩ : ∃ v : ℝ → ℝ → ℝ, v = fun k r => L.radial l k (max r L.core) := ⟨_, rfl⟩
    have cv1 : ∀ r, Continuous fun k => v k r := fun r => by
      rw [hv]; exact (continuous_radial_energy (L := L) l (le_max_right _ _)).1
    have cv2 : ∀ k, Continuous (v k) := fun k => by
      rw [hv]; exact (continuous_radial_place (L := L) l k).comp (by fun_prop)
    have ev : ∀ k, ∀ r ∈ uIcc L.core ρ, v k r = L.radial l k r := fun k r hr => by
      rw [uIcc_of_le hρ.le] at hr
      simp only [hv, max_eq_left hr.1]
    have mv : Measurable (Function.uncurry v) := measurable_uncurry_of_continuous_of_measurable cv1 fun k => (cv2 k).measurable
    obtain ⟨B, hB, hvB⟩ := exists_radial_bound (L := L) l k₂ hρ.le
    have sq : ∀ r ∈ uIcc L.core ρ, ((‖L.waveAt l A c t r‖ ^ 2 : ℝ) : ℂ) =
        ∫ z, E t z * P z * ((v ‖z.1‖ r * v ‖z.2‖ r : ℝ) : ℂ) ∂(volume.prod volume) := fun r hr => by
      have e1 : L.waveAt l A c t r = ∫ K, energyPhase c t ‖K‖ * (A K * v ‖K‖ r) := by
        rw [waveAt]; simp only [ev _ r hr]
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, e1, ← integral_conj,
        ← integral_prod_mul (μ := (volume : Measure Space3)) (ν := (volume : Measure Space3))
          (fun K => energyPhase c t ‖K‖ * (A K * v ‖K‖ r)) fun K => conj (energyPhase c t ‖K‖ * (A K * v ‖K‖ r))]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only [map_mul, Complex.conj_ofReal, hP, hE, hd, energyPhase]
      have e2 : Complex.exp (-(Complex.I * (c * (‖z.1‖ ^ 2 - ‖z.2‖ ^ 2) * t : ℝ))) =
          Complex.exp (-(Complex.I * (c * ‖z.1‖ ^ 2 * t : ℝ))) * conj (Complex.exp (-(Complex.I * (c * ‖z.2‖ ^ 2 * t : ℝ)))) := by
        rw [← Complex.exp_conj, ← Complex.exp_add]
        congr 1
        simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
        push_cast; ring
      rw [e2]; push_cast; ring
    have hle := hρ.le
    have joint : Integrable (Function.uncurry fun r z => E t z * P z * ((v ‖z.1‖ r * v ‖z.2‖ r : ℝ) : ℂ))
        ((volume.restrict (Ioc L.core ρ)).prod (volume.prod volume)) := by
      have m1 : Measurable fun y : ℝ × (Space3 × Space3) => ((v ‖y.2.1‖ y.1 * v ‖y.2.2‖ y.1 : ℝ) : ℂ) := by
        have q1 : Measurable fun y : ℝ × (Space3 × Space3) => v ‖y.2.1‖ y.1 :=
          mv.comp (by fun_prop : Measurable fun y : ℝ × (Space3 × Space3) => (‖y.2.1‖, y.1))
        have q2 : Measurable fun y : ℝ × (Space3 × Space3) => v ‖y.2.2‖ y.1 :=
          mv.comp (by fun_prop : Measurable fun y : ℝ × (Space3 × Space3) => (‖y.2.2‖, y.1))
        exact Complex.measurable_ofReal.comp (q1.mul q2)
      have i1 : Integrable (fun y : ℝ × (Space3 × Space3) => (B * B) * ‖P y.2‖)
          ((volume.restrict (Ioc L.core ρ)).prod (volume.prod volume)) := (iP.norm.comp_snd _).const_mul _
      refine i1.mono' ((((cE t).comp continuous_snd).aestronglyMeasurable.mul iP.aestronglyMeasurable.comp_snd).mul m1.aestronglyMeasurable) ?_
      have hr : ∀ᵐ y : ℝ × (Space3 × Space3) ∂((volume.restrict (Ioc L.core ρ)).prod (volume.prod volume)), y.1 ∈ Ioc L.core ρ :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
      filter_upwards [hr] with y hy
      dsimp only [Function.uncurry]
      rw [norm_mul, norm_mul, nE, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      by_cases hz : y.2.1 ∈ shell k₁ k₂ ∧ y.2.2 ∈ shell k₁ k₂
      · have hvy : ∀ {K : Space3}, K ∈ shell k₁ k₂ → |v ‖K‖ y.1| ≤ B := fun {K} hK => by
          simp only [hv, max_eq_left hy.1.le]
          exact hvB _ (by rw [abs_norm]; exact hK.2) _ ⟨hy.1.le, hy.2⟩
        rw [mul_comm]
        gcongr
        exacts [hvy hz.1, hvy hz.2]
      · rw [hP0 _ (not_and_or.1 hz)]; simp
    have e3 : ∀ z, ∫ r in Ioc L.core ρ, E t z * P z * ((v ‖z.1‖ r * v ‖z.2‖ r : ℝ) : ℂ) =
        E t z * P z * ((∫ r in L.core..ρ, L.radial l ‖z.1‖ r * L.radial l ‖z.2‖ r : ℝ) : ℂ) := fun z => by
      have e4 : ∫ r in L.core..ρ, v ‖z.1‖ r * v ‖z.2‖ r = ∫ r in L.core..ρ, L.radial l ‖z.1‖ r * L.radial l ‖z.2‖ r :=
        intervalIntegral.integral_congr fun r hr => by simp only [ev _ r hr]
      rw [integral_const_mul, integral_complex_ofReal, ← intervalIntegral.integral_of_le hle, e4]
    refine ⟨joint.integral_prod_right.congr (ae_of_all _ e3), ?_⟩
    rw [← intervalIntegral.integral_ofReal, intervalIntegral.integral_congr sq, intervalIntegral.integral_of_le hle,
      integral_integral_swap joint]
    exact integral_congr_ae (ae_of_all _ e3)
  -- the difference of two times, without the energy difference
  obtain ⟨H, hH⟩ : ∃ H : Space3 × Space3 → ℂ, H = fun z => (E t z - E s z) * P z * ((d z)⁻¹ : ℝ) := ⟨_, rfl⟩
  have iH : Integrable H (volume.prod volume) := by
    refine (iP.norm.const_mul |c * (t - s)|).mono' ?_ (ae_of_all _ fun z => ?_)
    · rw [hH]
      exact ((((cE t).sub (cE s)).aestronglyMeasurable).mul iP.aestronglyMeasurable).mul
        (Complex.measurable_ofReal.comp cd.measurable.inv).aestronglyMeasurable
    · have h1 : ‖E t z - E s z‖ ≤ |c * (t - s)| * |d z| := by rw [hE]; exact norm_pairPhase_sub_le c t s (d z)
      rw [hH]
      dsimp only
      rw [norm_mul, norm_mul, Complex.norm_real, norm_inv, Real.norm_eq_abs]
      calc ‖E t z - E s z‖ * ‖P z‖ * |d z|⁻¹ ≤ |c * (t - s)| * |d z| * ‖P z‖ * |d z|⁻¹ := by gcongr
        _ = |c * (t - s)| * ‖P z‖ * (|d z| * |d z|⁻¹) := by ring
        _ ≤ |c * (t - s)| * ‖P z‖ * 1 := by gcongr; exact mul_inv_le_one
        _ = _ := mul_one _
  have hH0 : ∀ z, z.1 ∉ shell k₁ k₂ ∨ z.2 ∉ shell k₁ k₂ → H z = 0 := fun z hz => by
    simp only [hH, hP0 z hz, mul_zero, zero_mul]
  have hu := fun r (hr : a ≤ r) => (continuous_radial_vector (L := L) l (ha.le.trans hr)).1
  have hp := fun r (hr : a ≤ r) => (continuous_radial_vector (L := L) l (ha.le.trans hr)).2
  rw [← Measure.volume_eq_prod] at iH iP
  have t1 := tendsto_flow_pair (v := L.radial l) (w := L.radialSlope l) hu hp hM (fun k hk r hr => (hb k hk r hr).1)
    (fun k hk r hr => (hb k hk r hr).2) (fun hG hG0 => (tendsto_integral_radial hR hD hk₁ hk₂ l hG hG0).1) iH hH0
  have t2 := tendsto_flow_pair (v := L.radialSlope l) (w := L.radial l) hp hu hM (fun k hk r hr => (hb k hk r hr).2)
    (fun k hk r hr => (hb k hk r hr).1) (fun hG hG0 => (tendsto_integral_radial hR hD hk₁ hk₂ l hG hG0).2) iH hH0
  have t3 := (t1.sub t2).norm
  rw [sub_zero, norm_zero] at t3
  refine squeeze_zero_norm' ?_ t3
  filter_upwards [eventually_ge_atTop a] with ρ hρ
  have hρ' := ha.trans_le hρ
  obtain ⟨i1, c1⟩ := count t ρ hρ'
  obtain ⟨i2, c2⟩ := count s ρ hρ'
  have j1 := (flow_pair_facts (hu ρ hρ) (hp ρ hρ) hM (fun k hk => (hb k hk ρ hρ).1) (fun k hk => (hb k hk ρ hρ).2) iH hH0).2
  have j2 := (flow_pair_facts (hp ρ hρ) (hu ρ hρ) hM (fun k hk => (hb k hk ρ hρ).2) (fun k hk => (hb k hk ρ hρ).1) iH hH0).2
  rw [← integral_sub j1 j2, ← Complex.norm_real, Complex.ofReal_sub, c1, c2, ← integral_sub i1 i2, Measure.volume_eq_prod]
  refine le_of_eq (congrArg _ (integral_congr_ae (ae_of_all _ fun z => ?_)))
  dsimp only
  have hg := integral_radial_mul (L := L) l ‖z.1‖ ‖z.2‖ hρ'
  generalize (∫ r in L.core..ρ, L.radial l ‖z.1‖ r * L.radial l ‖z.2‖ r) = g at hg ⊢
  have hg' : (d z : ℂ) * g = L.radial l ‖z.1‖ ρ * L.radialSlope l ‖z.2‖ ρ - L.radialSlope l ‖z.1‖ ρ * L.radial l ‖z.2‖ ρ := by
    rw [hd]; exact_mod_cast hg
  have hz : (E t z - E s z) * ((d z)⁻¹ : ℝ) * (d z : ℂ) = E t z - E s z := by
    by_cases h : d z = 0
    · have : E t z = E s z := by simp only [hE, h, mul_zero, zero_mul]
      rw [this, sub_self, zero_mul, zero_mul]
    · have : (d z : ℂ) ≠ 0 := by exact_mod_cast h
      push_cast; field_simp
  simp only [hH]
  linear_combination (-(g : ℂ) * P z) * hz + ((E t z - E s z) * P z * ((d z)⁻¹ : ℝ)) * hg'

omit hR hD hk₁ hk₂ in
/-- A partial wave is measurable in the distance, and bounded up to every distance. -/
lemma waveAt_facts (l : ℕ) {A : Space3 → ℂ} (hA : Integrable A) (h0 : ∀ K ∉ shell k₁ k₂, A K = 0) (c t : ℝ) :
    AEStronglyMeasurable (L.waveAt l A c t) (volume.restrict (Ioi L.core)) ∧
      ∀ ρ, L.core < ρ → ∃ C, ∀ r ∈ Ioc L.core ρ, ‖L.waveAt l A c t r‖ ≤ C := by
  constructor
  · obtain ⟨v, hv⟩ : ∃ v : ℝ → ℝ → ℝ, v = fun k r => L.radial l k (max r L.core) := ⟨_, rfl⟩
    have mv : Measurable (Function.uncurry v) := measurable_uncurry_of_continuous_of_measurable (fun r => by
      rw [hv]; exact (continuous_radial_energy (L := L) l (le_max_right _ _)).1) fun k => by
      rw [hv]; exact ((continuous_radial_place (L := L) l k).comp (by fun_prop)).measurable
    have m1 : AEStronglyMeasurable (fun y : ℝ × Space3 => energyPhase c t ‖y.2‖ * (A y.2 * (v ‖y.2‖ y.1 : ℂ)))
        ((volume.restrict (Ioi L.core)).prod volume) := by
      have q1 : Measurable fun y : ℝ × Space3 => (v ‖y.2‖ y.1 : ℂ) := Complex.measurable_ofReal.comp
        (mv.comp (by fun_prop : Measurable fun y : ℝ × Space3 => (‖y.2‖, y.1)))
      exact (((continuous_energyPhase c t).comp (continuous_norm.comp continuous_snd)).aestronglyMeasurable).mul
        (hA.aestronglyMeasurable.comp_snd.mul q1.aestronglyMeasurable)
    refine m1.integral_prod_right'.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr : L.core < r := hr
    simp only [waveAt, hv, max_eq_left hr.le]
  · intro ρ hρ
    obtain ⟨B, hB, hvB⟩ := exists_radial_bound (L := L) l k₂ hρ.le
    refine ⟨∫ K, B * ‖A K‖, fun r hr => ?_⟩
    refine norm_integral_le_of_norm_le (hA.norm.const_mul B) (ae_of_all _ fun K => ?_)
    rw [norm_mul, norm_energyPhase, one_mul, norm_mul, Complex.norm_real, mul_comm]
    by_cases hK : K ∈ shell k₁ k₂
    · exact mul_le_mul_of_nonneg_right (hvB _ (by rw [abs_norm]; exact hK.2) r ⟨hr.1.le, hr.2⟩) (norm_nonneg _)
    · rw [h0 K hK]; simp

/-- **One partial wave of a packet holds the same number of atoms at all times.** -/
theorem lintegral_waveAt (l : ℕ) {A : Space3 → ℂ} (hA : Integrable A) (h0 : ∀ K ∉ shell k₁ k₂, A K = 0) (c t s : ℝ) :
    ∫⁻ r in Ioi L.core, ‖L.waveAt l A c t r‖ₑ ^ 2 = ∫⁻ r in Ioi L.core, ‖L.waveAt l A c s r‖ₑ ^ 2 := by
  have cov : AECover (volume.restrict (Ioi L.core)) atTop fun ρ : ℝ => Iic ρ := aecover_Iic tendsto_id
  have lim : ∀ t, Tendsto (fun ρ => ENNReal.ofReal (∫ r in L.core..ρ, ‖L.waveAt l A c t r‖ ^ 2)) atTop
      (𝓝 (∫⁻ r in Ioi L.core, ‖L.waveAt l A c t r‖ₑ ^ 2)) := fun t => by
    obtain ⟨hm, hb⟩ := waveAt_facts (L := L) l hA h0 c t
    refine (cov.lintegral_tendsto_of_countably_generated (hm.eNorm.pow_const 2)).congr' ?_
    filter_upwards [eventually_gt_atTop L.core] with ρ hρ
    obtain ⟨C, hC⟩ := hb ρ hρ
    have hs : Ioc L.core ρ ⊆ Ioi L.core := fun x hx => hx.1
    have hi : IntegrableOn (fun r => ‖L.waveAt l A c t r‖ ^ 2) (Ioc L.core ρ) := by
      refine Integrable.of_bound ((hm.mono_set hs).norm.pow 2) (C ^ 2) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hC r hr) 2
    rw [Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioi_inter_Iic, intervalIntegral.integral_of_le hρ.le,
      ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun r => sq_nonneg _)]
    refine lintegral_congr fun r => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have le : ∀ t s, ∫⁻ r in Ioi L.core, ‖L.waveAt l A c t r‖ₑ ^ 2 ≤ ∫⁻ r in Ioi L.core, ‖L.waveAt l A c s r‖ₑ ^ 2 := fun t s => by
    have h1 := (ENNReal.tendsto_ofReal (tendsto_waveAt_sub hR hD hk₁ hk₂ l hA h0 c t s))
    have h2 := (lim s).add h1
    rw [ENNReal.ofReal_zero, add_zero] at h2
    refine le_of_tendsto_of_tendsto (lim t) h2 (Eventually.of_forall fun ρ => ?_)
    refine le_trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) ENNReal.ofReal_add_le
    ring
  exact le_antisymm (le t s) (le s t)

end LongTail

end PhyslibColdAtoms.Scattering
