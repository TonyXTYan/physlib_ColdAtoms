/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.Coupling

/-!
# Dyson's lemma along one ray

## Overview

Two atoms repel each other by a potential that may be very strong, or a hard core. A wave `f` along a
ray from the other atom pays for the repulsion in one of two ways: it is large where the potential is,
or it bends away and has kinetic energy. This file proves that the price is at least `a |f(R)|²`, with
the scattering length `a`, for **every** wave and at every distance `R` beyond the range:

  `a |f(R)|² ≤ ∫₀ᴿ r² (|f'|² + U |f|²) dr`,  `U = mV/ħ²`.

The zero-energy wave of the pair reaches this bound as `R → ∞`.

## Key results

* `IsRadialWave.integral_mul_slope` : integration by parts against the slope of the zero-energy wave.
* `ShortRange.dyson_ray` : the inequality above.

## References

* F. J. Dyson, Phys. Rev. 106, 20 (1957), lemma 1.
* E. H. Lieb, J. Yngvason, Phys. Rev. Lett. 80, 2504 (1998), lemma 1.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open scoped Topology Interval

/-- A function with a continuous derivative on an interval is absolutely continuous there. -/
lemma absolutelyContinuousOnInterval_of_hasDerivAt {A A' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hA : ∀ r ∈ Icc a b, HasDerivAt A (A' r) r) (hA' : ContinuousOn A' (Icc a b)) :
    AbsolutelyContinuousOnInterval A a b := by
  have hi : IntervalIntegrable A' volume a b := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le hab]
  have h1 := hi.absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc
  have h2 : AbsolutelyContinuousOnInterval (fun _ : ℝ => A a) a b :=
    ((LipschitzWith.const (A a)).lipschitzOnWith (s := uIcc a b)).absolutelyContinuousOnInterval
  refine (h2.add h1).congr fun r hr => ?_
  rw [uIcc_of_le hab] at hr
  have h3 : ∫ s in a..r, A' s = A r - A a := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => hA s ?_) ?_
    · rw [uIcc_of_le hr.1] at hs
      exact ⟨hs.1, hs.2.trans hr.2⟩
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hr.1]
      exact hA'.mono (Icc_subset_Icc_right hr.2)
  simp [h3]

/-- Integration by parts against the slope of a radial wave, whose own derivative `W u` may jump. -/
theorem IsRadialWave.integral_mul_slope {W u p : ℝ → ℝ} {M : ℝ} (h : IsRadialWave W u p)
    (hW : BoundedBy W M) {A A' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hA : ∀ r ∈ Icc a b, HasDerivAt A (A' r) r) (hA' : ContinuousOn A' (Icc a b)) :
    ∫ s in a..b, (A s * (W s * u s) + A' s * p s) = A b * p b - A a * p a := by
  have hi := hW.intervalIntegrable_mul h.continuous a b
  have hp : p = fun r => p a + ∫ s in a..r, W s * u s := funext (h.slope_eq a)
  have ac1 := absolutelyContinuousOnInterval_of_hasDerivAt hab hA hA'
  have ac2 : AbsolutelyContinuousOnInterval p a b := by
    have h1 := hi.absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc
    have h2 : AbsolutelyContinuousOnInterval (fun _ : ℝ => p a) a b :=
      ((LipschitzWith.const (p a)).lipschitzOnWith (s := uIcc a b)).absolutelyContinuousOnInterval
    rw [hp]
    exact h2.add h1
  rw [← ac1.integral_deriv_mul_eq_sub ac2]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hi.ae_hasDerivAt_integral] with s hs hs'
  have h1 := (hs (uIoc_subset_uIcc hs') a left_mem_uIcc).const_add (p a)
  rw [← hp] at h1
  rw [h1.deriv, (hA s (uIcc_of_le hab ▸ uIoc_subset_uIcc hs')).deriv]
  ring

namespace ShortRange

/-- The derivative of `|f|²` along the ray. -/
private lemma hasDerivAt_normSq {f : ℝ → ℂ} {z : ℂ} {r : ℝ} (h : HasDerivAt f z r) :
    HasDerivAt (fun s => ‖f s‖ ^ 2) (2 * inner ℝ (f r) z) r := h.norm_sq

variable (S : ShortRange) (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r)
include hU

/-- Outside the core the zero-energy wave of a repulsive potential is positive. -/
lemma u_pos {r : ℝ} (hr : S.core < r) : 0 < S.u 0 r :=
  (sub_pos.2 hr).trans_le (S.le_u hU hr.le)

/-- `r u'(r) ≥ u(r)`: the pair wave `u/r` grows with the distance. -/
lemma u_le_mul_p {r : ℝ} (hr : S.core ≤ r) : S.u 0 r ≤ r * S.p 0 r := by
  have h := (S.isRadialWave 0).integral_id_mul (S.coeff_boundedBy 0) S.core r
  simp only [coeff_zero, u_core, p_core] at h
  have h1 : 0 ≤ ∫ s in S.core..r, s * (S.U s * S.u 0 s) :=
    intervalIntegral.integral_nonneg hr fun s hs => mul_nonneg (S.core_nonneg.trans hs.1)
      (mul_nonneg (hU s hs.1) ((sub_nonneg.2 hs.1).trans (S.le_u hU hs.1)))
  linarith [S.core_nonneg]

/-- **Dyson's lemma between two radii**, with the term that is left at the inner one. -/
theorem dyson_between {f f' : ℝ → ℂ} (hf : ∀ r, HasDerivAt f (f' r) r) (hf' : Continuous f')
    {c R : ℝ} (hc : S.core < c) (hcR : c ≤ R) (hR : S.range ≤ R) :
    S.scatteringLength * ‖f R‖ ^ 2 ≤
      (∫ r in c..R, r ^ 2 * (‖f' r‖ ^ 2 + S.U r * ‖f r‖ ^ 2)) +
        c * (c * S.p 0 c - S.u 0 c) / S.u 0 c * ‖f c‖ ^ 2 := by
  have hcf : Continuous f := continuous_iff_continuousAt.2 fun r => (hf r).continuousAt
  have hcu := (S.isRadialWave 0).continuous
  have hcp := (S.isRadialWave 0).continuous_slope (S.coeff_boundedBy 0)
  have hpos : ∀ r ∈ Icc c R, 0 < S.u 0 r := fun r hr => S.u_pos hU (hc.trans_le hr.1)
  obtain ⟨k, hk, hkc⟩ : ∃ k : ℝ → ℝ, (∀ r, k r = inner ℝ (f r) (f' r)) ∧ Continuous k :=
    ⟨_, fun _ => rfl, hcf.inner hf'⟩
  have hd : ∀ r, HasDerivAt (fun s => ‖f s‖ ^ 2) (2 * k r) r := fun r => by
    rw [hk]; exact hasDerivAt_normSq (hf r)
  have hw := S.isRadialWave 0
  obtain ⟨u, hu0⟩ : ∃ u, u = S.u 0 := ⟨_, rfl⟩
  obtain ⟨p, hp0⟩ : ∃ p, p = S.p 0 := ⟨_, rfl⟩
  rw [← hu0, ← hp0] at hw
  rw [← hu0] at hcu hpos ⊢
  rw [← hp0] at hcp ⊢
  set A : ℝ → ℝ := fun r => r ^ 2 * ‖f r‖ ^ 2 / u r
  set A' : ℝ → ℝ := fun r => ((2 * r * ‖f r‖ ^ 2 + r ^ 2 * (2 * k r)) * u r -
    r ^ 2 * ‖f r‖ ^ 2 * p r) / u r ^ 2
  have hA : ∀ r ∈ Icc c R, HasDerivAt A (A' r) r := fun r hr => by
    have h1 := (((hasDerivAt_pow 2 r).mul (hd r)).div
      (hw.hasDerivAt r) (hpos r hr).ne')
    refine h1.congr_deriv ?_
    simp only [A', Pi.mul_apply]
    norm_num
  have hA' : ContinuousOn A' (Icc c R) := by
    have n1 : Continuous fun r => (2 * r * ‖f r‖ ^ 2 + r ^ 2 * (2 * k r)) * u r -
        r ^ 2 * ‖f r‖ ^ 2 * p r := by fun_prop
    have n2 : Continuous fun r => u r ^ 2 := by fun_prop
    exact n1.continuousOn.div n2.continuousOn fun r hr => pow_ne_zero 2 (hpos r hr).ne'
  have h1 := hw.integral_mul_slope (S.coeff_boundedBy 0) hcR hA hA'
  -- the other part, `r |f|²`
  have hB : ∀ r, HasDerivAt (fun r => r * ‖f r‖ ^ 2) (‖f r‖ ^ 2 + r * (2 * k r)) r :=
    fun r => ((hasDerivAt_id r).mul (hd r)).congr_deriv (by simp)
  have hBc : Continuous fun r => ‖f r‖ ^ 2 + r * (2 * k r) := by fun_prop
  have h2 : ∫ r in c..R, (‖f r‖ ^ 2 + r * (2 * k r)) =
      R * ‖f R‖ ^ 2 - c * ‖f c‖ ^ 2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hB r) (hBc.intervalIntegrable _ _)
  -- integrability
  have i1 : IntervalIntegrable (fun s => A s * (S.coeff 0 s * u s) + A' s * p s) volume c R := by
    refine IntervalIntegrable.add ?_ ?_
    · have h3 := (S.coeff_boundedBy 0).intervalIntegrable_mul
        (f := fun s => s ^ 2 * ‖f s‖ ^ 2) (by fun_prop) c R
      refine h3.congr fun s hs => ?_
      rw [uIoc_of_le hcR] at hs
      have := (hpos s (Ioc_subset_Icc_self hs)).ne'
      simp only [A]
      field_simp
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hcR]
      exact hA'.mul hcp.continuousOn
  have i2 : IntervalIntegrable (fun r => r ^ 2 * (‖f' r‖ ^ 2 + S.U r * ‖f r‖ ^ 2)) volume c R := by
    have h3 := S.boundedBy.intervalIntegrable_mul (f := fun s => s ^ 2 * ‖f s‖ ^ 2) (by fun_prop) c R
    have h4 : Continuous fun r => r ^ 2 * ‖f' r‖ ^ 2 := by fun_prop
    refine ((h4.intervalIntegrable c R).add h3).congr fun s _ => ?_
    ring
  -- the integrand, point by point
  have h3 : (∫ s in c..R, (A s * (S.coeff 0 s * u s) + A' s * p s)) -
      ∫ r in c..R, (‖f r‖ ^ 2 + r * (2 * k r)) ≤
      ∫ r in c..R, r ^ 2 * (‖f' r‖ ^ 2 + S.U r * ‖f r‖ ^ 2) := by
    rw [← intervalIntegral.integral_sub i1 (hBc.intervalIntegrable _ _)]
    refine intervalIntegral.integral_mono_on hcR (i1.sub (hBc.intervalIntegrable _ _)) i2
      fun r hr => ?_
    have hu := (hpos r hr).ne'
    set t := r * p r / u r - 1 with ht
    have e : A r * (S.coeff 0 r * u r) + A' r * p r -
        (‖f r‖ ^ 2 + r * (2 * k r)) =
        r ^ 2 * (S.U r * ‖f r‖ ^ 2) - t ^ 2 * ‖f r‖ ^ 2 + 2 * (t * r * k r) := by
      simp only [A, A', ht, S.coeff_zero]
      field_simp
      ring
    rw [e]
    have h4 : t * r * k r ≤ |t| * |r| * (‖f r‖ * ‖f' r‖) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul]
      rw [hk]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
    have h5 := sq_nonneg (|t| * ‖f r‖ - |r| * ‖f' r‖)
    have h6 : (|t| * ‖f r‖ - |r| * ‖f' r‖) ^ 2 = t ^ 2 * ‖f r‖ ^ 2 + r ^ 2 * ‖f' r‖ ^ 2 -
        2 * (|t| * |r| * (‖f r‖ * ‖f' r‖)) := by
      rw [← sq_abs t, ← sq_abs r]; ring
    linarith
  rw [h1, h2] at h3
  -- the value at the outer radius
  have hcore : S.core < R := hc.trans_le hcR
  have hp := S.p_ne_zero hU
  have hpp : 0 < S.p 0 S.range := zero_lt_one.trans_le (S.one_le_p hU S.core_le)
  have hR0 : 0 < R := S.core_nonneg.trans_lt hcore
  have hu : u R = S.p 0 S.range * (R - S.scatteringLength) := by
    rw [hu0]; exact S.u_zero_eq hp hR
  have hpR : p R = S.p 0 S.range := by
    rw [hp0]; exact (S.u_zero_outside hR).2
  have huR := hpos R (right_mem_Icc.2 hcR)
  have ha : 0 < R - S.scatteringLength := by
    rw [hu] at huR
    exact (mul_pos_iff_of_pos_left hpp).1 huR
  have ha0 : 0 ≤ S.scatteringLength := S.core_nonneg.trans (S.core_le_scatteringLength hU)
  have h7 : A R * p R - R * ‖f R‖ ^ 2 =
      R * S.scatteringLength / (R - S.scatteringLength) * ‖f R‖ ^ 2 := by
    simp only [A, hu, hpR]
    field_simp
    ring
  have h8 : S.scatteringLength ≤ R * S.scatteringLength / (R - S.scatteringLength) := by
    rw [le_div_iff₀ ha]
    nlinarith
  have h9 := mul_le_mul_of_nonneg_right h8 (sq_nonneg ‖f R‖)
  have huc := (hpos c (left_mem_Icc.2 hcR)).ne'
  have h10 : A c * p c - c * ‖f c‖ ^ 2 = c * (c * p c - u c) / u c * ‖f c‖ ^ 2 := by
    simp only [A]
    field_simp
  linarith

/-- **Dyson's lemma along a ray.** For a repulsive potential, with or without a hard core, every wave
`f` that vanishes in the core has `a |f(R)|² ≤ ∫₀ᴿ r² (|f'|² + U |f|²) dr` at each `R` beyond the
range. -/
theorem dyson_ray {f f' : ℝ → ℂ} (hf : ∀ r, HasDerivAt f (f' r) r) (hf' : Continuous f')
    (hfc : ∀ r, 0 ≤ r → r < S.core → f r = 0) {R : ℝ} (hR : S.range ≤ R) (hcR : S.core < R) :
    S.scatteringLength * ‖f R‖ ^ 2 ≤
      ∫ r in (0 : ℝ)..R, r ^ 2 * (‖f' r‖ ^ 2 + S.U r * ‖f r‖ ^ 2) := by
  have hcf : Continuous f := continuous_iff_continuousAt.2 fun r => (hf r).continuousAt
  have hR0 : 0 < R := S.core_nonneg.trans_lt hcR
  have i2 : ∀ a b, IntervalIntegrable (fun r => r ^ 2 * (‖f' r‖ ^ 2 + S.U r * ‖f r‖ ^ 2))
      volume a b := fun a b => by
    have h3 := S.boundedBy.intervalIntegrable_mul (f := fun s => s ^ 2 * ‖f s‖ ^ 2) (by fun_prop) a b
    have h4 : Continuous fun r => r ^ 2 * ‖f' r‖ ^ 2 := by fun_prop
    refine ((h4.intervalIntegrable a b).add h3).congr fun s _ => ?_
    ring
  have hp1 : ∀ c, S.core ≤ c → c ≤ R → 0 ≤ S.p 0 c ∧ S.p 0 c ≤ S.p 0 R := fun c h1 h2 =>
    ⟨zero_le_one.trans (S.one_le_p hU h1), S.p_mono hU h1 h2⟩
  have hpR := (hp1 R hcR.le le_rfl).1
  -- the term at the inner radius is small
  obtain ⟨K, hK0, hK⟩ : ∃ K, 0 ≤ K ∧ ∀ c, S.core < c → c ≤ R →
      c * (c * S.p 0 c - S.u 0 c) / S.u 0 c * ‖f c‖ ^ 2 ≤ K * (c - S.core) := by
    rcases S.core_nonneg.eq_or_lt with h0 | h0
    · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcf.continuousOn (s := Icc 0 R))
      have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hR0.le⟩)
      refine ⟨S.p 0 R * M ^ 2, by positivity, fun c hc hc2 => ?_⟩
      have hu := S.u_pos hU hc
      have h1 := S.le_u hU hc.le
      have h2 := S.u_le_mul_p hU hc.le
      rw [← h0] at h1 hc ⊢
      rw [sub_zero] at h1 ⊢
      have h3 : c * (c * S.p 0 c - S.u 0 c) / S.u 0 c ≤ c * S.p 0 R := by
        rw [div_le_iff₀ hu]
        have h4 := (hp1 c (h0 ▸ hc.le) hc2).2
        have h5 : c * S.p 0 c - S.u 0 c ≤ c * S.p 0 R := by nlinarith
        calc c * (c * S.p 0 c - S.u 0 c) ≤ S.u 0 c * (c * S.p 0 R) :=
              mul_le_mul h1 h5 (by linarith) hu.le
          _ = _ := by ring
      have h4 := pow_le_pow_left₀ (norm_nonneg _) (hM c ⟨hc.le, hc2⟩) 2
      calc _ ≤ c * S.p 0 R * M ^ 2 := mul_le_mul h3 h4 (by positivity) (by positivity)
        _ = _ := by ring
    · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf'.continuousOn (s := Icc 0 R))
      have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hR0.le⟩)
      have hfcore : f S.core = 0 := by
        have h1 : Tendsto f (𝓝[<] S.core) (𝓝 (f S.core)) := hcf.continuousAt.mono_left nhdsWithin_le_nhds
        have h2 : Tendsto f (𝓝[<] S.core) (𝓝 0) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Ioo_mem_nhdsLT h0] with r hr using (hfc r hr.1.le hr.2).symm
        exact tendsto_nhds_unique h1 h2
      refine ⟨R ^ 2 * S.p 0 R * M ^ 2, by positivity, fun c hc hc2 => ?_⟩
      have hu := S.u_pos hU hc
      have h1 := S.le_u hU hc.le
      have h2 := S.u_le_mul_p hU hc.le
      have hc0 : 0 < c := h0.trans hc
      have h3 : ‖f c‖ ≤ M * (c - S.core) := by
        have h4 := norm_image_sub_le_of_norm_deriv_le_segment' (f := f) (f' := f') (a := S.core)
          (b := c) (C := M) (fun x _ => (hf x).hasDerivWithinAt)
          (fun x hx => hM x ⟨h0.le.trans hx.1, hx.2.le.trans hc2⟩) c (right_mem_Icc.2 hc.le)
        rwa [hfcore, sub_zero] at h4
      have h4 := (hp1 c hc.le hc2).2
      have h5 : c * (c * S.p 0 c - S.u 0 c) ≤ R ^ 2 * S.p 0 R := by
        have h6 : c * S.p 0 c - S.u 0 c ≤ R * S.p 0 R := by
          have := mul_le_mul hc2 h4 (hp1 c hc.le hc2).1 hR0.le
          linarith
        calc c * (c * S.p 0 c - S.u 0 c) ≤ R * (R * S.p 0 R) :=
              mul_le_mul hc2 h6 (by linarith) hR0.le
          _ = _ := by ring
      have hd : 0 < c - S.core := sub_pos.2 hc
      calc _ ≤ R ^ 2 * S.p 0 R / (c - S.core) * (M * (c - S.core)) ^ 2 := by
            refine mul_le_mul ?_ (pow_le_pow_left₀ (norm_nonneg _) h3 2) (by positivity) (by positivity)
            exact div_le_div₀ (by positivity) h5 hd h1
        _ = _ := by field_simp
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨c, hc, hc2, hc3⟩ : ∃ c, S.core < c ∧ c ≤ R ∧ K * (c - S.core) ≤ ε := by
    refine ⟨min R (S.core + ε / (K + 1)), lt_min hcR (by linarith [div_pos hε (by linarith : 0 < K + 1)]),
      min_le_left _ _, ?_⟩
    have h1 : min R (S.core + ε / (K + 1)) - S.core ≤ ε / (K + 1) := by
      linarith [min_le_right R (S.core + ε / (K + 1))]
    calc K * (min R (S.core + ε / (K + 1)) - S.core) ≤ (K + 1) * (ε / (K + 1)) :=
          mul_le_mul (by linarith) h1 (sub_nonneg.2 (le_min hcR.le (by
            linarith [div_pos hε (by linarith : 0 < K + 1)]))) (by linarith)
      _ = ε := by field_simp
  have hc0 : 0 ≤ c := S.core_nonneg.trans hc.le
  refine (S.dyson_between hU hf hf' hc hc2 hR).trans (add_le_add ?_ ((hK c hc hc2).trans hc3))
  rw [← intervalIntegral.integral_add_adjacent_intervals (i2 0 c) (i2 c R)]
  have h1 : 0 ≤ ∫ r in (0 : ℝ)..c, r ^ 2 * (‖f' r‖ ^ 2 + S.U r * ‖f r‖ ^ 2) := by
    refine intervalIntegral.integral_nonneg hc0 fun r hr => mul_nonneg (sq_nonneg r) ?_
    rcases lt_or_ge r S.core with h2 | h2
    · simp [hfc r hr.1 h2]
    · exact add_nonneg (sq_nonneg _) (mul_nonneg (hU r h2) (sq_nonneg _))
  linarith

end ShortRange

end PhyslibColdAtoms.Scattering
