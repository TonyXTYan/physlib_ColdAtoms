/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.PartialWaves

/-!
# When the higher waves grow at the edge

## Overview

`PartialWaves` bounds every wave that grows at the edge of the potential. Here this condition is
reduced to **one wave at zero energy**, by Sturm's comparison: of two waves, the one with the larger
`l(l+1)/r² + U - k²` bends more strongly away from the axis. So as long as the lower wave has no
zero, the higher one has none either, and it grows faster.

The centrifugal term `l(l+1)/r²` of a higher wave outweighs the energy `k²` for `kr ≤ 1`, so the
s-wave at zero energy decides about every `l ≥ 1`. For it the condition is `0 ≤ a < R`, a statement
on the scattering length alone.

## Key results

* `RadialFrom.compare` : Sturm's comparison for measurable potentials, from a core or the origin.
* `ShortRange.growsAtEdge_of_scatteringLength` : **if the zero-energy s-wave has no zero up to the
  range and `0 ≤ a < R`, every wave with `l ≥ 1` grows at the edge** for `kR ≤ 1`.
* `ShortRange.growsAtEdge_of_scatteringVolume` : for a negative scattering length: if the
  zero-energy p-wave has no zero up to the range and `-R³/6 ≤ V_p < R³/3`, every `l ≥ 2` does.
* `ShortRange.growsAtEdge_of_nonneg`, `hardSphere_growsAtEdge` : always for a repulsive potential.

## Hypotheses

The first criterion asks for a zero-energy s-wave without a zero and for `0 ≤ a < R`, so it does not
cover a negative or a large scattering length. `ShortRange.growsAtEdge_of_wave` starts the comparison
at any `l` and any energy at which the wave has no zero, for example at the p-wave. For waves that do
have zeros the bounds of `PartialWaves` still hold, but each has to be checked at the edge.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open scoped Topology Interval

/-! ## A. Sturm's comparison -/

/-- A function with a continuous slope is absolutely continuous. -/
lemma absolutelyContinuous_of_hasDerivAt {f f' : ℝ → ℝ} {a b : ℝ}
    (h : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x) (hc : ContinuousOn f' (uIcc a b)) :
    AbsolutelyContinuousOnInterval f a b := by
  obtain ⟨K, hK⟩ := isCompact_uIcc.exists_bound_of_continuousOn hc
  refine ((convex_uIcc a b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le (C := K.toNNReal)
    (fun x hx => (h x hx).hasDerivWithinAt) fun x hx => ?_).absolutelyContinuousOnInterval
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  exact (hK x hx).trans (Real.le_coe_toNNReal K)

/-- A wave `u'' = W u` on `(c, R]` that starts at `c` with the value zero, is positive at first and
has a slope that stays finite there. `W` need not be bounded at `c`. -/
structure RadialFrom (W u p : ℝ → ℝ) (c R : ℝ) : Prop where
  hasDerivAt : ∀ r ∈ Ioc c R, HasDerivAt u (p r) r
  ac : ∀ a ∈ Ioc c R, AbsolutelyContinuousOnInterval p a R
  eq : ∀ᵐ r, r ∈ Ioc c R → HasDerivAt p (W r * u r) r
  start : Tendsto u (𝓝[>] c) (𝓝 0)
  slope : ∃ P, Tendsto p (𝓝[>] c) (𝓝 P)
  pos : ∀ᶠ r in 𝓝[>] c, 0 < u r

namespace RadialFrom

variable {W₁ W₂ u₁ p₁ u₂ p₂ : ℝ → ℝ} {c R : ℝ}

lemma continuousOn (h : RadialFrom W₁ u₁ p₁ c R) : ContinuousOn u₁ (Ioc c R) := fun r hr =>
  (h.hasDerivAt r hr).continuousAt.continuousWithinAt

/-- The combination `u₁u₂' - u₂u₁'` grows where `(W₂ - W₁)u₁u₂ ≥ 0`. -/
lemma wronskian_mono (h₁ : RadialFrom W₁ u₁ p₁ c R) (h₂ : RadialFrom W₂ u₂ p₂ c R) {a b : ℝ}
    (ha : a ∈ Ioc c R) (hab : a ≤ b) (hb : b ≤ R)
    (hW : ∀ r ∈ Ioo a b, 0 ≤ (W₂ r - W₁ r) * (u₁ r * u₂ r)) :
    u₁ a * p₂ a - u₂ a * p₁ a ≤ u₁ b * p₂ b - u₂ b * p₁ b := by
  have hs : uIcc a b ⊆ Ioc c R := by
    rw [uIcc_of_le hab]; exact fun x hx => ⟨ha.1.trans_le hx.1, hx.2.trans hb⟩
  have hsub : uIcc a b ⊆ uIcc a R := by
    rw [uIcc_of_le hab, uIcc_of_le (hab.trans hb)]; exact Icc_subset_Icc_right hb
  have c1 := (h₁.ac a ha).mono hsub
  have c2 := (h₂.ac a ha).mono hsub
  have a1 := absolutelyContinuous_of_hasDerivAt (fun x hx => h₁.hasDerivAt x (hs hx))
    c1.continuousOn
  have a2 := absolutelyContinuous_of_hasDerivAt (fun x hx => h₂.hasDerivAt x (hs hx))
    c2.continuousOn
  have h3 := ((a1.mul c2).sub (a2.mul c1)).integral_deriv_eq_sub
  have h4 : 0 ≤ ∫ x in a..b, deriv (u₁ * p₂ - u₂ * p₁) x := by
    refine intervalIntegral.integral_nonneg_of_ae_restrict hab ?_
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    have ne1 : ∀ᵐ x : ℝ, x ≠ a := by simp [ae_iff]
    have ne2 : ∀ᵐ x : ℝ, x ≠ b := by simp [ae_iff]
    filter_upwards [h₁.eq, h₂.eq, ne1, ne2] with x e1 e2 n1 n2 hx
    have hx' := hs (by rwa [uIcc_of_le hab] : x ∈ uIcc a b)
    have h5 := ((h₁.hasDerivAt x hx').mul (e2 hx')).sub ((h₂.hasDerivAt x hx').mul (e1 hx'))
    rw [h5.deriv]
    have h6 := hW x ⟨hx.1.lt_of_ne' n1, hx.2.lt_of_ne n2⟩
    simp only [Pi.zero_apply]
    linarith
  rw [h3] at h4
  simp only [Pi.sub_apply, Pi.mul_apply] at h4
  linarith

/-- It is zero at the start. -/
lemma tendsto_wronskian (h₁ : RadialFrom W₁ u₁ p₁ c R) (h₂ : RadialFrom W₂ u₂ p₂ c R) :
    Tendsto (fun r => u₁ r * p₂ r - u₂ r * p₁ r) (𝓝[>] c) (𝓝 0) := by
  obtain ⟨P₁, hP₁⟩ := h₁.slope
  obtain ⟨P₂, hP₂⟩ := h₂.slope
  simpa using (h₁.start.mul hP₂).sub (h₂.start.mul hP₁)

/-- If the combination grows on all of `(c, b]` it is not negative at `b`. -/
lemma wronskian_nonneg (h₁ : RadialFrom W₁ u₁ p₁ c R) (h₂ : RadialFrom W₂ u₂ p₂ c R) {b : ℝ}
    (hb : b ∈ Ioc c R) (hW : ∀ r ∈ Ioo c b, 0 ≤ (W₂ r - W₁ r) * (u₁ r * u₂ r)) :
    0 ≤ u₁ b * p₂ b - u₂ b * p₁ b := by
  refine le_of_tendsto (h₁.tendsto_wronskian h₂) ?_
  filter_upwards [Ioo_mem_nhdsGT hb.1] with a ha
  exact h₁.wronskian_mono h₂ ⟨ha.1, ha.2.le.trans hb.2⟩ ha.2.le hb.2 fun r hr =>
    hW r ⟨ha.1.trans hr.1, hr.2⟩

/-- **Sturm's comparison.** If `W₁ ≤ W₂` and the first wave has no zero in `(c, R]`, the second one
has none either, and its slope is larger relative to its value. -/
theorem compare (h₁ : RadialFrom W₁ u₁ p₁ c R) (h₂ : RadialFrom W₂ u₂ p₂ c R)
    (hW : ∀ r ∈ Ioc c R, W₁ r ≤ W₂ r) (hu : ∀ r ∈ Ioc c R, 0 < u₁ r) :
    ∀ r ∈ Ioc c R, 0 < u₂ r ∧ u₂ r * p₁ r ≤ u₁ r * p₂ r := by
  have hpos : ∀ r ∈ Ioc c R, 0 < u₂ r := by
    by_contra hcon
    push Not at hcon
    obtain ⟨r₀, hr₀, h0⟩ := hcon
    obtain ⟨s, hs, hs'⟩ : ∃ s ∈ Ioo c r₀, ∀ r ∈ Ioc c s, 0 < u₂ r := by
      obtain ⟨y, hy, hy'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hr₀.1).1 h₂.pos
      have hm : c < min y r₀ := lt_min hy hr₀.1
      refine ⟨(c + min y r₀) / 2, ⟨by linarith, by linarith [min_le_right y r₀]⟩, fun r hr => ?_⟩
      exact hy' ⟨hr.1, by linarith [hr.2, min_le_left y r₀]⟩
    -- the first zero
    have hcont : ContinuousOn u₂ (Icc s r₀) := h₂.continuousOn.mono fun x hx =>
      ⟨hs.1.trans_le hx.1, hx.2.trans hr₀.2⟩
    have hK : IsCompact (Icc s r₀ ∩ u₂ ⁻¹' Iic 0) :=
      isCompact_Icc.of_isClosed_subset
        (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
    obtain ⟨z, ⟨hz, hz0⟩, hmin⟩ := hK.exists_isLeast ⟨r₀, right_mem_Icc.2 hs.2.le, h0⟩
    have hz0 : u₂ z ≤ 0 := hz0
    have hsz : s < z := by
      refine hz.1.lt_of_ne fun e => ?_
      have := hs' s ⟨hs.1, le_rfl⟩
      rw [e] at this
      linarith
    have hzR : z ∈ Ioc c R := ⟨hs.1.trans hsz, hz.2.trans hr₀.2⟩
    have hbefore : ∀ r ∈ Ioo c z, 0 < u₂ r := fun r hr => by
      rcases le_total r s with h | h
      · exact hs' r ⟨hr.1, h⟩
      · by_contra hneg
        exact absurd (hmin ⟨⟨h, hr.2.le.trans hz.2⟩, not_lt.1 hneg⟩) (not_le.2 hr.2)
    -- up to there `u₂/u₁` grows
    have hm : MonotoneOn (fun r => u₂ r / u₁ r) (Icc s z) := by
      have hsub : ∀ r ∈ Icc s z, r ∈ Ioc c R := fun r hr =>
        ⟨hs.1.trans_le hr.1, hr.2.trans hzR.2⟩
      have hd : ∀ r ∈ Icc s z, HasDerivAt (fun r => u₂ r / u₁ r)
          ((p₂ r * u₁ r - u₂ r * p₁ r) / u₁ r ^ 2) r := fun r hr =>
        (h₂.hasDerivAt r (hsub r hr)).div (h₁.hasDerivAt r (hsub r hr)) (hu r (hsub r hr)).ne'
      refine monotoneOn_of_deriv_nonneg (convex_Icc s z)
        (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
        (fun r hr => (hd r (interior_subset hr)).differentiableAt.differentiableWithinAt)
        fun r hr => ?_
      rw [(hd r (interior_subset hr)).deriv]
      rw [interior_Icc] at hr
      have hrR := hsub r ⟨hr.1.le, hr.2.le⟩
      have h3 := h₁.wronskian_nonneg h₂ hrR fun x hx =>
        mul_nonneg (sub_nonneg.2 (hW x ⟨hx.1, hx.2.le.trans hrR.2⟩))
          (mul_nonneg (hu x ⟨hx.1, hx.2.le.trans hrR.2⟩).le
            (hbefore x ⟨hx.1, hx.2.trans hr.2⟩).le)
      exact div_nonneg (by linarith) (sq_nonneg _)
    have h4 := hm (left_mem_Icc.2 hsz.le) (right_mem_Icc.2 hsz.le) hsz.le
    have h5 : 0 < u₂ s / u₁ s :=
      div_pos (hs' s ⟨hs.1, le_rfl⟩) (hu s ⟨hs.1, hsz.le.trans hzR.2⟩)
    have h6 : u₂ z / u₁ z ≤ 0 := div_nonpos_of_nonpos_of_nonneg hz0 (hu z hzR).le
    simp only at h4
    linarith
  refine fun r hr => ⟨hpos r hr, ?_⟩
  have := h₁.wronskian_nonneg h₂ hr fun x hx =>
    mul_nonneg (sub_nonneg.2 (hW x ⟨hx.1, hx.2.le.trans hr.2⟩))
      (mul_nonneg (hu x ⟨hx.1, hx.2.le.trans hr.2⟩).le (hpos x ⟨hx.1, hx.2.le.trans hr.2⟩).le)
  linarith

end RadialFrom

namespace ShortRange

variable (S : ShortRange)

/-! ## B. The waves of a short-range potential -/

/-- The s-wave `S.u` in this form. -/
lemma radialFrom_u (k : ℝ) : RadialFrom (S.coeff k) (S.u k) (S.p k) S.core S.range := by
  have hw := S.isRadialWave k
  have hW := S.coeff_boundedBy k
  have hp : S.p k = fun r => S.p k S.core + ∫ s in S.core..r, S.coeff k s * S.u k s :=
    funext (hw.slope_eq S.core)
  have hi := hW.intervalIntegrable_mul hw.continuous S.core S.range
  refine ⟨fun r _ => hw.hasDerivAt r, fun a ha => ?_, ?_, ?_, ⟨S.p k S.core, ?_⟩, ?_⟩
  · have h1 := hi.absolutelyContinuousOnInterval_intervalIntegral (c := S.core) left_mem_uIcc
    have h2 := absolutelyContinuous_of_hasDerivAt (a := S.core) (b := S.range)
      (fun x _ => hasDerivAt_const x (S.p k S.core)) continuousOn_const
    have h3 : AbsolutelyContinuousOnInterval (S.p k) S.core S.range := by
      rw [hp]; exact h2.add h1
    refine h3.mono ?_
    rw [uIcc_of_le ha.2, uIcc_of_le S.core_le]
    exact Icc_subset_Icc_left ha.1.le
  · filter_upwards [hi.ae_hasDerivAt_integral] with r hr hr'
    have hm : r ∈ uIcc S.core S.range := by
      rw [uIcc_of_le S.core_le]; exact ⟨hr'.1.le, hr'.2⟩
    have := (hr hm S.core left_mem_uIcc).const_add (S.p k S.core)
    rwa [← hp] at this
  · have := (hw.continuous.tendsto S.core).mono_left (nhdsWithin_le_nhds (s := Ioi S.core))
    rwa [S.u_core] at this
  · exact ((hw.continuous_slope hW).tendsto S.core).mono_left nhdsWithin_le_nhds
  · have h := hasDerivAt_iff_tendsto_slope.1 (hw.hasDerivAt S.core)
    rw [S.p_core] at h
    have h2 := (h.mono_left (nhdsWithin_mono _ (s := Ioi S.core)
      fun x (hx : S.core < x) => hx.ne')).eventually
      (lt_mem_nhds one_pos)
    filter_upwards [h2, self_mem_nhdsWithin] with r hr hr'
    have hr' : 0 < r - S.core := sub_pos.2 hr'
    rw [slope_def_field, S.u_core, sub_zero] at hr
    exact (div_pos_iff_of_pos_right hr').1 hr

lemma ac_flux (d : ℕ) (k : ℝ) :
    AbsolutelyContinuousOnInterval (S.flux d k) S.core S.range := by
  have hi := intervalIntegrable_gained (d := d) (S.coeff_boundedBy k) (S.continuous_regular d k)
    S.core S.range
  have h1 := hi.absolutelyContinuousOnInterval_intervalIntegral (c := S.core) left_mem_uIcc
  have h2 := absolutelyContinuous_of_hasDerivAt (a := S.core) (b := S.range)
    (fun x _ => hasDerivAt_const x S.slopeStart) continuousOn_const
  exact h2.add h1

lemma ac_inv_pow (n : ℕ) {a b : ℝ} (h : ∀ x ∈ uIcc a b, x ≠ 0) :
    AbsolutelyContinuousOnInterval (fun r : ℝ => (r ^ n)⁻¹) a b := by
  refine absolutelyContinuous_of_hasDerivAt (f' := fun x => -(n * x ^ (n - 1)) / (x ^ n) ^ 2)
    (fun x hx => (hasDerivAt_pow n x).inv (pow_ne_zero _ (h x hx))) ?_
  have c1 : Continuous fun x : ℝ => -(n * x ^ (n - 1)) := by fun_prop
  have c2 : Continuous fun x : ℝ => (x ^ n) ^ 2 := by fun_prop
  exact c1.continuousOn.div c2.continuousOn fun x hx => pow_ne_zero _ (pow_ne_zero _ (h x hx))

lemma ac_radialSlope (l : ℕ) (k : ℝ) {a : ℝ} (ha : a ∈ Ioc S.core S.range) :
    AbsolutelyContinuousOnInterval (S.radialSlope l k) a S.range := by
  have h0 := S.core_nonneg
  have hpos : ∀ x ∈ uIcc a S.range, S.core < x := fun x hx => by
    rw [uIcc_of_le ha.2] at hx; exact ha.1.trans_le hx.1
  have hne : ∀ x ∈ uIcc a S.range, x ≠ 0 := fun x hx => (h0.trans_lt (hpos x hx)).ne'
  have a1 : AbsolutelyContinuousOnInterval (fun r : ℝ => ((l : ℝ) + 1) * r ^ l) a S.range :=
    absolutelyContinuous_of_hasDerivAt
      (fun x _ => (hasDerivAt_pow l x).const_mul ((l : ℝ) + 1)) (by fun_prop)
  have a2 : AbsolutelyContinuousOnInterval (S.regular (2 * l + 2) k) a S.range :=
    absolutelyContinuous_of_hasDerivAt (fun x hx => S.hasDerivAt_regular (2 * l + 2) k (hpos x hx).le)
      ((S.continuous_flux (2 * l + 2) k).continuousOn.div (by fun_prop) fun x hx => pow_ne_zero _ (hne x hx))
  have a3 : AbsolutelyContinuousOnInterval (S.flux (2 * l + 2) k) a S.range := by
    have h3 := S.ac_flux (2 * l + 2) k
    refine h3.mono ?_
    rw [uIcc_of_le ha.2, uIcc_of_le S.core_le]
    exact Icc_subset_Icc_left ha.1.le
  have a4 := ac_inv_pow (l + 1) hne
  have e : S.radialSlope l k = (fun r : ℝ => ((l : ℝ) + 1) * r ^ l) * S.regular (2 * l + 2) k +
      S.flux (2 * l + 2) k * fun r : ℝ => (r ^ (l + 1))⁻¹ := by
    funext r
    simp only [radialSlope, Pi.add_apply, Pi.mul_apply, div_eq_mul_inv]
  rw [e]
  exact (a1.mul a2).add (a3.mul a4)

/-- The partial wave `l` in this form. -/
lemma radialFrom_radial (l : ℕ) (k : ℝ) : RadialFrom (fun r => l * (l + 1) / r ^ 2 + S.coeff k r)
    (S.radial l k) (S.radialSlope l k) S.core S.range := by
  have h0 := S.core_nonneg
  have hW := S.coeff_boundedBy k
  set d := 2 * l + 2 with hd
  have cv := S.continuous_regular d k
  have cF := S.continuous_flux d k
  have hF : S.flux d k = fun r => S.slopeStart +
    ∫ s in S.core..r, s ^ d * (S.coeff k s * S.regular d k s) := rfl
  have hi := intervalIntegrable_gained (d := d) hW cv S.core S.range
  refine ⟨fun r hr => S.hasDerivAt_radial l k (h0.trans_lt hr.1).ne' hr.1.le, fun a ha => ?_, ?_,
    ?_, ?_, ?_⟩
  · exact S.ac_radialSlope l k ha
  · filter_upwards [hi.ae_hasDerivAt_integral] with r hr hr'
    have hm : r ∈ uIcc S.core S.range := by
      rw [uIcc_of_le S.core_le]; exact ⟨hr'.1.le, hr'.2⟩
    have h1 := (hr hm S.core left_mem_uIcc).const_add S.slopeStart
    rw [← hF] at h1
    exact hasDerivWithinAt_univ.1 (S.hasDerivWithinAt_radialSlope_of l k (h0.trans_lt hr'.1).ne'
      hr'.1.le h1.hasDerivWithinAt)
  · have h1 := ((S.continuous_radial l k).tendsto S.core).mono_left
      (nhdsWithin_le_nhds (s := Ioi S.core))
    have h2 : S.radial l k S.core = 0 := by
      by_cases h : S.core = 0
      · rw [radial, h]; simp
      · rw [radial, S.regular_core _ k h, mul_zero]
    rwa [h2] at h1
  · by_cases h : S.core = 0
    · have cg := continuous_gainSlope (d := d) hW cv h0
      have c1 : Continuous fun r => (l + 1) * r ^ l * S.regular d k r +
          r ^ (l + 1) * gainSlope d (S.coeff k) (S.regular d k) S.core r := by fun_prop
      refine ⟨_, ((c1.tendsto S.core).mono_left nhdsWithin_le_nhds).congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hr0 : r ≠ 0 := (h0.trans_lt hr).ne'
      have e1 : S.flux d k r = gained d (S.coeff k) (S.regular d k) S.core r := by
        rw [flux, slopeStart, ite_eq_left h, zero_add]
      rw [radialSlope, gainSlope_of_ge _ _ (le_of_lt hr), ← hd, e1, hd,
        show 2 * l + 2 = (l + 1) + (l + 1) by ring, pow_add r (l + 1) (l + 1)]
      field_simp
    · exact ⟨_, (S.continuousAt_radialSlope l k h).tendsto.mono_left nhdsWithin_le_nhds⟩
  · have h1 : ∀ᶠ r in 𝓝[>] S.core, 0 < S.regular d k r := by
      by_cases h : S.core = 0
      · have h2 := (cv.tendsto S.core).mono_left (nhdsWithin_le_nhds (s := Ioi S.core))
        rw [h, S.regular_zero d k h] at h2
        rw [h]
        exact h2.eventually (lt_mem_nhds one_pos)
      · have h3 := hasDerivAt_iff_tendsto_slope.1 (S.hasDerivAt_regular d k le_rfl)
        rw [S.flux_core d k h] at h3
        have hc : 0 < 1 / S.core ^ d := by
          have := h0.lt_of_ne' h
          positivity
        have h2 := (h3.mono_left (nhdsWithin_mono _ (s := Ioi S.core)
          fun x (hx : S.core < x) => hx.ne')).eventually (lt_mem_nhds hc)
        filter_upwards [h2, self_mem_nhdsWithin] with r hr hr'
        have hr' : 0 < r - S.core := sub_pos.2 hr'
        rw [slope_def_field, S.regular_core d k h, sub_zero] at hr
        exact (div_pos_iff_of_pos_right hr').1 hr
    filter_upwards [h1, self_mem_nhdsWithin] with r hr hr'
    exact mul_pos (pow_pos (h0.trans_lt hr') _) hr

/-! ## C. Criteria -/

/-- **From any wave without a zero to a higher one.** Let `u₁'' = W₁ u₁` be positive on `(c, R]`
with `u₁(R) ≤ R u₁'(R)`. If `W₁ ≤ l(l+1)/r² + U - k²`, the wave `l` is positive too and grows at the
edge. -/
theorem growsAtEdge_of_compare {W₁ u₁ p₁ : ℝ → ℝ} (h₁ : RadialFrom W₁ u₁ p₁ S.core S.range)
    (hc : S.core < S.range) (hu : ∀ r ∈ Ioc S.core S.range, 0 < u₁ r)
    (he : u₁ S.range ≤ S.range * p₁ S.range) {l : ℕ} {k : ℝ}
    (hW : ∀ r ∈ Ioc S.core S.range, W₁ r ≤ l * (l + 1) / r ^ 2 + S.coeff k r) :
    (∀ r ∈ Ioc S.core S.range, 0 < S.radial l k r) ∧
      S.radial l k S.range ≤ S.range * S.radialSlope l k S.range := by
  have h := h₁.compare (S.radialFrom_radial l k) hW hu
  refine ⟨fun r hr => (h r hr).1, ?_⟩
  have hm : S.range ∈ Ioc S.core S.range := right_mem_Ioc.2 hc
  obtain ⟨h2, h3⟩ := h _ hm
  have h4 := hu _ hm
  have hR := S.core_nonneg.trans_lt hc
  have h5 := mul_le_mul_of_nonneg_left he h2.le
  have h6 := mul_le_mul_of_nonneg_left h3 hR.le
  have h7 : u₁ S.range * S.radial l k S.range ≤
      u₁ S.range * (S.range * S.radialSlope l k S.range) := by linarith
  exact le_of_mul_le_mul_left h7 h4

variable {S} in
lemma growsAtEdge_of_pos {l : ℕ} {k : ℝ} (h0 : 0 ≤ S.radial l k S.range)
    (h : S.radial l k S.range ≤ S.range * S.radialSlope l k S.range) : S.GrowsAtEdge l k := by
  rw [GrowsAtEdge, sq]
  exact mul_le_mul_of_nonneg_left h h0

/-- **From the wave `m` at wave number `k₀` to every `l ≥ m` at `k ≤ k₀`**: one energy and one
angular momentum are enough. -/
theorem growsAtEdge_of_wave (hc : S.core < S.range) {m l : ℕ} (hml : m ≤ l) {k₀ k : ℝ}
    (hk : k ^ 2 ≤ k₀ ^ 2) (hu : ∀ r ∈ Ioc S.core S.range, 0 < S.radial m k₀ r)
    (he : S.radial m k₀ S.range ≤ S.range * S.radialSlope m k₀ S.range) : S.GrowsAtEdge l k := by
  obtain ⟨h1, h2⟩ := S.growsAtEdge_of_compare (S.radialFrom_radial m k₀) hc hu he (l := l) (k := k)
    fun r hr => by
      have hr0 : 0 < r := S.core_nonneg.trans_lt hr.1
      have hl : (m : ℝ) ≤ l := by exact_mod_cast hml
      have : (m : ℝ) * (m + 1) / r ^ 2 ≤ l * (l + 1) / r ^ 2 := by gcongr
      simp only [coeff]
      linarith
  exact growsAtEdge_of_pos (h1 _ (right_mem_Ioc.2 hc)).le h2

/-- `k² ≤ n/r²` for `kr ≤ 1` and `n ≥ 1`. -/
private lemma sq_le_div {k r R n : ℝ} (hk : 0 ≤ k) (hr : 0 < r) (hrR : r ≤ R) (hkR : k * R ≤ 1)
    (hn : 1 ≤ n) : k ^ 2 ≤ n / r ^ 2 := by
  rw [le_div_iff₀ (by positivity), ← mul_pow]
  have h1 : k * r ≤ 1 := (mul_le_mul_of_nonneg_left hrR hk).trans hkR
  exact (pow_le_one₀ (by positivity) h1).trans hn

/-- **The zero-energy s-wave decides about all higher waves.** If it has no zero up to the range and
`u(R) ≤ R u'(R)` there, every wave with `l ≥ 1` grows at the edge for `kR ≤ 1`. -/
theorem growsAtEdge_of_sWave (hc : S.core < S.range) (hu : ∀ r ∈ Ioc S.core S.range, 0 < S.u 0 r)
    (he : S.u 0 S.range ≤ S.range * S.p 0 S.range) {l : ℕ} (hl : 1 ≤ l) {k : ℝ} (hk : 0 ≤ k)
    (hkR : k * S.range ≤ 1) : S.GrowsAtEdge l k := by
  obtain ⟨h1, h2⟩ := S.growsAtEdge_of_compare (S.radialFrom_u 0) hc hu he (l := l) (k := k)
    fun r hr => by
      have hr0 : 0 < r := S.core_nonneg.trans_lt hr.1
      have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
      have := sq_le_div hk hr0 hr.2 hkR (n := (l : ℝ) * (l + 1)) (by nlinarith)
      simp only [coeff]
      linarith
  exact growsAtEdge_of_pos (h1 _ (right_mem_Ioc.2 hc)).le h2

/-- **The scattering length decides about all higher waves.** If the zero-energy s-wave has no zero
up to the range and `0 ≤ a < R`, every wave with `l ≥ 1` grows at the edge for `kR ≤ 1`. -/
theorem growsAtEdge_of_scatteringLength (hc : S.core < S.range)
    (hu : ∀ r ∈ Ioc S.core S.range, 0 < S.u 0 r) (ha : 0 ≤ S.scatteringLength)
    (ha' : S.scatteringLength < S.range) {l : ℕ} (hl : 1 ≤ l) {k : ℝ} (hk : 0 ≤ k)
    (hkR : k * S.range ≤ 1) : S.GrowsAtEdge l k := by
  refine S.growsAtEdge_of_sWave hc hu ?_ hl hk hkR
  have h0 := hu _ (right_mem_Ioc.2 hc)
  rw [scatteringLength] at ha ha'
  have h1 : 0 < S.u 0 S.range / S.p 0 S.range := by linarith
  have hp : 0 < S.p 0 S.range := (div_pos_iff_of_pos_left h0).1 h1
  exact (div_le_iff₀ hp).1 (by linarith)

/-- **The scattering volume decides about the waves beyond the p-wave**, whatever the scattering
length. If the zero-energy p-wave has no zero up to the range and `-R³/6 ≤ V_p < R³/3`, every wave
with `l ≥ 2` grows at the edge for `kR ≤ 1`. -/
theorem growsAtEdge_of_scatteringVolume (hc : S.core < S.range)
    (hu : ∀ r ∈ Ioc S.core S.range, 0 < S.pWave 0 r) (hA : S.pFar ≠ 0)
    (hV : -(S.range ^ 3 / 6) ≤ S.scatteringVolume) (hV' : S.scatteringVolume < S.range ^ 3 / 3)
    {l : ℕ} (hl : 2 ≤ l) {k : ℝ} (hk : 0 ≤ k) (hkR : k * S.range ≤ 1) : S.GrowsAtEdge l k := by
  have hR : 0 < S.range := S.core_nonneg.trans_lt hc
  have hu' : ∀ r ∈ Ioc S.core S.range, 0 < S.radial 1 0 r := fun r hr =>
    mul_pos (pow_pos (S.core_nonneg.trans_lt hr.1) _) (hu r hr)
  have h0 := hu _ (right_mem_Ioc.2 hc)
  have h1 := pWave_zero_eq hR hA (S := S) le_rfl
  have h2 : S.pFlux 0 S.range = 9 * S.pFar * S.scatteringVolume := by
    rw [scatteringVolume]; field_simp
  have h3 : 0 < 1 - 3 * S.scatteringVolume / S.range ^ 3 := by
    rw [sub_pos, div_lt_one (by positivity)]; linarith
  have h4 : 0 < S.pFar := by rw [h1] at h0; exact (pos_iff_pos_of_mul_pos h0).2 h3
  have he : S.radial 1 0 S.range ≤ S.range * S.radialSlope 1 0 S.range := by
    have e1 : S.radial 1 0 S.range = S.range ^ 2 * S.pWave 0 S.range := rfl
    have e2 : S.radialSlope 1 0 S.range = ((1 : ℕ) + 1) * S.range ^ 1 * S.pWave 0 S.range +
      S.pFlux 0 S.range / S.range ^ 2 := rfl
    rw [e1, e2, h1, h2, ← sub_nonneg]
    have : S.range * (((1 : ℕ) + 1) * S.range ^ 1 *
        (S.pFar * (1 - 3 * S.scatteringVolume / S.range ^ 3)) +
        9 * S.pFar * S.scatteringVolume / S.range ^ 2) -
        S.range ^ 2 * (S.pFar * (1 - 3 * S.scatteringVolume / S.range ^ 3)) =
        S.pFar / S.range * (S.range ^ 3 + 6 * S.scatteringVolume) := by
      push_cast
      field_simp
      ring
    rw [this]
    exact mul_nonneg (by positivity) (by linarith)
  obtain ⟨h5, h6⟩ := S.growsAtEdge_of_compare (S.radialFrom_radial 1 0) hc hu' he (l := l) (k := k)
    fun r hr => by
      have hr0 : 0 < r := S.core_nonneg.trans_lt hr.1
      have hl' : (2 : ℝ) ≤ l := by exact_mod_cast hl
      have h7 := sq_le_div hk hr0 hr.2 hkR (n := (l : ℝ) * (l + 1) - 2) (by nlinarith)
      rw [sub_div] at h7
      simp only [coeff, Nat.cast_one]
      norm_num
      linarith
  exact growsAtEdge_of_pos (h5 _ (right_mem_Ioc.2 hc)).le h6

/-- **A repulsive potential always qualifies**, with or without a hard core. -/
theorem growsAtEdge_of_nonneg (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r) {l : ℕ} (hl : 1 ≤ l) {k : ℝ}
    (hk : 0 ≤ k) (hkR : k * S.range ≤ 1) : S.GrowsAtEdge l k := by
  have hcf : ∀ r, S.core ≤ r → 0 ≤ S.coeff 0 r := fun r hr => by
    rw [S.coeff_zero]; exact hU r hr
  have hW := S.coeff_boundedBy 0
  rcases S.core_le.eq_or_lt with h | h
  · have h0 : S.radial l k S.range = 0 := by
      by_cases hc : S.core = 0
      · rw [radial, ← h, hc]; simp
      · rw [radial, ← h, S.regular_core _ k hc, mul_zero]
    rw [GrowsAtEdge, h0]; simp
  · refine S.growsAtEdge_of_sWave h (fun r hr => ?_) ?_ hl hk hkR
    · exact (sub_pos.2 hr.1).trans_le (le_wave hW hcf hr.1.le)
    · have hw := S.isRadialWave 0
      have h1 := hw.eq_add_integral hW S.core S.range
      rw [S.u_core, zero_add] at h1
      have h2 : ∫ s in S.core..S.range, S.p 0 s ≤ ∫ _ in S.core..S.range, S.p 0 S.range :=
        intervalIntegral.integral_mono_on h.le
          ((hw.continuous_slope hW).intervalIntegrable _ _) (by simp) fun s hs =>
            waveSlope_mono hW hcf hs.1 hs.2
      rw [intervalIntegral.integral_const, smul_eq_mul] at h2
      have h3 : 1 ≤ S.p 0 S.range := one_le_waveSlope hW hcf h.le
      have h4 := mul_nonneg S.core_nonneg (zero_le_one.trans h3)
      rw [h1]
      linarith

end ShortRange

/-- Hard spheres qualify at every `kR ≤ 1`. -/
theorem hardSphere_growsAtEdge {R : ℝ} (hR : 0 ≤ R) {l : ℕ} (hl : 1 ≤ l) {k : ℝ} (hk : 0 ≤ k)
    (hkR : k * R ≤ 1) : (hardSphere R hR).GrowsAtEdge l k :=
  (hardSphere R hR).growsAtEdge_of_nonneg (fun _ _ => le_rfl) hl hk hkR

end PhyslibColdAtoms.Scattering
