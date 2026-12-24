/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.TailAllWaves

/-!
# Waves with nodes: two energies decide about all in between

## Overview

The bounds on the higher partial waves need each wave to grow at the edge, `R u'(R)/u(R) ≥ 1`, for
all wave numbers up to some `κ`. `EdgeGrowth` shows this from one wave without a zero. In a potential
with many bound states the low waves have zeros. Here a wave with zeros is settled by its values at
two energies: if it has as many zeros up to `R` at `κ` as at zero energy, none has come in through
`R` in between, and the growth at `κ` carries over to every smaller `k`.

The tool is Sturm's separation theorem: between two zeros of the wave at a lower energy lies one at
any higher energy, so with the energy all zeros move inwards.

## Key results

* `ShortRange.exists_zero_between` : **Sturm's separation theorem** for the radial waves, with the
  core as the zeroth zero.
* `ShortRange.finite_nodes` : a wave has finitely many zeros up to `R`.
* `ShortRange.ncard_nodes_mono` : their number does not fall with the energy.
* `ShortRange.growsAtEdge_of_nodes` : **the condition for all `0 ≤ k ≤ κ` from two energies**.
* `SixTail.of_nodes` : finitely many waves at two energies give all hypotheses of `TailAllWaves`: the
  waves below some `m` by their zeros, and the wave `m` without a zero for all higher ones.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open scoped Topology Interval

/-- A continuous function without a zero on an interval has one sign there. -/
lemma exists_sign {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Ioo a b))
    (h0 : ∀ r ∈ Ioo a b, f r ≠ 0) :
    ∃ σ : ℝ, σ ^ 2 = 1 ∧ ∀ r ∈ Ioo a b, 0 < σ * f r := by
  by_cases h : ∃ x ∈ Ioo a b, 0 < f x
  · obtain ⟨x, hx, hx0⟩ := h
    refine ⟨1, by norm_num, fun r hr => ?_⟩
    by_contra hcon
    have hr0 : f r ≤ 0 := by linarith
    obtain ⟨z, hz, hz0⟩ := isPreconnected_Ioo.intermediate_value hr hx hf ⟨hr0, hx0.le⟩
    exact h0 z hz hz0
  · push Not at h
    refine ⟨-1, by norm_num, fun r hr => ?_⟩
    have := (h r hr).lt_of_ne (h0 r hr)
    linarith

namespace ShortRange

variable (S : ShortRange) (l : ℕ)

/-- The zeros of the wave `l` between the core and the range, the range included. -/
def nodes (k : ℝ) : Set ℝ := {r ∈ Ioc S.core S.range | S.radial l k r = 0}

variable {S l} {k k' : ℝ}

/-! ## A. The combination `u₁u₂' - u₂u₁'` of two energies -/

/-- It changes by `-(k'² - k²) ∫ u₁u₂`. -/
lemma wronskian_sub {a b : ℝ} (ha : S.core < a) (hab : a ≤ b) (hb : b ≤ S.range) :
    (S.radial l k b * S.radialSlope l k' b - S.radial l k' b * S.radialSlope l k b) -
      (S.radial l k a * S.radialSlope l k' a - S.radial l k' a * S.radialSlope l k a) =
      (k ^ 2 - k' ^ 2) * ∫ r in a..b, S.radial l k r * S.radial l k' r := by
  have h₁ := S.radialFrom_radial l k
  have h₂ := S.radialFrom_radial l k'
  have ha' : a ∈ Ioc S.core S.range := ⟨ha, hab.trans hb⟩
  have hsub : ∀ x ∈ uIcc a b, x ∈ Ioc S.core S.range := fun x hx => by
    rw [uIcc_of_le hab] at hx; exact ⟨ha.trans_le hx.1, hx.2.trans hb⟩
  have hs : uIcc a b ⊆ uIcc a S.range := by
    rw [uIcc_of_le hab, uIcc_of_le ha'.2]; exact Icc_subset_Icc_right hb
  have p₁ := (h₁.ac a ha').mono hs
  have p₂ := (h₂.ac a ha').mono hs
  have u₁ := absolutelyContinuous_of_hasDerivAt (fun x hx => h₁.hasDerivAt x (hsub x hx))
    p₁.continuousOn
  have u₂ := absolutelyContinuous_of_hasDerivAt (fun x hx => h₂.hasDerivAt x (hsub x hx))
    p₂.continuousOn
  have hac := (u₁.mul p₂).sub (u₂.mul p₁)
  have e1 := hac.integral_deriv_eq_sub
  simp only [Pi.sub_apply, Pi.mul_apply] at e1
  rw [← e1, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [h₁.eq, h₂.eq] with r e₁ e₂ hr
  have hr' := hsub r (uIoc_subset_uIcc hr)
  have hd := ((h₁.hasDerivAt r hr').mul (e₂ hr')).sub ((h₂.hasDerivAt r hr').mul (e₁ hr'))
  rw [hd.deriv]
  simp only [coeff]
  ring

/-- **The sign of the combination** at `b`, if both waves keep their sign on `(a, b)` and the one of
the lower energy starts from a zero at `a`, or `a` is the core. -/
lemma wronskian_neg (hk : k ^ 2 < k' ^ 2) {a b σ τ : ℝ} (hab : a < b) (hb : b ≤ S.range)
    (ha : a = S.core ∨ (S.core < a ∧ S.radial l k a = 0))
    (h₁ : ∀ r ∈ Ioo a b, 0 < σ * S.radial l k r) (h₂ : ∀ r ∈ Ioo a b, 0 < τ * S.radial l k' r) :
    σ * τ * (S.radial l k b * S.radialSlope l k' b - S.radial l k' b * S.radialSlope l k b) < 0 := by
  set w : ℝ → ℝ := fun r =>
    S.radial l k r * S.radialSlope l k' r - S.radial l k' r * S.radialSlope l k r with hw
  have c₁ := S.continuous_radial l k
  have c₂ := S.continuous_radial l k'
  have hca : S.core ≤ a := ha.elim (·.ge) (·.1.le)
  -- it falls
  have fall : ∀ r r', a < r → r ≤ r' → r' ≤ b → σ * τ * w r' ≤ σ * τ * w r := by
    intro r r' hr hrr hr'
    have h := wronskian_sub (S := S) (l := l) (k := k) (k' := k') (hca.trans_lt hr) hrr (hr'.trans hb)
    have h3 : 0 ≤ ∫ x in r..r', σ * τ * (S.radial l k x * S.radial l k' x) := by
      refine intervalIntegral.integral_nonneg_of_ae_restrict hrr ?_
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      have ne2 : ∀ᵐ y : ℝ, y ≠ b := by simp [ae_iff]
      filter_upwards [ne2] with x hx hxI
      have hxo : x ∈ Ioo a b := ⟨hr.trans_le hxI.1, (hxI.2.trans hr').lt_of_ne hx⟩
      have := mul_pos (h₁ x hxo) (h₂ x hxo)
      simp only [Pi.zero_apply]
      linarith
    rw [intervalIntegral.integral_const_mul] at h3
    have h4 : σ * τ * w r' - σ * τ * w r = (k ^ 2 - k' ^ 2) *
        (σ * τ * ∫ x in r..r', S.radial l k x * S.radial l k' x) := by
      rw [← mul_sub, show w r' - w r = _ from h]; ring
    nlinarith
  -- it starts at or below zero
  obtain ⟨L, hL, hL0⟩ : ∃ L, Tendsto (fun r => σ * τ * w r) (𝓝[>] a) (𝓝 L) ∧ L ≤ 0 := by
    rcases ha with ha | ⟨ha, hz⟩
    · subst ha
      obtain ⟨P, hP⟩ := (S.radialFrom_radial l k).slope
      obtain ⟨P', hP'⟩ := (S.radialFrom_radial l k').slope
      refine ⟨_, (((S.radialFrom_radial l k).start.mul hP').sub
        ((S.radialFrom_radial l k').start.mul hP)).const_mul (σ * τ), ?_⟩
      simp
    · have ha0 : a ≠ 0 := (S.core_nonneg.trans_lt ha).ne'
      have cw : ContinuousAt (fun r => σ * τ * w r) a :=
        continuousAt_const.mul ((c₁.continuousAt.mul (S.continuousAt_radialSlope l k' ha0)).sub
          (c₂.continuousAt.mul (S.continuousAt_radialSlope l k ha0)))
      refine ⟨_, cw.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      have h3 : 0 ≤ τ * S.radial l k' a := by
        refine ge_of_tendsto (((c₂.tendsto a).const_mul τ).mono_left
          (nhdsWithin_le_nhds (s := Ioi a))) ?_
        filter_upwards [Ioo_mem_nhdsGT hab] with r hr using (h₂ r hr).le
      have h4 : 0 ≤ σ * S.radialSlope l k a := by
        have hd := (hasDerivAt_iff_tendsto_slope.1
          ((S.hasDerivAt_radial l k ha0 ha.le).const_mul σ)).mono_left
          (nhdsWithin_mono _ (s := Ioi a) fun x (hx : a < x) => hx.ne')
        refine ge_of_tendsto hd ?_
        filter_upwards [Ioo_mem_nhdsGT hab] with r hr
        rw [slope_def_field, hz, mul_zero, sub_zero]
        exact div_nonneg (h₁ r hr).le (sub_nonneg.2 hr.1.le)
      have e : σ * τ * w a = -((τ * S.radial l k' a) * (σ * S.radialSlope l k a)) := by
        simp only [hw, hz]; ring
      rw [e]
      exact neg_nonpos.2 (mul_nonneg h3 h4)
  -- so it is never above zero, and strictly below in the end
  have hle : ∀ r ∈ Ioo a b, σ * τ * w r ≤ 0 := fun r hr => by
    refine le_trans (ge_of_tendsto hL ?_) hL0
    filter_upwards [Ioo_mem_nhdsGT hr.1] with x hx using fall x r hx.1 hx.2.le hr.2.le
  obtain ⟨m, hm⟩ := exists_between hab
  have h := wronskian_sub (S := S) (l := l) (k := k) (k' := k') (hca.trans_lt hm.1) hm.2.le hb
  have h3 : 0 < ∫ x in m..b, σ * τ * (S.radial l k x * S.radial l k' x) := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      ((by fun_prop : Continuous fun x =>
        σ * τ * (S.radial l k x * S.radial l k' x)).intervalIntegrable _ _) (fun x hx => ?_) hm.2
    have hxo : x ∈ Ioo a b := ⟨hm.1.trans hx.1, hx.2⟩
    have := mul_pos (h₁ x hxo) (h₂ x hxo)
    linarith
  rw [intervalIntegral.integral_const_mul] at h3
  have h4 : σ * τ * w b - σ * τ * w m = (k ^ 2 - k' ^ 2) *
      (σ * τ * ∫ x in m..b, S.radial l k x * S.radial l k' x) := by
    rw [← mul_sub, show w b - w m = _ from h]; ring
  have h5 := hle m hm
  change σ * τ * w b < 0
  nlinarith

/-! ## B. Sturm's separation theorem -/

/-- The wave is positive close to the core. -/
lemma exists_pos_near (hc : S.core < S.range) (k : ℝ) :
    ∃ x, S.core < x ∧ x < S.range ∧ ∀ r ∈ Ioc S.core x, 0 < S.radial l k r := by
  obtain ⟨u, hu, hu'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (S.radialFrom_radial l k).pos
  have hu : S.core < u := hu
  obtain ⟨x, hx⟩ := exists_between (lt_min hu hc)
  exact ⟨x, hx.1, hx.2.trans_le (min_le_right _ _), fun r hr =>
    hu' ⟨hr.1, hr.2.trans_lt (hx.2.trans_le (min_le_left _ _))⟩⟩

/-- **Sturm's separation theorem.** Between two zeros of the wave at `k`, or between the core and a
zero, the wave at any higher energy has a zero. -/
theorem exists_zero_between (hk : k ^ 2 < k' ^ 2) {a b : ℝ} (hab : a < b) (hb : b ∈ S.nodes l k)
    (ha : a = S.core ∨ a ∈ S.nodes l k) : ∃ t ∈ Ioo a b, S.radial l k' t = 0 := by
  by_contra hcon
  push Not at hcon
  have c₁ := S.continuous_radial l k
  have c₂ := S.continuous_radial l k'
  have hca : S.core ≤ a := ha.elim (·.ge) (·.1.1.le)
  -- a point where the first wave is not zero
  obtain ⟨s, hs, hs0⟩ : ∃ s ∈ Ioo a b, S.radial l k s ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨s, hs⟩ := exists_between hab
    have hsc : S.core < s := hca.trans_lt hs.1
    have hs00 : 0 < s := S.core_nonneg.trans_lt hsc
    have h1 := S.hasDerivAt_radial l k hs00.ne' hsc.le
    have h2 : HasDerivAt (S.radial l k) 0 s :=
      (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr using h r hr)
    exact (S.radial_ne_zero_or l k hs00 hsc.le).elim (· (h s hs)) (· (h1.unique h2))
  -- the last zero before it, or the core
  obtain ⟨a', ha', ha's, hza, hna⟩ : ∃ a', a ≤ a' ∧ a' < s ∧
      (a' = S.core ∨ (S.core < a' ∧ S.radial l k a' = 0)) ∧
      ∀ r ∈ Ioc a' s, S.radial l k r ≠ 0 := by
    have pick : ∀ x, a ≤ x → S.core < x → x ≤ s → (∃ r ∈ Icc x s, S.radial l k r = 0) →
        ∃ a', a ≤ a' ∧ a' < s ∧ (a' = S.core ∨ (S.core < a' ∧ S.radial l k a' = 0)) ∧
          ∀ r ∈ Ioc a' s, S.radial l k r ≠ 0 := by
      rintro x hax hx - ⟨r, hr, hr0⟩
      have hK : IsCompact (Icc x s ∩ S.radial l k ⁻¹' {0}) :=
        isCompact_Icc.inter_right (isClosed_singleton.preimage c₁)
      obtain ⟨z, ⟨hz, hz0⟩, hmax⟩ := hK.exists_isGreatest ⟨r, hr, hr0⟩
      have hz0 : S.radial l k z = 0 := hz0
      refine ⟨z, hax.trans hz.1, hz.2.lt_of_ne fun h => hs0 (h ▸ hz0),
        Or.inr ⟨hx.trans_le hz.1, hz0⟩, fun y hy hy0 => ?_⟩
      exact absurd (hmax ⟨⟨hz.1.trans hy.1.le, hy.2⟩, hy0⟩) (not_le.2 hy.1)
    rcases ha with ha | ha
    · obtain ⟨x, hx, hxR, hpos⟩ := exists_pos_near (l := l) (hb.1.1.trans_le hb.1.2) k
      rcases le_total s x with h | h
      · exact ⟨a, le_rfl, hs.1, Or.inl ha, fun r hr => (hpos r ⟨ha ▸ hr.1, hr.2.trans h⟩).ne'⟩
      · by_cases h0 : ∃ r ∈ Icc x s, S.radial l k r = 0
        · exact pick x (ha ▸ hx.le) hx h h0
        · push Not at h0
          refine ⟨a, le_rfl, hs.1, Or.inl ha, fun r hr => ?_⟩
          rcases le_total r x with h1 | h1
          · exact (hpos r ⟨ha ▸ hr.1, h1⟩).ne'
          · exact h0 r ⟨h1, hr.2⟩
    · exact pick a le_rfl ha.1.1 hs.1.le ⟨a, left_mem_Icc.2 hs.1.le, ha.2⟩
  -- the first zero after it
  obtain ⟨b', hb', hsb', hzb, hnb⟩ : ∃ b', b' ≤ b ∧ s < b' ∧ S.radial l k b' = 0 ∧
      ∀ r ∈ Ico s b', S.radial l k r ≠ 0 := by
    have hK : IsCompact (Icc s b ∩ S.radial l k ⁻¹' {0}) :=
      isCompact_Icc.inter_right (isClosed_singleton.preimage c₁)
    obtain ⟨z, ⟨hz, hz0⟩, hmin⟩ := hK.exists_isLeast ⟨b, right_mem_Icc.2 hs.2.le, hb.2⟩
    have hz0 : S.radial l k z = 0 := hz0
    refine ⟨z, hz.2, hz.1.lt_of_ne fun h => hs0 (h ▸ hz0), hz0, fun y hy hy0 => ?_⟩
    exact absurd (hmin ⟨⟨hy.1, hy.2.le.trans hz.2⟩, hy0⟩) (not_le.2 hy.2)
  have hab' : a' < b' := ha's.trans hsb'
  have hbR : b' ≤ S.range := hb'.trans hb.1.2
  obtain ⟨σ, hσ, h₁⟩ := exists_sign c₁.continuousOn (a := a') (b := b') fun r hr => by
    rcases le_total r s with h | h
    · exact hna r ⟨hr.1, h⟩
    · exact hnb r ⟨h, hr.2⟩
  obtain ⟨τ, hτ, h₂⟩ := exists_sign c₂.continuousOn (a := a') (b := b') fun r hr =>
    hcon r ⟨ha'.trans_lt hr.1, hr.2.trans_le hb'⟩
  have hneg := wronskian_neg hk hab' hbR hza h₁ h₂
  have hbc : S.core < b' := (hca.trans ha').trans_lt hab'
  have hb0 : b' ≠ 0 := (S.core_nonneg.trans_lt hbc).ne'
  have h3 : 0 ≤ τ * S.radial l k' b' := by
    refine ge_of_tendsto (((c₂.tendsto b').const_mul τ).mono_left
      (nhdsWithin_le_nhds (s := Iio b'))) ?_
    filter_upwards [Ioo_mem_nhdsLT hab'] with r hr using (h₂ r hr).le
  have h4 : σ * S.radialSlope l k b' ≤ 0 := by
    have hd := (hasDerivAt_iff_tendsto_slope.1
      ((S.hasDerivAt_radial l k hb0 hbc.le).const_mul σ)).mono_left
      (nhdsWithin_mono _ (s := Iio b') fun x (hx : x < b') => hx.ne)
    refine le_of_tendsto hd ?_
    filter_upwards [Ioo_mem_nhdsLT hab'] with r hr
    rw [slope_def_field, hzb, mul_zero, sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos (h₁ r hr).le (sub_nonpos.2 hr.2.le)
  rw [hzb] at hneg
  nlinarith [mul_nonneg h3 (neg_nonneg.2 h4)]

/-! ## C. Counting zeros -/

/-- **A wave has finitely many zeros** up to the range. -/
theorem finite_nodes (hc : S.core < S.range) (k : ℝ) : (S.nodes l k).Finite := by
  obtain ⟨x, hx, hxR, hpos⟩ := exists_pos_near (l := l) hc k
  have e : S.nodes l k = Icc x S.range ∩ S.radial l k ⁻¹' {0} := by
    ext r
    constructor
    · rintro ⟨hr, h0⟩
      refine ⟨⟨?_, hr.2⟩, h0⟩
      by_contra h
      exact (hpos r ⟨hr.1, (not_le.1 h).le⟩).ne' h0
    · rintro ⟨hr, h0⟩
      exact ⟨⟨hx.trans_le hr.1, hr.2⟩, h0⟩
  have hK : IsCompact (S.nodes l k) := by
    rw [e]
    exact isCompact_Icc.inter_right (isClosed_singleton.preimage (S.continuous_radial l k))
  by_contra hinf
  obtain ⟨z, hz, hacc⟩ := (show (S.nodes l k).Infinite from hinf).exists_accPt_of_subset_isCompact
    hK subset_rfl
  have hz0 : 0 < z := S.core_nonneg.trans_lt hz.1.1
  have hd := S.hasDerivAt_radial l k hz0.ne' hz.1.1.le
  have hp : S.radialSlope l k z ≠ 0 :=
    (S.radial_ne_zero_or l k hz0 hz.1.1.le).resolve_left (not_not.2 hz.2)
  have h1 := hd.eventually_ne (c := 0) hp
  rw [accPt_iff_frequently_nhdsNE] at hacc
  obtain ⟨y, hy, hy0⟩ := (hacc.and_eventually h1).exists
  exact hy0 hy.2

/-- To zeros of the wave at `k` belong as many at a higher energy, each before one of them. -/
lemma exists_nodes_before (hk : k ^ 2 < k' ^ 2) (F : Finset ℝ) (hF : ↑F ⊆ S.nodes l k) :
    ∃ G : Finset ℝ, ↑G ⊆ S.nodes l k' ∧ G.card = F.card ∧ ∀ g ∈ G, ∃ f ∈ F, g < f := by
  induction F using Finset.induction_on_max with
  | empty => exact ⟨∅, by simp, rfl, by simp⟩
  | insert b F hmax ih =>
    obtain ⟨G, hG, hcard, hbef⟩ := ih fun x hx => hF (by simp [Finset.mem_coe.1 hx])
    have hb : b ∈ S.nodes l k := hF (by simp)
    -- the zero before `b`
    obtain ⟨a, hab, ha, hle⟩ : ∃ a, a < b ∧ (a = S.core ∨ a ∈ S.nodes l k) ∧ ∀ f ∈ F, f ≤ a := by
      rcases F.eq_empty_or_nonempty with h | h
      · exact ⟨S.core, hb.1.1, Or.inl rfl, by simp [h]⟩
      · exact ⟨F.max' h, hmax _ (F.max'_mem h), Or.inr (hF (by simp [F.max'_mem h])),
          fun f hf => F.le_max' f hf⟩
    obtain ⟨t, ht, ht0⟩ := exists_zero_between hk hab hb ha
    have hca : S.core ≤ a := ha.elim (·.ge) (·.1.1.le)
    have htG : t ∉ G := fun h => by
      obtain ⟨f, hf, hgf⟩ := hbef t h
      exact absurd (hgf.trans_le (hle f hf)) (not_lt.2 ht.1.le)
    refine ⟨insert t G, ?_, ?_, ?_⟩
    · rw [Finset.coe_insert]
      exact insert_subset ⟨⟨hca.trans_lt ht.1, ht.2.le.trans hb.1.2⟩, ht0⟩ hG
    · rw [Finset.card_insert_of_notMem htG,
        Finset.card_insert_of_notMem fun h => lt_irrefl _ (hmax b h), hcard]
    · intro g hg
      rcases Finset.mem_insert.1 hg with rfl | hg
      · exact ⟨b, by simp, ht.2⟩
      · obtain ⟨f, hf, hgf⟩ := hbef g hg
        exact ⟨f, by simp [hf], hgf⟩

/-- The same for all zeros. -/
lemma exists_nodes_before' (hc : S.core < S.range) (hk : k ^ 2 < k' ^ 2) :
    ∃ G ⊆ S.nodes l k', G.ncard = (S.nodes l k).ncard ∧ ∀ g ∈ G, ∃ f ∈ S.nodes l k, g < f := by
  have hf := finite_nodes (l := l) hc k
  obtain ⟨G, hG, hcard, hbef⟩ :=
    exists_nodes_before (S := S) (l := l) hk hf.toFinset (by simp)
  refine ⟨G, hG, ?_, fun g hg => ?_⟩
  · rw [ncard_coe_finset, hcard, ncard_eq_toFinset_card _ hf]
  · obtain ⟨f, hf', hgf⟩ := hbef g hg
    exact ⟨f, hf.mem_toFinset.1 hf', hgf⟩

/-- **The number of zeros up to the range does not fall with the energy.** -/
theorem ncard_nodes_mono (hc : S.core < S.range) (hk : k ^ 2 ≤ k' ^ 2) (h0 : 0 ≤ k) (h0' : 0 ≤ k') :
    (S.nodes l k).ncard ≤ (S.nodes l k').ncard := by
  rcases hk.eq_or_lt with h | h
  · rw [(sq_eq_sq₀ h0 h0').1 h]
  · obtain ⟨G, hG, hcard, -⟩ := exists_nodes_before' (l := l) hc h
    rw [← hcard]
    exact ncard_le_ncard hG (finite_nodes hc k')

/-! ## D. Growth at the edge -/

/-- **Two energies decide about all in between.** Let the wave `l` have as many zeros up to the
range at `κ` as at zero energy, none of them at the range itself. If it grows at the edge at `κ`, it
does so for all `0 ≤ k ≤ κ`. -/
theorem growsAtEdge_of_nodes (hc : S.core < S.range) {κ : ℝ} (h0 : S.radial l 0 S.range ≠ 0)
    (hκ : S.radial l κ S.range ≠ 0) (hn : (S.nodes l κ).ncard = (S.nodes l 0).ncard)
    (hg : S.GrowsAtEdge l κ) {k : ℝ} (hk : 0 ≤ k) (hkκ : k ≤ κ) : S.GrowsAtEdge l k := by
  rcases hkκ.eq_or_lt with h | hlt
  · rw [h]; exact hg
  have hsq : k ^ 2 < κ ^ 2 := pow_lt_pow_left₀ hlt hk two_ne_zero
  have hR0 : 0 < S.range := S.core_nonneg.trans_lt hc
  have hκf := finite_nodes (l := l) hc κ
  have hkf := finite_nodes (l := l) hc k
  -- the zeros at `κ` all lie before one at `k`
  obtain ⟨G, hG, hcard, hbef⟩ := exists_nodes_before' (l := l) hc hsq
  have hup : (S.nodes l k).ncard ≤ (S.nodes l κ).ncard := hcard ▸ ncard_le_ncard hG hκf
  have hlow : (S.nodes l 0).ncard ≤ (S.nodes l k).ncard :=
    ncard_nodes_mono hc (by rw [zero_pow two_ne_zero]; positivity) le_rfl hk
  have hGe : G = S.nodes l κ := eq_of_subset_of_ncard_le hG (by omega) hκf
  rw [hGe] at hbef
  -- none has reached the range
  have hkR : S.radial l k S.range ≠ 0 := by
    rcases hk.eq_or_lt with h | hk0
    · rwa [← h]
    · intro hz
      obtain ⟨G', hG', hcard', hbef'⟩ := exists_nodes_before' (S := S) (l := l) (k := 0) (k' := k) hc
        (by rw [zero_pow two_ne_zero]; positivity)
      have hRG : S.range ∉ G' := fun h => by
        obtain ⟨f, hf, hlt⟩ := hbef' _ h
        exact absurd hf.1.2 (not_le.2 hlt)
      have h1 : insert S.range G' ⊆ S.nodes l k :=
        insert_subset ⟨right_mem_Ioc.2 hc, hz⟩ hG'
      have h2 := ncard_le_ncard h1 hkf
      rw [ncard_insert_of_notMem hRG (hkf.subset hG')] at h2
      omega
  -- beyond the last zero at `k` neither wave has one
  obtain ⟨a, haR, ha, hna, hnκ⟩ : ∃ a, a < S.range ∧
      (a = S.core ∨ (S.core < a ∧ S.radial l k a = 0)) ∧
      (∀ r ∈ Ioo a S.range, S.radial l k r ≠ 0) ∧ ∀ r ∈ Ioo a S.range, S.radial l κ r ≠ 0 := by
    rcases (S.nodes l k).eq_empty_or_nonempty with h | h
    · refine ⟨S.core, hc, Or.inl rfl, fun r hr hz => ?_, fun r hr hz => ?_⟩
      · exact (h ▸ (⟨⟨hr.1, hr.2.le⟩, hz⟩ : r ∈ S.nodes l k) : r ∈ (∅ : Set ℝ))
      · obtain ⟨f, hf, -⟩ := hbef r ⟨⟨hr.1, hr.2.le⟩, hz⟩
        exact (h ▸ hf : f ∈ (∅ : Set ℝ))
    · obtain ⟨z, hz, hmax⟩ : ∃ z ∈ S.nodes l k, ∀ y ∈ S.nodes l k, y ≤ z :=
        exists_max_image _ id hkf h
      refine ⟨z, hz.1.2.lt_of_ne fun h => hkR (h ▸ hz.2), Or.inr ⟨hz.1.1, hz.2⟩,
        fun r hr h0 => ?_, fun r hr h0 => ?_⟩
      · exact absurd (hmax r ⟨⟨hz.1.1.trans hr.1, hr.2.le⟩, h0⟩) (not_le.2 hr.1)
      · obtain ⟨f, hf, hrf⟩ := hbef r ⟨⟨hz.1.1.trans hr.1, hr.2.le⟩, h0⟩
        exact absurd (hrf.trans_le (hmax f hf)) (not_lt.2 hr.1.le)
  have c₁ := S.continuous_radial l k
  have c₂ := S.continuous_radial l κ
  obtain ⟨σ, hσ, h₁⟩ := exists_sign c₁.continuousOn hna
  obtain ⟨τ, hτ, h₂⟩ := exists_sign c₂.continuousOn hnκ
  have hneg := wronskian_neg hsq haR le_rfl ha h₁ h₂
  -- signs at the range
  have pos : ∀ {ρ : ℝ} {f : ℝ → ℝ}, ρ ^ 2 = 1 → Continuous f →
      (∀ r ∈ Ioo a S.range, 0 < ρ * f r) → f S.range ≠ 0 → 0 < ρ * f S.range :=
    fun {ρ f} hρ cf hf hne => by
      refine lt_of_le_of_ne ?_ (mul_ne_zero (fun h => by rw [h] at hρ; norm_num at hρ) hne).symm
      refine ge_of_tendsto (((cf.tendsto S.range).const_mul ρ).mono_left
        (nhdsWithin_le_nhds (s := Iio S.range))) ?_
      filter_upwards [Ioo_mem_nhdsLT haR] with r hr using (hf r hr).le
  have p₁ := pos hσ c₁ h₁ hkR
  have p₂ := pos hτ c₂ h₂ hκ
  rw [GrowsAtEdge] at hg ⊢
  set u := S.radial l k S.range
  set p := S.radialSlope l k S.range
  set v := S.radial l κ S.range
  set q := S.radialSlope l κ S.range
  -- with the signs taken out all is positive
  have e1 : (τ * v) ^ 2 ≤ (τ * v) * (S.range * (τ * q)) := by
    calc (τ * v) ^ 2 = τ ^ 2 * v ^ 2 := by ring
      _ ≤ τ ^ 2 * (v * (S.range * q)) := by gcongr
      _ = _ := by ring
  have e2 : τ * v ≤ S.range * (τ * q) := by
    rw [sq] at e1; exact le_of_mul_le_mul_left e1 p₂
  have e3 : (σ * u) * (τ * q) < (τ * v) * (σ * p) := by linarith
  have e4 : (τ * v) * (σ * u) ≤ (τ * v) * (S.range * (σ * p)) := by
    calc (τ * v) * (σ * u) = (σ * u) * (τ * v) := by ring
      _ ≤ (σ * u) * (S.range * (τ * q)) := mul_le_mul_of_nonneg_left e2 p₁.le
      _ = S.range * ((σ * u) * (τ * q)) := by ring
      _ ≤ S.range * ((τ * v) * (σ * p)) := mul_le_mul_of_nonneg_left e3.le hR0.le
      _ = _ := by ring
  have e5 := mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left e4 p₂) p₁.le
  calc u ^ 2 = (σ * u) * (σ * u) := by linear_combination (-u ^ 2) * hσ
    _ ≤ (σ * u) * (S.range * (σ * p)) := e5
    _ = _ := by linear_combination (u * (S.range * p)) * hσ

end ShortRange

/-! ## E. With a `1/r⁶` tail -/

/-- The zeros of the wave `l` between the core and `R`. -/
def LongTail.nodes (L : LongTail) (l : ℕ) (k R : ℝ) : Set ℝ :=
  {r ∈ Ioc L.core R | L.radial l k r = 0}

lemma LongTail.nodes_eq_cut {L : LongTail} {R : ℝ} (hR : L.core ≤ R) (l : ℕ) (k : ℝ) :
    L.nodes l k R = (L.cut R hR).nodes l k := by
  ext r
  refine and_congr_right fun hr => ?_
  rw [(LongTail.radial_eq_cut hR l k ⟨hr.1.le, hr.2⟩).1]

/-- **Finitely many waves at two energies.** The wave `m` has no zero up to `R` at the wave number
`κ`. Each wave `1 ≤ l < m` has as many zeros up to `R` at `κ` as at zero energy, none of them at `R`.
All these waves have `R u'(R)/u(R) ≥ 1` at `κ`. Then every wave `l ≥ 1` grows at `R` for all
`0 ≤ k ≤ κ`. -/
theorem SixTail.of_nodes {L : LongTail} {D R κ : ℝ} (hc : L.core < R)
    (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6) (hw : 4 * D ≤ R ^ 4) (hκ : 0 < κ) (hκR : κ * R ≤ 1)
    {m : ℕ} (hm : ∀ r ∈ Ioc L.core R, 0 < L.radial m κ r)
    (hg : ∀ l, 1 ≤ l → l ≤ m →
      L.radial l κ R ^ 2 ≤ L.radial l κ R * (R * L.radialSlope l κ R))
    (hlow : ∀ l, 1 ≤ l → l < m → L.radial l 0 R ≠ 0 ∧ L.radial l κ R ≠ 0 ∧
      (L.nodes l κ R).ncard = (L.nodes l 0 R).ncard) (hm1 : 1 ≤ m) : SixTail L D R κ := by
  refine ⟨hc, hD, hw, hκ, hκR, fun l hl k hk hkκ => ?_⟩
  have e := fun l k => LongTail.radial_eq_cut hc.le l k (r := R) ⟨hc.le, le_rfl⟩
  rcases lt_or_ge l m with hlm | hlm
  · obtain ⟨h0, h1, h2⟩ := hlow l hl hlm
    refine ShortRange.growsAtEdge_of_nodes (S := L.cut R hc.le) (κ := κ) hc ?_ ?_ ?_ ?_ hk hkκ
    · change (L.cut R hc.le).radial l 0 R ≠ 0
      rw [← (e l 0).1]; exact h0
    · change (L.cut R hc.le).radial l κ R ≠ 0
      rw [← (e l κ).1]; exact h1
    · rw [← LongTail.nodes_eq_cut, ← LongTail.nodes_eq_cut]; exact h2
    · have h3 := hg l hl hlm.le
      rw [(e l κ).1, (e l κ).2] at h3
      exact h3
  · refine (L.cut R hc.le).growsAtEdge_of_wave hc hlm (pow_le_pow_left₀ hk hkκ 2) (fun r hr => ?_) ?_
    · rw [← (LongTail.radial_eq_cut hc.le m κ ⟨hr.1.le, hr.2⟩).1]; exact hm r hr
    · have h3 := hg m hm1 le_rfl
      have h4 : 0 < L.radial m κ R := hm R (right_mem_Ioc.2 hc)
      rw [sq] at h3
      have h5 := le_of_mul_le_mul_left h3 h4
      rw [(e m κ).1, (e m κ).2] at h5
      exact h5

end PhyslibColdAtoms.Scattering
