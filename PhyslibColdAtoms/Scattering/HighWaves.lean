/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.TailWaves

/-!
# Waves of large angular momentum

## Overview

For large `l` the centrifugal barrier `l(l+1)/r²` keeps a partial wave away from the potential,
whatever the lower waves do. With `σ⁴ = l(l+1)` the turning point is at `r = σ²/k`. Up to half of it
the wave grows at least as `r¹⁰`, and up to the turning point it still rises. Its size beyond is
the subject of `HighWaveSizes`.

## Key results

* `abs_le_of_max_principle` : `f'' = qf + g` with `q ≥ 0` is bounded by its values at the ends and
  by `g`.
* `HighWave.grows`, `HighWave.slope_le`, `HighWave.rises` : the growth of the wave.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open scoped Topology Interval

/-! ## A. Functions with a derivative almost everywhere -/

/-- An absolutely continuous function with a slope `≥ 0` almost everywhere does not fall. -/
lemma le_of_ac {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : AbsolutelyContinuousOnInterval f a b)
    (hd : ∀ᵐ r, r ∈ Ioo a b → HasDerivAt f (f' r) r ∧ 0 ≤ f' r) : f a ≤ f b := by
  have h3 := hf.integral_deriv_eq_sub
  have h4 : 0 ≤ ∫ x in a..b, deriv f x := by
    refine intervalIntegral.integral_nonneg_of_ae_restrict hab ?_
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    have ne1 : ∀ᵐ x : ℝ, x ≠ a := by simp [ae_iff]
    have ne2 : ∀ᵐ x : ℝ, x ≠ b := by simp [ae_iff]
    filter_upwards [hd, ne1, ne2] with x h1 n1 n2 hx
    obtain ⟨h2, h3⟩ := h1 ⟨hx.1.lt_of_ne' n1, hx.2.lt_of_ne n2⟩
    rw [h2.deriv]
    exact h3
  linarith

/-- A bound on the change from a bound on the slope. -/
lemma abs_sub_le_of_ac {f f' g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b) (hg : ∀ x ∈ uIcc a b, HasDerivAt g (g' x) x)
    (hg' : ContinuousOn g' (uIcc a b))
    (hd : ∀ᵐ r, r ∈ Ioo a b → HasDerivAt f (f' r) r ∧ |f' r| ≤ g' r) :
    |f b - f a| ≤ g b - g a := by
  have ag := absolutelyContinuous_of_hasDerivAt hg hg'
  have hsub : Ioo a b ⊆ uIcc a b := by rw [uIcc_of_le hab]; exact Ioo_subset_Icc_self
  have h1 := le_of_ac (f' := fun r => g' r - f' r) hab (ag.sub hf) (by
    filter_upwards [hd] with r h hr
    exact ⟨(hg r (hsub hr)).sub (h hr).1, by linarith [(abs_le.1 (h hr).2).2]⟩)
  have h2 := le_of_ac (f' := fun r => g' r + f' r) hab (ag.add hf) (by
    filter_upwards [hd] with r h hr
    exact ⟨(hg r (hsub hr)).add (h hr).1, by linarith [(abs_le.1 (h hr).2).1]⟩)
  simp only [Pi.sub_apply, Pi.add_apply] at h1 h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- A function that is convex wherever it is positive, and not positive at the ends, is not positive
between them. -/
lemma nonpos_of_convex_where_pos {F F' F'' : ℝ → ℝ} {a b : ℝ}
    (hF : ∀ r ∈ Icc a b, HasDerivAt F (F' r) r)
    (hF' : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, AbsolutelyContinuousOnInterval F' x y)
    (hd : ∀ᵐ r, r ∈ Ioo a b → 0 < F r → HasDerivAt F' (F'' r) r ∧ 0 ≤ F'' r)
    (ha : F a ≤ 0) (hb : F b ≤ 0) : ∀ r ∈ Icc a b, F r ≤ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨r₀, hr₀, h0⟩ := hcon
  have hc : ContinuousOn F (Icc a b) := fun r hr => (hF r hr).continuousAt.continuousWithinAt
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨r₀, hr₀⟩ hc
  have hz0 : 0 < F z := h0.trans_le (hmax hr₀)
  have hza : a < z := hz.1.lt_of_ne fun h => by rw [← h] at hz0; linarith
  have hzb : z < b := hz.2.lt_of_ne fun h => by rw [h] at hz0; linarith
  have hz1 : F' z = 0 := (hmax.isLocalMax (Icc_mem_nhds hza hzb)).hasDerivAt_eq_zero (hF z hz)
  -- the first zero after `z`
  have hsub : Icc z b ⊆ Icc a b := Icc_subset_Icc_left hz.1
  have hcl : IsCompact (Icc z b ∩ F ⁻¹' Iic 0) :=
    isCompact_Icc.of_isClosed_subset
      ((hc.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨t, ⟨ht, ht0⟩, hleast⟩ := hcl.exists_isLeast ⟨b, ⟨hzb.le, le_rfl⟩, hb⟩
  have hpos : ∀ r ∈ Ico z t, 0 < F r := fun r hr => by
    by_contra h
    exact absurd (hleast ⟨⟨hr.1, hr.2.le.trans ht.2⟩, not_lt.1 h⟩) (not_le.2 hr.2)
  have hslope : ∀ r ∈ Icc z t, 0 ≤ F' r := fun r hr => by
    rw [← hz1]
    refine le_of_ac (f' := F'') hr.1 (hF' z hz r ⟨hz.1.trans hr.1, hr.2.trans ht.2⟩) ?_
    filter_upwards [hd] with x hx hxr
    exact hx ⟨hza.trans hxr.1, hxr.2.trans_le (hr.2.trans ht.2)⟩ (hpos x ⟨hxr.1.le, hxr.2.trans_le hr.2⟩)
  have hmono : MonotoneOn F (Icc z t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc z t)
      (fun r hr => (hF r ⟨hz.1.trans hr.1, hr.2.trans ht.2⟩).continuousAt.continuousWithinAt)
      (fun r hr => ?_) fun r hr => ?_
    · have hr := interior_subset hr
      exact (hF r ⟨hz.1.trans hr.1, hr.2.trans ht.2⟩).differentiableAt.differentiableWithinAt
    · have hr := interior_subset hr
      rw [(hF r ⟨hz.1.trans hr.1, hr.2.trans ht.2⟩).deriv]
      exact hslope r hr
  have h1 := hmono (left_mem_Icc.2 ht.1) (right_mem_Icc.2 ht.1) ht.1
  have ht0' : F t ≤ 0 := ht0
  linarith

/-- **A maximum principle**: `f'' = qf + g` with `q ≥ 0` and `|g| ≤ m` gives
`|f| ≤ M + m(b-a)²/2` on `[a, b]`, if `|f| ≤ M` at the two ends. -/
theorem abs_le_of_max_principle {f f' q g : ℝ → ℝ} {a b M m : ℝ} (hM : 0 ≤ M) (hm : 0 ≤ m)
    (hf : ∀ r ∈ Icc a b, HasDerivAt f (f' r) r)
    (hf' : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, AbsolutelyContinuousOnInterval f' x y)
    (hd : ∀ᵐ r, r ∈ Ioo a b → HasDerivAt f' (q r * f r + g r) r)
    (hq : ∀ r ∈ Ioo a b, 0 ≤ q r) (hg : ∀ r ∈ Ioo a b, |g r| ≤ m) (ha : |f a| ≤ M) (hb : |f b| ≤ M) :
    ∀ r ∈ Icc a b, |f r| ≤ M + m * (b - a) ^ 2 / 2 := by
  have key : ∀ {f f' g : ℝ → ℝ}, (∀ r ∈ Icc a b, HasDerivAt f (f' r) r) →
      (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, AbsolutelyContinuousOnInterval f' x y) →
      (∀ᵐ r, r ∈ Ioo a b → HasDerivAt f' (q r * f r + g r) r) → (∀ r ∈ Ioo a b, |g r| ≤ m) →
      f a ≤ M → f b ≤ M → ∀ r ∈ Icc a b, f r ≤ M + m * (b - a) ^ 2 / 2 := by
    intro f f' g hf hf' hd hg ha hb r hr
    have hB : ∀ r : ℝ, HasDerivAt (fun r => M + m * ((b - r) * (r - a)) / 2) (m * (a + b - 2 * r) / 2) r :=
      fun r => by
        refine ((((((hasDerivAt_id r).const_sub b).mul ((hasDerivAt_id r).sub_const a)).const_mul
          m).div_const 2).const_add M).congr_deriv ?_
        simp only [id]; ring
    have hB' : ∀ r : ℝ, HasDerivAt (fun r => m * (a + b - 2 * r) / 2) (-m) r := fun r => by
      refine (((((hasDerivAt_id r).const_mul 2).const_sub (a + b)).const_mul m).div_const 2).congr_deriv ?_
      ring
    have h := nonpos_of_convex_where_pos (F := fun r => f r - (M + m * ((b - r) * (r - a)) / 2))
      (F' := fun r => f' r - m * (a + b - 2 * r) / 2) (F'' := fun r => q r * f r + g r - -m)
      (fun r hr => (hf r hr).sub (hB r))
      (fun x hx y hy => (hf' x hx y hy).sub (absolutelyContinuous_of_hasDerivAt
        (fun r _ => hB' r) continuousOn_const)) (by
          filter_upwards [hd] with r h hr hpos
          refine ⟨(h hr).sub (hB' r), ?_⟩
          have h1 : 0 ≤ m * ((b - r) * (r - a)) :=
            mul_nonneg hm (mul_nonneg (sub_nonneg.2 hr.2.le) (sub_nonneg.2 hr.1.le))
          have h2 : 0 ≤ f r := by linarith
          have h3 := mul_nonneg (hq r hr) h2
          linarith [(abs_le.1 (hg r hr)).1]) (by simpa using ha) (by simpa using hb) r hr
    have h1 : (b - r) * (r - a) ≤ (b - a) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hr.2) (sub_nonneg.2 hr.1), sq_nonneg (b - r), sq_nonneg (r - a)]
    have h2 := mul_le_mul_of_nonneg_left h1 hm
    linarith
  intro r hr
  refine abs_le.2 ⟨?_, key hf hf' hd hg (abs_le.1 ha).2 (abs_le.1 hb).2 r hr⟩
  have := key (f := fun r => -f r) (f' := fun r => -f' r) (g := fun r => -g r)
    (fun r hr => (hf r hr).neg) (fun x hx y hy => (hf' x hx y hy).neg)
    (by filter_upwards [hd] with r h hr
        exact (h hr).neg.congr_deriv (by ring))
    (fun r hr => by rw [abs_neg]; exact hg r hr) (by linarith [(abs_le.1 ha).1])
    (by linarith [(abs_le.1 hb).1]) r hr
  linarith

/-! ## B. The wave below the turning point -/

/-- A partial wave whose `l` is large enough for the potential: `σ⁴ = l(l+1)`, the turning point is
`σ²/k`, and `u` starts from the core (or from the centre) like a growing wave. -/
structure HighWave (U : ℝ → ℝ) (l : ℕ) (k c D B₀ σ : ℝ) (u p : ℝ → ℝ) : Prop where
  tail : ∀ ρ, c < ρ → TailWave U l k ρ u p
  start : ∀ᶠ r in 𝓝[>] c, 0 < u r ∧ 10 * u r ≤ r * p r
  c_nonneg : 0 ≤ c
  k_pos : 0 < k
  σ_pos : 0 < σ
  one_le : 1 ≤ l
  hσ : (σ ^ 2) ^ 2 = l * (l + 1)
  tail_le : ∀ r, c < r → |U r| ≤ D / r ^ 6
  low : ∀ r, c < r → r ^ 2 * |U r| ≤ B₀
  large : 90 + B₀ ≤ 3 / 4 * (l * (l + 1))
  large' : 64 * D * k ^ 4 ≤ (σ ^ 2) ^ 4
  core_lt : c < σ ^ 2 / (2 * k)

namespace HighWave

variable {U : ℝ → ℝ} {l : ℕ} {k c D B₀ σ : ℝ} {u p : ℝ → ℝ} (h : HighWave U l k c D B₀ σ u p)
include h

lemma D_nonneg : 0 ≤ D := by
  have h1 := (abs_nonneg _).trans (h.tail_le (c + 1) (by linarith))
  have h2 : 0 < (c + 1) ^ 6 := by have := h.c_nonneg; positivity
  exact (div_nonneg_iff.1 h1).elim (·.1) fun h => absurd h.2 (not_le.2 h2)

/-- Half the turning point. -/
lemma half_pos : 0 < σ ^ 2 / (2 * k) := by have := h.k_pos; have := h.σ_pos; positivity

lemma turn_eq : σ ^ 2 / k = 2 * (σ ^ 2 / (2 * k)) := by have := h.k_pos; field_simp

lemma half_le_turn : σ ^ 2 / (2 * k) ≤ σ ^ 2 / k := by
  rw [h.turn_eq]; linarith [h.half_pos]

/-- **Growth**: `r u' ≥ 10 u` up to half the turning point. -/
theorem grows {r : ℝ} (hr : r ∈ Ioc c (σ ^ 2 / (2 * k))) : 0 < u r ∧ 10 * u r ≤ r * p r := by
  have hk := h.k_pos
  have hc := h.c_nonneg
  -- start close to the core
  obtain ⟨a, ⟨hau, hap⟩, ha⟩ := (h.start.and (Ioo_mem_nhdsGT hr.1)).exists
  have ha0 : 0 < a := hc.trans_lt ha.1
  have hT := h.tail a ha.1
  have hab : a ≤ r := ha.2.le
  have au := hT.ac_value le_rfl hab
  have ap := hT.ac_slope le_rfl hab
  have a10 : AbsolutelyContinuousOnInterval (fun r : ℝ => r ^ 10) a r :=
    absolutelyContinuous_of_hasDerivAt (fun x _ => hasDerivAt_pow 10 x) (by fun_prop)
  have a9 : AbsolutelyContinuousOnInterval (fun r : ℝ => 10 * r ^ 9) a r :=
    absolutelyContinuous_of_hasDerivAt (fun x _ => (hasDerivAt_pow 9 x).const_mul 10) (by fun_prop)
  have ay : AbsolutelyContinuousOnInterval (fun r => r ^ 10 * p r - 10 * r ^ 9 * u r) a r :=
    (a10.mul ap).sub (a9.mul au)
  set L : ℝ := l * (l + 1) with hL
  have hL0 : 0 ≤ L := by positivity
  -- the coefficient of the push
  have hpush : ∀ s ∈ Ioo a r, 0 ≤ L + s ^ 2 * (U s - k ^ 2) - 90 ∧
      L + s ^ 2 * (U s - k ^ 2) - 90 ≤ L + |B₀| := by
    intro s hs
    have hsc : c < s := ha.1.trans hs.1
    have h1 := h.low s hsc
    have h2 : s ^ 2 * U s ≤ s ^ 2 * |U s| := mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg s)
    have h3 : -(s ^ 2 * |U s|) ≤ s ^ 2 * U s := by
      rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le _) (sq_nonneg s)
    have h4 : (s * k) ^ 2 ≤ 1 / 4 * L := by
      have h5 : s * k ≤ σ ^ 2 / 2 := by
        have : s ≤ σ ^ 2 / (2 * k) := hs.2.le.trans hr.2
        rw [le_div_iff₀ (by positivity)] at this
        linarith
      have h6 := pow_le_pow_left₀ (by have := ha0.trans hs.1; positivity) h5 2
      rw [hL, ← h.hσ]
      linarith
    have h5 := h.large
    have h6 := le_abs_self B₀
    have h7 : 0 ≤ s ^ 2 * k ^ 2 := by positivity
    constructor
    · nlinarith
    · nlinarith
  have hB : 0 ≤ |B₀| := abs_nonneg _
  have h2 := pair_nonneg (v := u) (y := fun r => r ^ 10 * p r - 10 * r ^ 9 * u r)
    (α := fun r => 1 / r ^ 10) (δ := fun r => 10 / r)
    (β := fun r => r ^ 8 * (L + r ^ 2 * (U r - k ^ 2) - 90)) (ε := fun _ => 0)
    (K := 1 / a ^ 10 + 10 / a + r ^ 8 * (L + |B₀|)) (by positivity) au ay ?_ ?_ ?_ ?_ ?_ ?_
    hau.le (by nlinarith [pow_pos ha0 9])
  · have hp : ∀ s ∈ Icc a r, 0 ≤ p s ∧ 10 * u s ≤ s * p s := fun s hs => by
      have hs0 : 0 < s := ha0.trans_le hs.1
      obtain ⟨h4, h5⟩ := h2 s hs
      have h3 : 0 ≤ s ^ 9 * (s * p s - 10 * u s) := by linarith
      have h6 := nonneg_of_mul_nonneg_right h3 (pow_pos hs0 9)
      exact ⟨nonneg_of_mul_nonneg_right (by linarith : 0 ≤ s * p s) hs0, by linarith⟩
    refine ⟨hau.trans_le (le_of_ac (f' := p) hab au (ae_of_all _ fun s hs =>
      ⟨hT.hasDerivAt s hs.1.le, (hp s ⟨hs.1.le, hs.2.le⟩).1⟩)), (hp r (right_mem_Icc.2 hab)).2⟩
  · refine ae_of_all _ fun s hs => ?_
    have hs0 : 0 < s := ha0.trans hs.1
    refine (hT.hasDerivAt s hs.1.le).congr_deriv ?_
    field_simp
    ring
  · filter_upwards [hT.eq] with s hs hsab
    have hs0 : 0 < s := ha0.trans hsab.1
    refine (((hasDerivAt_pow 10 s).mul (hs hsab.1)).sub
      (((hasDerivAt_pow 9 s).const_mul 10).mul (hT.hasDerivAt s hsab.1.le))).congr_deriv ?_
    rw [hL]
    push_cast
    field_simp
    ring
  · intro s hs
    have hs0 : 0 < s := ha0.trans hs.1
    refine ⟨by positivity, ?_⟩
    have h1 : 1 / s ^ 10 ≤ 1 / a ^ 10 := by have := hs.1.le; gcongr
    have h3 : 0 ≤ 10 / a := by positivity
    have h4 : 0 ≤ r ^ 8 * (L + |B₀|) := by positivity
    linarith
  · intro s hs
    have hs0 : 0 < s := ha0.trans hs.1
    refine ⟨by positivity, ?_⟩
    have h1 : 10 / s ≤ 10 / a := by have := hs.1.le; gcongr
    have h3 : 0 ≤ 1 / a ^ 10 := by positivity
    have h4 : 0 ≤ r ^ 8 * (L + |B₀|) := by positivity
    linarith
  · intro s hs
    have hs0 : 0 < s := ha0.trans hs.1
    obtain ⟨h5, h6⟩ := hpush s hs
    refine ⟨by positivity, ?_⟩
    have h1 : s ^ 8 * (L + s ^ 2 * (U s - k ^ 2) - 90) ≤ r ^ 8 * (L + |B₀|) := by
      have := hs.2.le; gcongr
    have h3 : 0 ≤ 1 / a ^ 10 := by positivity
    have h4 : 0 ≤ 10 / a := by positivity
    linarith
  · exact fun s _ => ⟨le_rfl, by positivity⟩

/-- Up to half the turning point the slope rises. -/
lemma slope_mono {a b : ℝ} (ha : c < a) (hab : a ≤ b) (hb : b ≤ σ ^ 2 / (2 * k)) : p a ≤ p b := by
  have hk := h.k_pos
  have ha0 := h.c_nonneg.trans_lt ha
  refine le_of_ac (f' := fun r => (l * (l + 1) / r ^ 2 + (U r - k ^ 2)) * u r) hab
    ((h.tail a ha).ac_slope le_rfl hab) ?_
  filter_upwards [(h.tail a ha).eq] with r hr hrab
  have hr0 := ha0.trans hrab.1
  refine ⟨hr hrab.1, mul_nonneg ?_ (h.grows ⟨ha.trans hrab.1, hrab.2.le.trans hb⟩).1.le⟩
  have h1 := h.low r (ha.trans hrab.1)
  have h3 : -(r ^ 2 * |U r|) ≤ r ^ 2 * U r := by
    rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le _) (sq_nonneg r)
  have h4 : (r * k) ^ 2 ≤ 1 / 4 * (l * (l + 1)) := by
    have h5 : r * k ≤ σ ^ 2 / 2 := by
      have : r ≤ σ ^ 2 / (2 * k) := hrab.2.le.trans hb
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    have h6 := pow_le_pow_left₀ (by positivity) h5 2
    rw [← h.hσ]
    linarith
  have h5 := h.large
  have e : (l : ℝ) * (l + 1) / r ^ 2 + (U r - k ^ 2) =
      (l * (l + 1) + r ^ 2 * U r - (r * k) ^ 2) / r ^ 2 := by field_simp; ring
  rw [e]
  refine div_nonneg ?_ (by positivity)
  linarith

/-- The slope is bounded by the wave a little further out. -/
lemma slope_le {r : ℝ} (hr : c < r) (h2 : 2 * r ≤ σ ^ 2 / (2 * k)) :
    0 < p r ∧ p r ≤ u (2 * r) / r := by
  have hr0 := h.c_nonneg.trans_lt hr
  have hrr : r ≤ 2 * r := by linarith
  obtain ⟨h3, h4⟩ := h.grows ⟨hr, hrr.trans h2⟩
  have h5 : 0 < p r := pos_of_mul_pos_right (by linarith : 0 < r * p r) hr0.le
  refine ⟨h5, ?_⟩
  have hT := h.tail r hr
  have h6 := le_of_ac (f := fun s => u s - s * p r) (f' := fun s => p s - 1 * p r) hrr
    ((hT.ac_value le_rfl hrr).sub (absolutelyContinuous_of_hasDerivAt
      (fun x _ => (hasDerivAt_id' x).mul_const (p r)) continuousOn_const))
    (ae_of_all _ fun s hs => ⟨(hT.hasDerivAt s hs.1.le).sub ((hasDerivAt_id' s).mul_const (p r)), by
      linarith [h.slope_mono hr hs.1.le (hs.2.le.trans h2)]⟩)
  rw [le_div_iff₀ hr0]
  linarith

/-- Between half the turning point and the turning point the potential is weak. -/
lemma sq_mul_le {r : ℝ} (hr : σ ^ 2 / (2 * k) ≤ r) : r ^ 2 * |U r| ≤ 1 / 4 := by
  have hk := h.k_pos
  have hσ := h.σ_pos
  have hr0 := h.half_pos.trans_le hr
  have h1 := mul_le_mul_of_nonneg_left (h.tail_le r (h.core_lt.trans_le hr)) (sq_nonneg r)
  refine h1.trans ?_
  have h2 : r ^ 2 * (D / r ^ 6) = D / r ^ 4 := by field_simp
  rw [h2, div_le_iff₀ (by positivity)]
  have h3 := pow_le_pow_left₀ h.half_pos.le hr 4
  have h4 : (σ ^ 2 / (2 * k)) ^ 4 = (σ ^ 2) ^ 4 / (16 * k ^ 4) := by field_simp; ring
  rw [h4, div_le_iff₀ (by positivity)] at h3
  have h5 := h.large'
  have h6 : 0 < k ^ 4 := by positivity
  by_contra hcon
  push Not at hcon
  nlinarith

/-- **Up to the turning point the wave rises.** -/
theorem rises {r : ℝ} (hr : r ∈ Ioc c (σ ^ 2 / k)) : 0 < u r ∧ 0 ≤ p r := by
  have hk := h.k_pos
  rcases le_total r (σ ^ 2 / (2 * k)) with h1 | h1
  · obtain ⟨h2, h3⟩ := h.grows ⟨hr.1, h1⟩
    have hr0 := h.c_nonneg.trans_lt hr.1
    exact ⟨h2, (pos_of_mul_pos_right (by linarith : 0 < r * p r) hr0.le).le⟩
  set a := σ ^ 2 / (2 * k) with ha
  have ha0 : 0 < a := h.half_pos
  have hT := h.tail a h.core_lt
  obtain ⟨hu, hp⟩ := h.grows (right_mem_Ioc.2 h.core_lt)
  have h2 := hT.grows_of ha0 (fun r hr => h.sq_mul_le hr.le) (c₀ := 1 / 2) (by norm_num) (by norm_num)
    le_rfl (b := r) (fun s hs => by
      have hs0 := ha0.trans hs.1
      have h3 := h.sq_mul_le hs.1.le
      have h4 : -(s ^ 2 * |U s|) ≤ s ^ 2 * U s := by
        rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le _) (sq_nonneg s)
      have h5 : (s * k) ^ 2 ≤ l * (l + 1) := by
        have h6 : s * k ≤ σ ^ 2 := by
          have := hs.2.le.trans hr.2
          rwa [le_div_iff₀ hk] at this
        rw [← h.hσ]
        exact pow_le_pow_left₀ (by positivity) h6 2
      nlinarith) (by nlinarith)
  -- `u²` does not fall
  have h3 : ∀ s ∈ Icc a r, u s ≠ 0 := fun s hs h0 => by
    have au := hT.ac_value le_rfl hs.1
    have h4 := le_of_ac (f := u * u) (f' := fun x => p x * u x + u x * p x) hs.1 (au.mul au)
      (ae_of_all _ fun x hx => ⟨(hT.hasDerivAt x hx.1.le).mul (hT.hasDerivAt x hx.1.le), by
        have hx0 := ha0.trans hx.1
        have h5 := h2 x ⟨hx.1.le, hx.2.le.trans hs.2⟩
        have h6 : 0 ≤ x * (u x * p x) := by nlinarith [sq_nonneg (u x)]
        linarith [nonneg_of_mul_nonneg_right h6 hx0]⟩)
    simp only [Pi.mul_apply, h0] at h4
    nlinarith
  have hpos : 0 < u r := by
    by_contra hcon
    push Not at hcon
    have hc : ContinuousOn u (Icc a r) := fun s hs => (hT.hasDerivAt s hs.1).continuousAt.continuousWithinAt
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' h1 hc ⟨hcon, hu.le⟩
    exact h3 s hs hs0
  refine ⟨hpos, ?_⟩
  have h5 := h2 r (right_mem_Icc.2 h1)
  have hr0 := ha0.trans_le h1
  by_contra hcon
  push Not at hcon
  have h6 := mul_neg_of_pos_of_neg hpos (mul_neg_of_pos_of_neg hr0 hcon)
  nlinarith [sq_nonneg (u r)]

end HighWave

end PhyslibColdAtoms.Scattering
