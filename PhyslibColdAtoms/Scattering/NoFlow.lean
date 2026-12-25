/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import PhyslibColdAtoms.Scattering.WeakRadial

/-!
# Nothing flows through the core or away to infinity

## Overview

Let `V(r)` have values in a Hilbert space and let `V'' = q V - b J D`, where `J` turns by a right angle. The
flow through the sphere at `r` is `⟪V, J V'⟫`, and between two spheres it changes by `b ∫ ⟪V, D⟫`. If `V` and
`D` are square integrable, `q` is bounded from below and `V` vanishes at the core, then `V'` is square
integrable, and there are spheres close to the core and far out where the flow is as small as you like. So
`∫ ⟪V, D⟫ = 0`. In `RadialFlight` the Hilbert space holds the functions of the time.

## Key results

* `exists_near_small`, `exists_far_small` : spheres with a small flow.
* `exists_vector_slope` : a function with a mean curvature has a slope.
* `integral_inner_eq_zero` : **nothing flows through the core or away to infinity**.

## Hypotheses

The equation holds on average, so `q` may jump. It is locally integrable beyond the core and bounded from
below, which covers `l(l+1)/r²` with a bounded potential.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open scoped Topology Interval

/-! ## A. Three functions of the distance -/

/-- An integrable function is small somewhere far out. -/
lemma exists_far_le {F : ℝ → ℝ} {a : ℝ} (hF : IntegrableOn F (Ioi a)) {ε : ℝ} (hε : 0 < ε) (N : ℝ) :
    ∃ y, a < y ∧ N < y ∧ F y ≤ ε := by
  by_contra! hcon
  have h1 : IntegrableOn (fun _ => ε) (Ioi (max a N)) := by
    refine Integrable.mono (hF.mono_set (Ioi_subset_Ioi (le_max_left _ _))) aestronglyMeasurable_const ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun y (hy : max a N < y) => ?_)
    have := hcon y ((le_max_left _ _).trans_lt hy) ((le_max_right _ _).trans_lt hy)
    rw [Real.norm_of_nonneg hε.le]
    exact this.le.trans (le_abs_self _)
  rw [integrableOn_const_iff] at h1
  simp [hε.ne'] at h1

section Three

variable {κ C : ℝ} {H A G : ℝ → ℝ} (hH0 : ∀ r, 0 ≤ H r) (hG0 : ∀ r, 0 ≤ G r)
  (cA : ContinuousOn A (Ioi κ)) (cG : ContinuousOn G (Ioi κ))
  (hH : ∀ r, κ < r → HasDerivAt H (2 * A r) r) (hAG : ∀ r, A r ^ 2 ≤ H r * G r)
  (hG : ∀ x, κ < x → ∀ y, x ≤ y → ∫ r in x..y, G r ≤ A y - A x + C)

include cA hH in
private lemma change_eq {x y : ℝ} (hx : κ < x) (hxy : x ≤ y) : H y - H x = ∫ r in x..y, 2 * A r := by
  have hs : uIcc x y ⊆ Ioi κ := fun r hr => by rw [uIcc_of_le hxy] at hr; exact hx.trans_le hr.1
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr => hH r (hs hr))
    ((continuousOn_const.mul (cA.mono hs)).intervalIntegrable)).symm

include cA hH hH0 hG0 cG hG in
/-- `G` has a finite integral far out. -/
private lemma far_integrable (hHi : IntegrableOn H (Ioi κ)) : IntegrableOn G (Ioi (κ + 1)) := by
  have hb : κ < κ + 1 := lt_add_one κ
  have cI : ∀ x y, κ < x → x ≤ y → IntervalIntegrable G volume x y := fun x y hx hxy =>
    (cG.mono fun r hr => by rw [uIcc_of_le hxy] at hr; exact hx.trans_le hr.1).intervalIntegrable
  have key : ∀ y, κ + 1 ≤ y → ∫ r in (κ + 1)..y, G r ≤ C - A (κ + 1) + 1 := by
    by_contra! hcon
    obtain ⟨y₀, hy, h1⟩ := hcon
    have h2 : ∀ y, y₀ ≤ y → 1 ≤ A y := fun y hyy => by
      have h3 := hG _ hb y (hy.trans hyy)
      have h4 := intervalIntegral.integral_add_adjacent_intervals (cI _ _ hb hy) (cI _ _ (hb.trans_le hy) hyy)
      have h5 := intervalIntegral.integral_nonneg (μ := volume) hyy fun r _ => hG0 r
      linarith
    have hy0 : κ < y₀ := hb.trans_le hy
    obtain ⟨y, -, h6, h7⟩ := exists_far_le hHi one_pos (y₀ + 1)
    have hyy : y₀ ≤ y := by linarith
    have h8 := change_eq cA hH hy0 hyy
    have h9 : ∫ _r in y₀..y, (2 : ℝ) ≤ ∫ r in y₀..y, 2 * A r := by
      refine intervalIntegral.integral_mono_on hyy (by simp) ((continuousOn_const.mul (cA.mono fun r hr => by
        rw [uIcc_of_le hyy] at hr; exact hy0.trans_le hr.1)).intervalIntegrable) fun r hr => ?_
      linarith [h2 r hr.1]
    rw [intervalIntegral.integral_const, smul_eq_mul] at h9
    linarith [hH0 y₀]
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (C - A (κ + 1) + 1) (κ + 1) (l := atTop) (b := id)
    (fun y => ?_) tendsto_id ?_
  · rcases le_total (κ + 1) y with h | h
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h).1 (cI _ _ hb h)
    · simp [Ioc_eq_empty_of_le h]
  · filter_upwards [eventually_ge_atTop (κ + 1)] with y hy
    refine le_trans (le_of_eq ?_) (key y hy)
    exact intervalIntegral.integral_congr fun r _ => Real.norm_of_nonneg (hG0 r)

include cA hH hH0 hG0 cG hG in
/-- Somewhere far out both are small. -/
lemma exists_far_small (hHi : IntegrableOn H (Ioi κ)) {ε : ℝ} (hε : 0 < ε) (N : ℝ) :
    ∃ y, κ < y ∧ N < y ∧ H y * G y ≤ ε ^ 2 := by
  have h1 := (hHi.mono_set (Ioi_subset_Ioi (by linarith : κ ≤ κ + 1))).add (far_integrable hH0 hG0 cA cG hH hG hHi)
  obtain ⟨y, h2, h3, h4⟩ := exists_far_le h1 hε N
  refine ⟨y, by linarith, h3, ?_⟩
  simp only [Pi.add_apply] at h4
  nlinarith [hH0 y, hG0 y]

include cA hH hH0 hG0 cG hG in
/-- `G` has a finite integral at the core. -/
private lemma near_integrable (h0 : Tendsto H (𝓝[>] κ) (𝓝 0)) : IntegrableOn G (Ioc κ (κ + 1)) := by
  have hb : κ < κ + 1 := lt_add_one κ
  have cI : ∀ x y, κ < x → x ≤ y → IntervalIntegrable G volume x y := fun x y hx hxy =>
    (cG.mono fun r hr => by rw [uIcc_of_le hxy] at hr; exact hx.trans_le hr.1).intervalIntegrable
  have key : ∀ x, κ < x → x ≤ κ + 1 → ∫ r in x..(κ + 1), G r ≤ A (κ + 1) + C + 1 := by
    by_contra! hcon
    obtain ⟨x₀, hx, hx1, h1⟩ := hcon
    have h2 : ∀ x, κ < x → x ≤ x₀ → A x ≤ -1 := fun x hxk hxx => by
      have h3 := hG _ hxk _ (hxx.trans hx1)
      have h4 := intervalIntegral.integral_add_adjacent_intervals (cI _ _ hxk hxx) (cI _ _ hx hx1)
      have h5 := intervalIntegral.integral_nonneg (μ := volume) hxx fun r _ => hG0 r
      linarith
    have h3 : ∀ᶠ x in 𝓝[>] κ, 2 * (x₀ - x) ≤ H x := by
      filter_upwards [Ioo_mem_nhdsGT hx] with x hxm
      have h8 := change_eq cA hH hxm.1 hxm.2.le
      have h9 : ∫ r in x..x₀, 2 * A r ≤ ∫ _r in x..x₀, (-2 : ℝ) := by
        refine intervalIntegral.integral_mono_on hxm.2.le ((continuousOn_const.mul (cA.mono fun r hr => by
          rw [uIcc_of_le hxm.2.le] at hr; exact hxm.1.trans_le hr.1)).intervalIntegrable) (by simp) fun r hr => ?_
        linarith [h2 r (hxm.1.trans_le hr.1) hr.2]
      rw [intervalIntegral.integral_const, smul_eq_mul] at h9
      linarith [hH0 x₀]
    have h4 : Tendsto (fun x => 2 * (x₀ - x)) (𝓝[>] κ) (𝓝 (2 * (x₀ - κ))) :=
      ((by fun_prop : Continuous fun x : ℝ => 2 * (x₀ - x)).tendsto κ).mono_left nhdsWithin_le_nhds
    have h5 := le_of_tendsto_of_tendsto h4 h0 h3
    linarith
  refine integrableOn_Ioc_of_intervalIntegral_norm_bounded_left (I := A (κ + 1) + C + 1) (l := atTop)
    (a := fun n : ℕ => κ + 1 / ((n : ℝ) + 1)) (a₀ := κ) (b := κ + 1) (fun n => ?_) ?_ ?_
  · have h1 : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).1 (cI _ _ (by linarith) (by linarith))
  · simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add κ
  · refine Eventually.of_forall fun n => ?_
    have h1 : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
    have h3 := key (κ + 1 / ((n : ℝ) + 1)) (by linarith) (by linarith)
    rw [intervalIntegral.integral_of_le (by linarith)] at h3
    refine le_trans (le_of_eq ?_) h3
    exact integral_congr_ae (ae_of_all _ fun r => Real.norm_of_nonneg (hG0 r))

include cA hH hH0 hG0 cG hG hAG in
/-- Somewhere close to the core their product is small. -/
lemma exists_near_small (h0 : Tendsto H (𝓝[>] κ) (𝓝 0)) {ε : ℝ} (hε : 0 < ε) {N : ℝ} (hN : κ < N) :
    ∃ x, κ < x ∧ x < N ∧ H x * G x ≤ ε ^ 2 := by
  have hi := near_integrable hH0 hG0 cA cG hH hG h0
  have hi' : IntervalIntegrable G volume κ (κ + 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).2 hi
  have hlim : Tendsto (fun x => ∫ r in κ..x, G r) (𝓝[>] κ) (𝓝 0) := by
    have h1 := (intervalIntegral.continuousOn_primitive_interval' hi' left_mem_uIcc) κ left_mem_uIcc
    rw [ContinuousWithinAt, intervalIntegral.integral_same, uIcc_of_le (by linarith)] at h1
    exact h1.mono_left (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT (by linarith)) Ioo_subset_Icc_self))
  obtain ⟨b, ⟨hb1, hb2⟩, hb3⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT (lt_min hN (lt_add_one κ)))
    (hlim.eventually_lt_const (half_pos hε))).exists
  have hbN := hb2.trans_le (min_le_left _ _)
  have hb4 := (hb2.trans_le (min_le_right _ _)).le
  obtain ⟨Γ, hΓ⟩ : ∃ Γ, Γ = ∫ r in κ..b, G r := ⟨_, rfl⟩
  rw [← hΓ] at hb3
  have hGi : IntervalIntegrable G volume κ b :=
    hi'.mono_set (by rw [uIcc_of_le hb1.le, uIcc_of_le (by linarith)]; exact Icc_subset_Icc_right hb4)
  have hΓ0 : 0 ≤ Γ := by rw [hΓ]; exact intervalIntegral.integral_nonneg hb1.le fun r _ => hG0 r
  have hδ : 0 < b - κ := sub_pos.2 hb1
  -- the largest value on the way in
  have cH : ContinuousOn H (Ioi κ) := fun r hr => (hH r hr).continuousAt.continuousWithinAt
  have hup : ∀ x, κ < x → x ≤ b → H x ≤ 4 * (b - κ) * Γ := by
    have cU : ContinuousOn (Function.update H κ 0) (Icc κ b) := by
      intro x hx
      rcases eq_or_lt_of_le hx.1 with rfl | hlt
      · rw [continuousWithinAt_update_same]
        exact h0.mono_left (nhdsWithin_mono _ fun y hy => lt_of_le_of_ne hy.1.1 (Ne.symm hy.2))
      · exact ((continuousAt_update_of_ne hlt.ne').2 (hH x hlt).continuousAt).continuousWithinAt
    obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hb1.le) cU
    have hle : ∀ x, κ < x → x ≤ b → H x ≤ Function.update H κ 0 m := fun x hx hxb => by
      have := hmax (show x ∈ Icc κ b from ⟨hx.le, hxb⟩)
      rwa [mem_ofPred_eq, Function.update_of_ne hx.ne'] at this
    intro x hx hxb
    rcases eq_or_lt_of_le hm.1 with rfl | hlt
    · refine (hle x hx hxb).trans ?_
      rw [Function.update_self]; positivity
    have hmm : Function.update H κ 0 m = H m := Function.update_of_ne hlt.ne' _ _
    rw [hmm] at hle
    refine (hle x hx hxb).trans ?_
    have h1 : ∀ᶠ y in 𝓝[>] κ, H m - (H m / 2 + 2 * (b - κ) * Γ) ≤ H y := by
      filter_upwards [Ioo_mem_nhdsGT hlt] with y hy
      have h2 := change_eq cA hH hy.1 hy.2.le
      have hs : uIcc y m ⊆ Ioi κ := fun r hr => by rw [uIcc_of_le hy.2.le] at hr; exact hy.1.trans_le hr.1
      have i1 : IntervalIntegrable (fun r => 2 * A r) volume y m :=
        (continuousOn_const.mul (cA.mono hs)).intervalIntegrable
      have i3 : IntervalIntegrable G volume y m := (cG.mono hs).intervalIntegrable
      have h3 : ∫ r in y..m, 2 * A r ≤ ∫ r in y..m, (H m / (2 * (b - κ)) + 2 * (b - κ) * G r) := by
        refine intervalIntegral.integral_mono_on hy.2.le i1 ((by simp : IntervalIntegrable (fun _ =>
          H m / (2 * (b - κ))) volume y m).add (i3.const_mul _)) fun r hr => ?_
        have h4 := hle r (hy.1.trans_le hr.1) (hr.2.trans hm.2)
        have h5 : H r / (2 * (b - κ)) ≤ H m / (2 * (b - κ)) := by gcongr
        have h6 : 2 * A r ≤ H r / (2 * (b - κ)) + 2 * (b - κ) * G r := by
          have h7 := hAG r
          have h8 : 0 ≤ H r / (2 * (b - κ)) := div_nonneg (hH0 r) (by positivity)
          have h9 : H r = H r / (2 * (b - κ)) * (2 * (b - κ)) := by field_simp
          have h10 : 0 ≤ 2 * (b - κ) * G r := mul_nonneg (by positivity) (hG0 r)
          refine (abs_le_of_sq_le_sq' ?_ (add_nonneg h8 h10)).2
          have : H r * G r = H r / (2 * (b - κ)) * (2 * (b - κ) * G r) := by field_simp
          nlinarith [sq_nonneg (H r / (2 * (b - κ)) - 2 * (b - κ) * G r)]
        linarith
      rw [intervalIntegral.integral_add (by simp) (i3.const_mul _), intervalIntegral.integral_const,
        smul_eq_mul] at h3
      have h7 := intervalIntegral.integral_const_mul (μ := volume) (a := y) (b := m) (2 * (b - κ)) G
      have h4 : ∫ r in y..m, G r ≤ Γ := by
        rw [hΓ]
        exact intervalIntegral.integral_mono_interval hy.1.le hy.2.le hm.2 (ae_of_all _ fun r => hG0 r) hGi
      have h5 : (m - y) * (H m / (2 * (b - κ))) ≤ H m / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
        nlinarith [hH0 m, hy.1, hm.2]
      have h6 : 2 * (b - κ) * ∫ r in y..m, G r ≤ 2 * (b - κ) * Γ := by gcongr
      linarith
    have h2 := ge_of_tendsto h0 h1
    linarith
  by_contra! hcon
  have h1 : ∀ x ∈ Ioo κ b, ε ^ 2 ≤ 4 * (b - κ) * Γ * G x := fun x hx =>
    (hcon x hx.1 (hx.2.trans hbN)).le.trans (mul_le_mul_of_nonneg_right (hup x hx.1 hx.2.le) (hG0 x))
  have h2 : ∫ _r in κ..b, ε ^ 2 ≤ ∫ r in κ..b, 4 * (b - κ) * Γ * G r :=
    intervalIntegral.integral_mono_on_of_le_Ioo hb1.le (by simp) (hGi.const_mul _) h1
  rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul, ← hΓ] at h2
  have h3 : ε ^ 2 ≤ 4 * Γ ^ 2 := by
    refine le_of_mul_le_mul_left (h2.trans (le_of_eq ?_)) hδ
    ring
  nlinarith

end Three

/-! ## B. Waves with values in a Hilbert space -/

/-- The change of a function that is bounded by an integral is the integral of its slope. -/
lemma sub_eq_integral_of_dominated {f f' g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hg : IntervalIntegrable g volume a b)
    (hd : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → |f y - f x| ≤ ∫ t in x..y, g t)
    (hf : ∀ᵐ r, r ∈ Icc a b → HasDerivAt f (f' r) r) : f b - f a = ∫ r in a..b, f' r := by
  have h1 := hg.absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc
  have key : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → |f y - f x| ≤ |(∫ t in a..y, g t) - ∫ t in a..x, g t| := by
    intro x hx y hy hxy
    have hs : ∀ z ∈ Icc a b, IntervalIntegrable g volume a z := fun z hz =>
      hg.mono_set (by rw [uIcc_of_le hz.1, uIcc_of_le hab]; exact Icc_subset_Icc_right hz.2)
    rw [intervalIntegral.integral_interval_sub_left (hs y hy) (hs x hx)]
    exact (hd x hx y hy hxy).trans (le_abs_self _)
  have h2 : AbsolutelyContinuousOnInterval f a b := by
    refine squeeze_zero' (Eventually.of_forall fun E => Finset.sum_nonneg fun _ _ => dist_nonneg) ?_ h1
    have hm : AbsolutelyContinuousOnInterval.disjWithin a b ∈
        AbsolutelyContinuousOnInterval.totalLengthFilter ⊓ 𝓟 (AbsolutelyContinuousOnInterval.disjWithin a b) :=
      mem_inf_of_right (mem_principal_self _)
    filter_upwards [hm] with E hE
    refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨h3, h4⟩ := hE.1 i hi
    rw [uIcc_of_le hab] at h3 h4
    rcases le_total (E.2 i).1 (E.2 i).2 with h | h
    · rw [dist_comm, dist_comm (∫ _ in _.._, _), Real.dist_eq, Real.dist_eq]
      exact key _ h3 _ h4 h
    · rw [Real.dist_eq, Real.dist_eq]
      exact key _ h4 _ h3 h
  rw [← h2.integral_deriv_eq_sub]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hf] with r hr hrm
  exact (hr (by have := uIoc_subset_uIcc hrm; rwa [uIcc_of_le hab] at this)).deriv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {κ : ℝ}

lemma IsTest.integrable_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {κ : ℝ} {τ : ℝ → ℝ}
    (h : IsTest κ τ) {g : ℝ → F} (hg : LocallyIntegrableOn g (Ioi κ)) :
    Integrable fun x => τ x • g x := by
  obtain ⟨p, q, hp, hpq, h0⟩ := h.exists_range
  have h1 : IntegrableOn g (Icc p q) :=
    hg.integrableOn_compact_subset (fun x hx => hp.trans_le hx.1) isCompact_Icc
  have h2 : IntegrableOn (fun x => τ x • g x) (Icc p q) :=
    h1.continuousOn_smul h.smooth.continuous.continuousOn isCompact_Icc
  refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).1 h2
  by_contra h3
  exact hx (by simp only [h0 x fun h4 => h3 (Ioo_subset_Icc_self h4), zero_smul])

/-- A primitive of a locally integrable function. -/
lemma exists_primitive_vector {g : ℝ → E} (hg : LocallyIntegrableOn g (Ioi κ)) :
    ∃ P : ℝ → E, ContinuousOn P (Ioi κ) ∧ (∀ᵐ r, κ < r → HasDerivAt P (g r) r) ∧
      ∀ x, κ < x → ∀ y, κ < y → IntervalIntegrable g volume x y ∧ P y - P x = ∫ t in x..y, g t := by
  have hb : κ < κ + 1 := lt_add_one κ
  have hii : ∀ x, κ < x → ∀ y, κ < y → IntervalIntegrable g volume x y := fun x hx y hy =>
    (hg.integrableOn_compact_subset (t := uIcc x y)
      (fun z (hz : z ∈ uIcc x y) => (lt_min hx hy).trans_le hz.1) isCompact_uIcc).intervalIntegrable
  obtain ⟨P, hP⟩ : ∃ P : ℝ → E, P = fun x => ∫ t in (κ + 1)..x, g t := ⟨_, rfl⟩
  refine ⟨P, ?_, ?_, fun x hx y hy => ⟨hii x hx y hy, by
    rw [hP]; exact intervalIntegral.integral_interval_sub_left (hii _ hb y hy) (hii _ hb x hx)⟩⟩
  · intro x hx
    obtain ⟨p, hp1, hp2⟩ := exists_between (lt_min hx hb)
    have hp3 := hp2.trans_le (min_le_right _ _)
    have hp4 := hp2.trans_le (min_le_left _ _)
    have h1 := le_max_left x (κ + 1)
    have h2 := le_max_right x (κ + 1)
    have hpm : p ≤ max x (κ + 1) + 1 := by linarith
    have h3 := intervalIntegral.continuousOn_primitive_interval' (hii p hp1 (max x (κ + 1) + 1)
      (hp1.trans_le hpm)) (a := κ + 1) (by
        rw [uIcc_of_le hpm]; exact ⟨hp3.le, by linarith⟩)
    rw [hP]
    rw [uIcc_of_le hpm] at h3
    exact (h3.continuousAt (Icc_mem_nhds hp4 (by linarith))).continuousWithinAt
  · have key : ∀ n : ℕ, ∀ᵐ x, x ∈ uIcc (κ + ((n : ℝ) + 1)⁻¹) (κ + 1 + n) → HasDerivAt P (g x) x := by
      intro n
      have h1 : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
      have h2 : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
      have h3 := (n.cast_nonneg (α := ℝ))
      filter_upwards [(hii (κ + ((n : ℝ) + 1)⁻¹) (by linarith) (κ + 1 + n)
        (by linarith)).ae_hasDerivAt_integral] with x hx hxm
      rw [hP]
      exact hx hxm (κ + 1) (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, by linarith⟩)
    filter_upwards [ae_all_iff.2 key] with x hx hcx
    obtain ⟨n, hn⟩ := exists_nat_gt (max (x - κ)⁻¹ (x - κ))
    have h1 : 0 < x - κ := sub_pos.2 hcx
    refine hx n ?_
    have h2 : ((n : ℝ) + 1)⁻¹ ≤ x - κ := by
      rw [inv_le_comm₀ (by positivity) h1]
      linarith [(le_max_left _ _).trans_lt hn]
    have h3 := (le_max_right _ _).trans_lt hn
    rw [uIcc_of_le (by linarith)]
    exact ⟨by linarith, by linarith⟩

/-- **A continuous function with values in a Hilbert space and with the mean curvature `g` has a slope
whose changes are the integrals of `g`.** -/
theorem exists_vector_slope {a g : ℝ → E} (ha : ContinuousOn a (Ioi κ)) (hg : LocallyIntegrableOn g (Ioi κ))
    (h0 : ∀ τ, IsTest κ τ → ∫ x, deriv (deriv τ) x • a x = ∫ x, τ x • g x) :
    ∃ W : ℝ → E, ContinuousOn W (Ioi κ) ∧ (∀ r, κ < r → HasDerivAt a (W r) r) ∧
      (∀ᵐ r, κ < r → HasDerivAt W (g r) r) ∧
      ∀ x, κ < x → ∀ y, κ < y → IntervalIntegrable g volume x y ∧ W y - W x = ∫ t in x..y, g t := by
  have hb : κ < κ + 1 := lt_add_one κ
  obtain ⟨P, hPc, hPd, hPs⟩ := exists_primitive_vector hg
  obtain ⟨J, hJc, -, hJs⟩ := exists_primitive_vector (hPc.locallyIntegrableOn (μ := volume) measurableSet_Ioi)
  have hJd : ∀ r, κ < r → HasDerivAt J (P r) r := fun r hr => by
    have h1 : HasDerivAt (fun x => J (κ + 1) + ∫ t in (κ + 1)..x, P t) (P r) r :=
      (intervalIntegral.integral_hasDerivAt_right (hJs _ hb _ hr).1
        (hPc.stronglyMeasurableAtFilter isOpen_Ioi r hr) (hPc.continuousAt (Ioi_mem_nhds hr))).const_add _
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hr] with x hx
    rw [← (hJs _ hb x hx).2]; abel
  obtain ⟨B, hB⟩ : ∃ B : E, B = a (κ + 2) - a (κ + 1) - (J (κ + 2) - J (κ + 1)) := ⟨_, rfl⟩
  -- along every direction of the space
  have hline : ∀ (v : E), ∃ S A : ℝ, ∀ r, κ < r → inner ℝ v (a r) - inner ℝ v (J r) = A + S * r := by
    intro v
    have h1 : ContinuousOn (fun x => inner ℝ v (a x)) (Ioi κ) := continuousOn_const.inner ha
    have h2 : LocallyIntegrableOn (fun x => inner ℝ v (g x)) (Ioi κ) := fun x hx => by
      obtain ⟨s, hs, hs'⟩ := hg x hx
      exact ⟨s, hs, (innerSL ℝ v).integrable_comp hs'⟩
    obtain ⟨s, hs1, -, -, hs4⟩ := exists_slope_of_average h1 h2 fun τ hτ => by
      have h3 := congrArg (innerSL ℝ v) (h0 τ hτ)
      rw [← ContinuousLinearMap.integral_comp_comm _ (hτ.derivative.derivative.integrable_smul
        (ha.locallyIntegrableOn measurableSet_Ioi)), ← ContinuousLinearMap.integral_comp_comm _
        (hτ.integrable_smul hg)] at h3
      simpa only [map_smul, innerSL_apply_apply, smul_eq_mul, mul_comm] using h3
    obtain ⟨S, hS⟩ : ∃ S, S = s (κ + 1) - inner ℝ v (P (κ + 1)) := ⟨_, rfl⟩
    have h4 : ∀ x, κ < x → s x = inner ℝ v (P x) + S := fun x hx => by
      have h5 := hs4 _ hb x hx
      have h6 : inner ℝ v (P x) - inner ℝ v (P (κ + 1)) = ∫ t in (κ + 1)..x, inner ℝ v (g t) := by
        rw [← inner_sub_right, (hPs _ hb x hx).2]
        exact ((innerSL ℝ v).intervalIntegral_comp_comm (hPs _ hb x hx).1).symm
      linarith
    obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun r => inner ℝ v (a r) - inner ℝ v (J r) - S * r := ⟨_, rfl⟩
    have hfd : ∀ r ∈ Ioi κ, HasDerivAt f 0 r := fun r hr => by
      have h5 : HasDerivAt (fun r => inner ℝ v (J r)) (inner ℝ v (P r)) r :=
        (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt r (hJd r hr)
      have h6 := ((hs1 r hr).sub h5).sub ((hasDerivAt_id' r).const_mul S)
      rw [hf]
      refine h6.congr_deriv ?_
      rw [h4 r hr]; ring
    refine ⟨S, f (κ + 1), fun r hr => ?_⟩
    have h7 : f r = f (κ + 1) := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun r hr => (hfd r hr).differentiableAt.differentiableWithinAt) (fun r hr => (hfd r hr).deriv) hr hb
    rw [← h7, hf]; ring
  have key : ∀ r, κ < r → a r = J r + (a (κ + 1) - J (κ + 1) - (κ + 1) • B) + r • B := by
    intro r hr
    refine ext_inner_left ℝ fun v => ?_
    obtain ⟨S, A, hS⟩ := hline v
    have h1 := hS r hr
    have h2 := hS _ hb
    have h3 := hS (κ + 2) (by linarith)
    have h4 : inner ℝ v B = S := by
      rw [hB]; simp only [inner_sub_right]; linarith
    simp only [inner_add_right, inner_sub_right, inner_smul_right, h4]
    linarith
  refine ⟨fun x => P x + B, hPc.add continuousOn_const, fun r hr => ?_, ?_, fun x hx y hy => ⟨(hPs x hx y hy).1, ?_⟩⟩
  · have h1 : HasDerivAt (fun r => J r + (a (κ + 1) - J (κ + 1) - (κ + 1) • B) + r • B) (P r + B) r := by
      have h2 := ((hJd r hr).add_const (a (κ + 1) - J (κ + 1) - (κ + 1) • B)).add
        ((hasDerivAt_id' r).smul_const B)
      rwa [one_smul] at h2
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hr] with x hx using key x hx
  · filter_upwards [hPd] with r hr hcr
    exact (hr hcr).add_const B
  · rw [← (hPs x hx y hy).2]; exact add_sub_add_right_eq_sub _ _ _

/-- The product rule for the wave and its slope. -/
private lemma inner_slope {V W g : ℝ → E} (L : E →L[ℝ] E) (hWc : ContinuousOn W (Ioi κ))
    (hV : ∀ r, κ < r → HasDerivAt V (W r) r) (hW : ∀ᵐ r, κ < r → HasDerivAt W (g r) r)
    (hg : ∀ x, κ < x → ∀ y, κ < y → IntervalIntegrable g volume x y ∧ W y - W x = ∫ t in x..y, g t)
    {x y : ℝ} (hx : κ < x) (hxy : x ≤ y) :
    IntervalIntegrable (fun r => inner ℝ (V r) (L (g r))) volume x y ∧
      inner ℝ (V y) (L (W y)) - inner ℝ (V x) (L (W x)) =
        ∫ r in x..y, (inner ℝ (W r) (L (W r)) + inner ℝ (V r) (L (g r))) := by
  have hs : ∀ r ∈ Icc x y, κ < r := fun r hr => hx.trans_le hr.1
  have hVc : ContinuousOn V (Ioi κ) := fun r hr => (hV r hr).continuousAt.continuousWithinAt
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (hVc.mono hs)
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (hWc.mono hs)
  obtain ⟨M, hM⟩ : ∃ M, M = max M₁ M₂ := ⟨_, rfl⟩
  have b1 : ∀ r ∈ Icc x y, ‖V r‖ ≤ M := fun r hr => (hM₁ r hr).trans (hM ▸ le_max_left _ _)
  have b2 : ∀ r ∈ Icc x y, ‖W r‖ ≤ M := fun r hr => (hM₂ r hr).trans (hM ▸ le_max_right _ _)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (b1 x (left_mem_Icc.2 hxy))
  have hgi := (hg x hx y (hs y (right_mem_Icc.2 hxy))).1
  have hLg : IntervalIntegrable (fun r => L (g r)) volume x y :=
    ⟨L.integrable_comp hgi.1, L.integrable_comp hgi.2⟩
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hxy] at hLg ⊢
    refine Integrable.mono' (hLg.norm.const_mul M) (((hVc.mono fun r hr => hs r (Ioc_subset_Icc_self hr)).aestronglyMeasurable
      measurableSet_Ioc).inner hLg.aestronglyMeasurable) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun r hr => ?_)
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (b1 r (Ioc_subset_Icc_self hr)) (norm_nonneg _))
  have hdom : IntervalIntegrable (fun r => ‖L‖ * M * (M + ‖g r‖)) volume x y :=
    ((by simp : IntervalIntegrable (fun _ => M) volume x y).add hgi.norm).const_mul _
  refine sub_eq_integral_of_dominated (f := fun r => inner ℝ (V r) (L (W r))) hxy hdom (fun s hs' t ht hst => ?_) ?_
  · have c1 : V t - V s = ∫ r in s..t, W r :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr => hV r (hs r ⟨hs'.1.trans (by
        rw [uIcc_of_le hst] at hr; exact hr.1), (by rw [uIcc_of_le hst] at hr; exact hr.2.trans ht.2)⟩))
        ((hWc.mono fun r hr => by rw [uIcc_of_le hst] at hr; exact (hs s hs').trans_le hr.1).intervalIntegrable)).symm
    have c2 : ‖V t - V s‖ ≤ ∫ _r in s..t, M := by
      rw [c1]
      refine intervalIntegral.norm_integral_le_of_norm_le hst (ae_of_all _ fun r hr => ?_) (by simp)
      exact b2 r ⟨hs'.1.trans hr.1.le, hr.2.trans ht.2⟩
    have hgs := (hg s (hs s hs') t (hs t ht)).1
    have c3 : ‖W t - W s‖ ≤ ∫ r in s..t, ‖g r‖ := by
      rw [(hg s (hs s hs') t (hs t ht)).2]
      exact intervalIntegral.norm_integral_le_integral_norm hst
    have c4 : inner ℝ (V t) (L (W t)) - inner ℝ (V s) (L (W s)) =
        inner ℝ (V t - V s) (L (W t)) + inner ℝ (V s) (L (W t - W s)) := by
      rw [inner_sub_left, map_sub, inner_sub_right]; ring
    rw [c4, intervalIntegral.integral_const_mul, intervalIntegral.integral_add (by simp) hgs.norm]
    have c5 : |inner ℝ (V t - V s) (L (W t))| ≤ (∫ _r in s..t, M) * (‖L‖ * M) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul c2 ((L.le_opNorm _).trans (by gcongr; exact b2 t ht))
        (norm_nonneg _) ((norm_nonneg _).trans c2))
    have c6 : |inner ℝ (V s) (L (W t - W s))| ≤ M * (‖L‖ * ∫ r in s..t, ‖g r‖) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul (b1 s hs') ((L.le_opNorm _).trans (by gcongr))
        (norm_nonneg _) hM0)
    refine (abs_add_le _ _).trans ((add_le_add c5 c6).trans (le_of_eq (by ring)))
  · filter_upwards [hW] with r hr hrm
    exact ((hV r (hs r hrm)).inner ℝ (L.hasFDerivAt.comp_hasDerivAt r (hr (hs r hrm)))).congr_deriv (add_comm _ _)

/-- **Nothing flows through the core or away to infinity.** Let `V'' = q V - b J D` on average beyond `κ`,
where `J` turns by a right angle, `q` is bounded from below, `V → 0` at `κ`, and `V` and `D` are square
integrable. Then `∫ ⟪V, D⟫ = 0`. If `D` is the rate of change of `V` this says that `∫ ‖V‖²` stays the
same. -/
theorem integral_inner_eq_zero {b B : ℝ} (hb : b ≠ 0) {q : ℝ → ℝ} (hq : LocallyIntegrableOn q (Ioi κ))
    (hB : ∀ r, κ < r → -B ≤ q r) {J : E →L[ℝ] E} (hJ : ∀ v, inner ℝ v (J v) = 0) (hJJ : ∀ v, J (J v) = -v)
    (hJn : ∀ v, ‖J v‖ = ‖v‖) {V D : ℝ → E} (hV : ContinuousOn V (Ioi κ)) (hD : ContinuousOn D (Ioi κ))
    (h0 : Tendsto V (𝓝[>] κ) (𝓝 0)) (hV2 : IntegrableOn (fun r => ‖V r‖ ^ 2) (Ioi κ))
    (hD2 : IntegrableOn (fun r => ‖D r‖ ^ 2) (Ioi κ))
    (he : ∀ τ, IsTest κ τ → ∫ r, deriv (deriv τ) r • V r = ∫ r, τ r • (q r • V r - b • J (D r))) :
    ∫ r in Ioi κ, inner ℝ (V r) (D r) = 0 := by
  have hJD : ContinuousOn (fun r => b • J (D r)) (Ioi κ) := continuousOn_const.smul (J.continuous.comp_continuousOn hD)
  have hg : LocallyIntegrableOn (fun r => q r • V r - b • J (D r)) (Ioi κ) :=
    (LocallyIntegrableOn.smul_continuousOn isOpen_Ioi.isLocallyClosed hq hV).sub (hJD.locallyIntegrableOn measurableSet_Ioi)
  obtain ⟨W, hWc, hVd, hWd, hWs⟩ := exists_vector_slope hV hg he
  have cs := fun (L : E →L[ℝ] E) {x y : ℝ} (hx : κ < x) (hxy : x ≤ y) => inner_slope L hWc hVd hWd hWs hx hxy
  have cII : ∀ {f : ℝ → ℝ}, ContinuousOn f (Ioi κ) → ∀ {x y : ℝ}, κ < x → x ≤ y → IntervalIntegrable f volume x y :=
    fun hf x y hx hxy => (hf.mono fun r hr => by rw [uIcc_of_le hxy] at hr; exact hx.trans_le hr.1).intervalIntegrable
  obtain ⟨K, hK⟩ : ∃ K : ℝ → ℝ, K = fun r => (|B| + |b|) * (‖V r‖ ^ 2 + ‖D r‖ ^ 2) := ⟨_, rfl⟩
  have hK0 : ∀ r, 0 ≤ K r := fun r => by rw [hK]; positivity
  have hKi : IntegrableOn K (Ioi κ) := by rw [hK]; exact (hV2.add hD2).const_mul _
  have hKx : ∀ x, κ < x → ∀ y, x ≤ y → IntervalIntegrable K volume x y := fun x hx y hxy =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).2 (hKi.mono_set fun r hr => hx.trans hr.1)
  have hlow : ∀ r, κ < r → -K r ≤ inner ℝ (V r) (q r • V r - b • J (D r)) := fun r hr => by
    rw [inner_sub_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
    have h1 : b * inner ℝ (V r) (J (D r)) ≤ |b| * (‖V r‖ ^ 2 + ‖D r‖ ^ 2) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) (abs_nonneg _)
      rw [hJn]
      nlinarith [sq_nonneg (‖V r‖ - ‖D r‖), sq_nonneg ‖V r‖, sq_nonneg ‖D r‖]
    have h2 : -(|B| * ‖V r‖ ^ 2) ≤ q r * ‖V r‖ ^ 2 := by
      rw [← neg_mul]
      exact mul_le_mul_of_nonneg_right ((neg_le_neg (le_abs_self B)).trans (hB r hr)) (sq_nonneg _)
    have h3 : 0 ≤ |B| * ‖D r‖ ^ 2 := by positivity
    rw [hK]
    dsimp only
    linarith
  have cA : ContinuousOn (fun r => inner ℝ (V r) (W r)) (Ioi κ) := hV.inner hWc
  have cG : ContinuousOn (fun r => ‖W r‖ ^ 2) (Ioi κ) := hWc.norm.pow 2
  have hH : ∀ r, κ < r → HasDerivAt (fun r => ‖V r‖ ^ 2) (2 * inner ℝ (V r) (W r)) r := fun r hr => (hVd r hr).norm_sq
  have hH0 : ∀ r, 0 ≤ ‖V r‖ ^ 2 := fun r => sq_nonneg _
  have hG0 : ∀ r, 0 ≤ ‖W r‖ ^ 2 := fun r => sq_nonneg _
  have hAG : ∀ r, inner ℝ (V r) (W r) ^ 2 ≤ ‖V r‖ ^ 2 * ‖W r‖ ^ 2 := fun r => by
    rw [← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  have hG : ∀ x, κ < x → ∀ y, x ≤ y → ∫ r in x..y, ‖W r‖ ^ 2 ≤
      inner ℝ (V y) (W y) - inner ℝ (V x) (W x) + ∫ r in Ioi κ, K r := fun x hx y hxy => by
    obtain ⟨i1, e1⟩ := cs (ContinuousLinearMap.id ℝ E) hx hxy
    simp only [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq] at i1 e1
    rw [e1, intervalIntegral.integral_add (cII cG hx hxy) i1]
    have h1 : ∫ r in x..y, -K r ≤ ∫ r in x..y, inner ℝ (V r) (q r • V r - b • J (D r)) :=
      intervalIntegral.integral_mono_on hxy (hKx x hx y hxy).neg i1 fun r hr => hlow r (hx.trans_le hr.1)
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_of_le hxy] at h1
    have h2 : ∫ r in Ioc x y, K r ≤ ∫ r in Ioi κ, K r :=
      setIntegral_mono_set hKi (ae_of_all _ hK0) (ae_of_all _ fun r (hr : r ∈ Ioc x y) => hx.trans hr.1)
    linarith
  have h0' : Tendsto (fun r => ‖V r‖ ^ 2) (𝓝[>] κ) (𝓝 0) := by simpa using (h0.norm.pow 2)
  -- the flow through a sphere
  have hflow : ∀ x, κ < x → ∀ y, x ≤ y → inner ℝ (V y) (J (W y)) - inner ℝ (V x) (J (W x)) =
      b * ∫ r in x..y, inner ℝ (V r) (D r) := fun x hx y hxy => by
    rw [(cs J hx hxy).2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ => ?_
    simp only [hJ, map_sub, map_smul, hJJ, smul_neg, sub_neg_eq_add, inner_add_right, inner_smul_right]
    ring
  have hsmall : ∀ r ε, 0 < ε → ‖V r‖ ^ 2 * ‖W r‖ ^ 2 ≤ ε ^ 2 → |inner ℝ (V r) (J (W r))| ≤ ε := fun r ε hε h => by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hJn]
    rw [← mul_pow] at h
    exact le_of_sq_le_sq h hε.le
  have hVD : IntegrableOn (fun r => inner ℝ (V r) (D r)) (Ioi κ) := by
    refine Integrable.mono' (hV2.add hD2) ((hV.inner hD).aestronglyMeasurable measurableSet_Ioi) (ae_of_all _ fun r => ?_)
    refine (abs_real_inner_le_norm _ _).trans ?_
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖V r‖ - ‖D r‖), sq_nonneg ‖V r‖, sq_nonneg ‖D r‖]
  have hε : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose x hx1 hx2 hx3 using fun n : ℕ => exists_near_small hH0 hG0 cA cG hH hAG hG h0' (hε n)
    (N := κ + 1 / ((n : ℝ) + 1)) (by linarith [hε n])
  choose y hy1 hy2 hy3 using fun n : ℕ => exists_far_small hH0 hG0 cA cG hH hG hV2 (hε n) (κ + 1 + n)
  have hle1 : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
  have hxy : ∀ n, x n ≤ y n := fun n => by linarith [hx2 n, hy2 n, hle1 n, n.cast_nonneg (α := ℝ)]
  have hlx : Tendsto x atTop (𝓝 κ) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun n => (hx1 n).le) (fun n => (hx2 n).le)
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add κ
  have hly : Tendsto y atTop atTop :=
    tendsto_atTop_mono (fun n => (hy2 n).le) (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  have hcov : AECover (volume.restrict (Ioi κ)) atTop fun n => Ioc (x n) (y n) :=
    { ae_eventually_mem := (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun r hr => by
        filter_upwards [hlx.eventually_lt_const hr, hly.eventually_ge_atTop r] with n h1 h2 using ⟨h1, h2⟩)
      measurableSet := fun n => measurableSet_Ioc }
  have hlim := hcov.integral_tendsto_of_countably_generated hVD
  have hlim2 : Tendsto (fun n => b * ∫ r in Ioc (x n) (y n), inner ℝ (V r) (D r) ∂(volume.restrict (Ioi κ))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n : ℕ => 2 * (1 / ((n : ℝ) + 1))) (fun n => ?_)
      (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ))
    rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_self_of_subset_left (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (hx1 n).le)),
      ← intervalIntegral.integral_of_le (hxy n), ← hflow _ (hx1 n) _ (hxy n), Real.norm_eq_abs]
    have h1 := hsmall _ _ (hε n) (hx3 n)
    have h2 := hsmall _ _ (hε n) (hy3 n)
    exact (abs_sub _ _).trans (by linarith)
  exact (mul_eq_zero.1 (tendsto_nhds_unique (hlim.const_mul b) hlim2)).resolve_left hb

end PhyslibColdAtoms.Scattering
