/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import PhyslibColdAtoms.Scattering.RadialUnique

/-!
# A radial wave known only through its averages solves the radial equation

## Overview

Let `a` be continuous beyond `c` with `∫ a (τ'' - W τ) dr = 0` for every smooth `τ` that is zero
except on a bounded range beyond `c`. Then `a` has an absolutely continuous slope and `a'' = W a` at
almost every distance. Integrating `W a` twice gives a function with the same mean curvature, and a
continuous function without a mean curvature is a straight line.

## Key results

* `IsTest` : the functions `τ`.
* `exists_eq_line` : no mean curvature means a straight line.
* `exists_slope_of_average` : a mean curvature `g` is the curvature.
* `exists_radialSolution` : `a` solves the radial equation.
* `exists_radialSolution_ae` : a function that is only locally integrable agrees with a solution at almost
  every distance.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open scoped Topology Interval ContDiff

/-- A smooth function of the distance that is zero except on a bounded range beyond `c`. -/
structure IsTest (c : ℝ) (τ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ τ
  compact : HasCompactSupport τ
  beyond : tsupport τ ⊆ Ioi c

namespace IsTest

variable {c : ℝ} {τ φ : ℝ → ℝ}

lemma exists_range (h : IsTest c τ) : ∃ p q, c < p ∧ p < q ∧ ∀ x, x ∉ Ioo p q → τ x = 0 := by
  rcases (tsupport τ).eq_empty_or_nonempty with he | hne
  · exact ⟨c + 1, c + 2, by linarith, by linarith, fun x _ =>
      image_eq_zero_of_notMem_tsupport (by simp [he])⟩
  obtain ⟨p, hp, hp'⟩ := h.compact.isCompact.exists_isLeast hne
  obtain ⟨q, hq, hq'⟩ := h.compact.isCompact.exists_isGreatest hne
  have h1 : c < p := h.beyond hp
  have h2 : p ≤ q := hp' hq
  refine ⟨(c + p) / 2, q + 1, by linarith, by linarith, fun x hx => ?_⟩
  refine image_eq_zero_of_notMem_tsupport fun hx' => hx ⟨?_, ?_⟩
  · have : p ≤ x := hp' hx'
    linarith
  · have : x ≤ q := hq' hx'
    linarith

lemma of_range (hτ : ContDiff ℝ ∞ τ) {p q : ℝ} (hp : c < p) (h : ∀ x, x ∉ Icc p q → τ x = 0) :
    IsTest c τ := by
  have hs : tsupport τ ⊆ Icc p q := closure_minimal (fun x hx => by
    by_contra h1; exact hx (h x h1)) isClosed_Icc
  exact ⟨hτ, HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((subset_tsupport _).trans hs), fun x hx => hp.trans_le (hs hx).1⟩

lemma derivative (h : IsTest c τ) : IsTest c (deriv τ) :=
  ⟨(contDiff_infty_iff_deriv.1 h.smooth).2, h.compact.deriv,
    (tsupport_deriv_subset (𝕜 := ℝ)).trans h.beyond⟩

lemma sub (h : IsTest c τ) (h' : IsTest c φ) : IsTest c (fun x => τ x - φ x) :=
  ⟨h.smooth.sub h'.smooth, h.compact.sub h'.compact,
    (tsupport_sub τ φ).trans (union_subset h.beyond h'.beyond)⟩

lemma const_mul (h : IsTest c τ) (a : ℝ) : IsTest c (fun x => a * τ x) :=
  ⟨contDiff_const.mul h.smooth, h.compact.mul_left,
    (tsupport_mul_subset_right (f := fun _ => a)).trans h.beyond⟩

lemma hasDerivAt (h : IsTest c τ) (x : ℝ) : HasDerivAt τ (deriv τ x) x :=
  (h.smooth.differentiable (by simp) x).hasDerivAt

/-- The product with a locally integrable function is integrable. -/
lemma integrable_mul (h : IsTest c τ) {g : ℝ → ℝ} (hg : LocallyIntegrableOn g (Ioi c)) :
    Integrable fun x => g x * τ x := by
  obtain ⟨p, q, hp, hpq, h0⟩ := h.exists_range
  have h1 : IntegrableOn g (Icc p q) :=
    hg.integrableOn_compact_subset (fun x hx => hp.trans_le hx.1) isCompact_Icc
  have h2 : IntegrableOn (fun x => g x * τ x) (Icc p q) :=
    h1.mul_continuousOn h.smooth.continuous.continuousOn isCompact_Icc
  refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).1 h2
  by_contra h3
  exact hx (by simp only [h0 x fun h4 => h3 (Ioo_subset_Icc_self h4), mul_zero])

lemma integrable (h : IsTest c τ) : Integrable τ :=
  h.smooth.continuous.integrable_of_hasCompactSupport h.compact

/-- The integral of a product runs over the bounded range alone. -/
lemma integral_mul_eq {p q : ℝ} (hpq : p < q) (h0 : ∀ x, x ∉ Ioo p q → τ x = 0) (g : ℝ → ℝ) :
    ∫ x, g x * τ x = ∫ x in p..q, g x * τ x := by
  rw [intervalIntegral.integral_of_le hpq.le]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
  rw [h0 x fun h => hx (Ioo_subset_Ioc_self h), mul_zero]

/-- A test function with the integral zero is the slope of another one. -/
lemma exists_primitive (h : IsTest c φ) (h0 : ∫ x, φ x = 0) :
    ∃ τ, IsTest c τ ∧ deriv τ = φ := by
  obtain ⟨p, q, hp, hpq, hz⟩ := h.exists_range
  have hd : ∀ x, HasDerivAt (fun x => ∫ t in p..x, φ t) (φ x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (h.smooth.continuous.intervalIntegrable _ _)
      h.smooth.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
      h.smooth.continuous.continuousAt
  have he : deriv (fun x => ∫ t in p..x, φ t) = φ := funext fun x => (hd x).deriv
  refine ⟨fun x => ∫ t in p..x, φ t, of_range (p := p) (q := q) ?_ hp fun x hx => ?_, he⟩
  · exact contDiff_infty_iff_deriv.2 ⟨fun x => (hd x).differentiableAt, by rw [he]; exact h.smooth⟩
  · rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hx | hx
    · refine (intervalIntegral.integral_congr (g := fun _ => 0) fun t ht => ?_).trans (by simp)
      rw [uIcc_of_ge hx.le] at ht
      exact hz t fun h => h.1.not_ge ht.2
    · have h1 := integral_mul_eq hpq hz fun _ => 1
      simp only [one_mul, h0] at h1
      have h2 : ∫ t in q..x, φ t = 0 :=
        (intervalIntegral.integral_congr (g := fun _ => 0) fun t ht => by
          rw [uIcc_of_le hx.le] at ht
          exact hz t fun h => h.2.not_ge ht.1).trans (by simp)
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (h.smooth.continuous.intervalIntegrable p q) (h.smooth.continuous.intervalIntegrable q x),
        ← h1, h2, add_zero]

lemma exists_one (c : ℝ) : ∃ ρ, IsTest c ρ ∧ ∫ x, ρ x = 1 := by
  let b : ContDiffBump (c + 2) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  refine ⟨b.normed volume, ⟨b.contDiff_normed, b.hasCompactSupport_normed, ?_⟩, b.integral_normed⟩
  rw [b.tsupport_normed_eq, Real.closedBall_eq_Icc]
  intro x hx
  have : c + 2 - 1 ≤ x := hx.1
  rw [mem_Ioi]; linarith

end IsTest

variable {c : ℝ} {h g a : ℝ → ℝ}

/-- A function without a mean slope is constant at almost every distance. -/
lemma exists_eq_const_ae (hli : LocallyIntegrableOn h (Ioi c))
    (h0 : ∀ φ, IsTest c φ → ∫ x, φ x = 0 → ∫ x, h x * φ x = 0) : ∃ C, ∀ᵐ r, c < r → h r = C := by
  obtain ⟨ρ, hρ, hρ1⟩ := IsTest.exists_one c
  refine ⟨∫ x, h x * ρ x, ?_⟩
  set C := ∫ x, h x * ρ x with hC
  have hae : ∀ᵐ x, x ∈ Ioi c → h x - C = 0 := by
    refine isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hli.sub (locallyIntegrableOn_const C)) fun φ h1 h2 h3 => ?_
    have hφ : IsTest c φ := ⟨h1, h2, h3⟩
    have h4 := h0 _ (hφ.sub (hρ.const_mul (∫ x, φ x))) (by
      rw [integral_sub hφ.integrable (hρ.const_mul _).integrable, integral_const_mul, hρ1]; ring)
    have e1 : ∀ x, h x * (φ x - (∫ x, φ x) * ρ x) = h x * φ x - (∫ x, φ x) * (h x * ρ x) :=
      fun x => by ring
    simp only [e1] at h4
    rw [integral_sub (hφ.integrable_mul hli) ((hρ.integrable_mul hli).const_mul _),
      integral_const_mul, ← hC] at h4
    have e2 : ∀ x, φ x • (h x - C) = h x * φ x - C * φ x := fun x => by rw [smul_eq_mul]; ring
    simp only [e2]
    rw [integral_sub (hφ.integrable_mul hli) (hφ.integrable.const_mul _), integral_const_mul]
    linarith
  filter_upwards [hae] with x hx h6 using sub_eq_zero.1 (hx h6)

/-- Two continuous functions that agree at almost every distance agree everywhere. -/
lemma eq_of_ae_eq {f f' : ℝ → ℝ} (hf : ContinuousOn f (Ioi c)) (hf' : ContinuousOn f' (Ioi c))
    (h0 : ∀ᵐ r, c < r → f r = f' r) {r : ℝ} (hr : c < r) : f r = f' r :=
  Measure.eqOn_open_of_ae_eq (μ := volume) ((ae_restrict_iff' measurableSet_Ioi).2 h0) isOpen_Ioi hf hf' hr

/-- A function without a mean curvature is a straight line at almost every distance. -/
lemma exists_eq_line_ae (hli : LocallyIntegrableOn h (Ioi c))
    (h0 : ∀ τ, IsTest c τ → ∫ x, h x * deriv (deriv τ) x = 0) :
    ∃ A B : ℝ, ∀ᵐ r, c < r → h r = A + B * r := by
  obtain ⟨ρ, hρ, hρ1⟩ := IsTest.exists_one c
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = ∫ x, h x * deriv ρ x := ⟨_, rfl⟩
  -- the mean slope is the same everywhere
  have h1 : ∀ φ, IsTest c φ → ∫ x, h x * deriv φ x = κ * ∫ x, φ x := fun φ hφ => by
    obtain ⟨τ, hτ, hd⟩ := (hφ.sub (hρ.const_mul (∫ x, φ x))).exists_primitive (by
      rw [integral_sub hφ.integrable (hρ.const_mul _).integrable, integral_const_mul, hρ1]; ring)
    have h2 := h0 τ hτ
    have e1 : ∀ x, h x * deriv (deriv τ) x =
        h x * deriv φ x - (∫ x, φ x) * (h x * deriv ρ x) := fun x => by
      have h3 : HasDerivAt (fun x => φ x - (∫ x, φ x) * ρ x)
          (deriv φ x - (∫ x, φ x) * deriv ρ x) x :=
        (hφ.hasDerivAt x).sub ((hρ.hasDerivAt x).const_mul _)
      rw [hd, h3.deriv]; ring
    simp only [e1] at h2
    rw [integral_sub (hφ.derivative.integrable_mul hli) ((hρ.derivative.integrable_mul hli).const_mul _),
      integral_const_mul, ← hκ] at h2
    linarith
  obtain ⟨A, hA⟩ := exists_eq_const_ae (h := fun x => h x + κ * x)
    (hli.add ((continuous_const.mul continuous_id).continuousOn.locallyIntegrableOn measurableSet_Ioi)) fun φ hφ hφ0 => by
      obtain ⟨τ, hτ, rfl⟩ := hφ.exists_primitive hφ0
      have e1 : ∀ x, (h x + κ * x) * deriv τ x = h x * deriv τ x + κ * (x * deriv τ x) :=
        fun x => by ring
      simp only [e1]
      have hid : LocallyIntegrableOn (fun x : ℝ => x) (Ioi c) :=
        continuous_id.continuousOn.locallyIntegrableOn measurableSet_Ioi
      rw [integral_add (hτ.derivative.integrable_mul hli) ((hτ.derivative.integrable_mul hid).const_mul _),
        h1 τ hτ, integral_const_mul]
      have h3 : ∫ x, x * deriv τ x = -∫ x, τ x := by
        have h4 := integral_mul_deriv_eq_deriv_mul_of_integrable (u := fun x : ℝ => x) (v := τ)
          (u' := fun _ => 1) (v' := deriv τ) (fun x _ => hasDerivAt_id' x)
          (fun x _ => hτ.hasDerivAt x) (hτ.derivative.integrable_mul hid)
          (by simpa only [Pi.mul_def, one_mul] using hτ.integrable) (hτ.integrable_mul hid)
        simpa only [one_mul] using h4
      rw [h3]; ring
  refine ⟨A, -κ, ?_⟩
  filter_upwards [hA] with r h2 hr
  have := h2 hr; linarith

/-- A continuous function without a mean curvature is a straight line. -/
lemma exists_eq_line (hh : ContinuousOn h (Ioi c))
    (h0 : ∀ τ, IsTest c τ → ∫ x, h x * deriv (deriv τ) x = 0) :
    ∃ A B : ℝ, ∀ r, c < r → h r = A + B * r := by
  obtain ⟨A, B, hAB⟩ := exists_eq_line_ae (hh.locallyIntegrableOn (μ := volume) measurableSet_Ioi) h0
  exact ⟨A, B, fun r hr => eq_of_ae_eq hh (by fun_prop) hAB hr⟩

/-- **Every curvature has a function**: for a locally integrable `g` there is a function `Q` with an absolutely
continuous slope `P` and the curvature `g`, also on average. -/
theorem exists_curved (hgi : LocallyIntegrableOn g (Ioi c)) :
    ∃ Q P : ℝ → ℝ, (∀ r, c < r → HasDerivAt Q (P r) r) ∧
      (∀ x, c < x → ∀ y, c < y → AbsolutelyContinuousOnInterval P x y) ∧
      (∀ᵐ r, c < r → HasDerivAt P (g r) r) ∧
      (∀ x, c < x → ∀ y, c < y → P y - P x = ∫ t in x..y, g t) ∧
      ∀ τ, IsTest c τ → ∫ x, Q x * deriv (deriv τ) x = ∫ x, g x * τ x := by
  have hii : ∀ x, c < x → ∀ y, c < y → IntervalIntegrable g volume x y := fun x hx y hy =>
    (hgi.integrableOn_compact_subset (t := uIcc x y)
      (fun z hz => (lt_min hx hy).trans_le hz.1) isCompact_uIcc).intervalIntegrable
  obtain ⟨P, hP⟩ : ∃ P : ℝ → ℝ, P = fun x => ∫ t in (c + 1)..x, g t := ⟨_, rfl⟩
  have hb : c < c + 1 := by linarith
  have hPac : ∀ x, c < x → ∀ y, c < y → AbsolutelyContinuousOnInterval P x y := fun x hx y hy => by
    have h1 := (hii _ (lt_min (lt_min hx hy) hb) _ ((lt_min hx hy).trans_le
      ((min_le_left x y).trans (le_max_left x y)) |>.trans_le (le_max_left _ (c + 1)))
      ).absolutelyContinuousOnInterval_intervalIntegral (c := c + 1) (by
        rw [uIcc_of_le (((min_le_right _ _)).trans (le_max_right _ _))]
        exact ⟨min_le_right _ _, le_max_right _ _⟩)
    rw [hP]
    refine h1.mono (uIcc_subset_uIcc ?_ ?_) <;>
    · rw [uIcc_of_le (((min_le_right _ _)).trans (le_max_right _ _))]
      constructor
      · simp
      · simp
  have hPd : ∀ᵐ x, c < x → HasDerivAt P (g x) x := by
    have key : ∀ n : ℕ, ∀ᵐ x, x ∈ uIcc (c + ((n : ℝ) + 1)⁻¹) (c + 1 + n) → HasDerivAt P (g x) x := by
      intro n
      have h1 : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
      have h2 : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
      have h3 := (n.cast_nonneg (α := ℝ))
      filter_upwards [(hii (c + ((n : ℝ) + 1)⁻¹) (by linarith) (c + 1 + n)
        (by linarith)).ae_hasDerivAt_integral] with x hx hxm
      rw [hP]
      exact hx hxm (c + 1) (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, by linarith⟩)
    filter_upwards [ae_all_iff.2 key] with x hx hcx
    obtain ⟨n, hn⟩ := exists_nat_gt (max (x - c)⁻¹ (x - c))
    have h1 : 0 < x - c := sub_pos.2 hcx
    refine hx n ?_
    have h2 : ((n : ℝ) + 1)⁻¹ ≤ x - c := by
      rw [inv_le_comm₀ (by positivity) h1]
      linarith [(le_max_left _ _).trans_lt hn]
    have h3 := (le_max_right _ _).trans_lt hn
    rw [uIcc_of_le (by linarith)]
    exact ⟨by linarith, by linarith⟩
  have hPc : ∀ x, c < x → ContinuousAt P x := fun x hx =>
    ((hPac ((c + x) / 2) (by linarith) (x + 1) (by linarith)).continuousOn).continuousAt (by
      rw [uIcc_of_le (by linarith)]; exact Icc_mem_nhds (by linarith) (by linarith))
  have hPco : ContinuousOn P (Ioi c) := fun x hx => (hPc x hx).continuousWithinAt
  have hPii : ∀ x, c < x → ∀ y, c < y → IntervalIntegrable P volume x y := fun x hx y hy =>
    ContinuousOn.intervalIntegrable (hPco.mono fun z (hz : z ∈ uIcc x y) =>
      (lt_min hx hy).trans_le hz.1)
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ → ℝ, Q = fun x => ∫ t in (c + 1)..x, P t := ⟨_, rfl⟩
  have hQd : ∀ x, c < x → HasDerivAt Q (P x) x := fun x hx => by
    rw [hQ]
    exact intervalIntegral.integral_hasDerivAt_right (hPii _ hb _ hx)
      (hPco.stronglyMeasurableAtFilter isOpen_Ioi x hx) (hPc x hx)
  have hQc : ContinuousOn Q (Ioi c) := fun x hx => (hQd x hx).continuousAt.continuousWithinAt
  refine ⟨Q, P, hQd, hPac, hPd, fun x hx y hy => ?_, fun τ hτ => ?_⟩
  · rw [hP, ← intervalIntegral.integral_interval_sub_left (hii _ hb y hy) (hii _ hb x hx)]
  · obtain ⟨p, q, hp, hpq, hz⟩ := hτ.exists_range
    have hq := hp.trans hpq
    have hsub : ∀ x ∈ uIcc p q, c < x := fun x hx => (lt_min hp hq).trans_le hx.1
    have hout : ∀ x, x ∉ Icc p q → τ =ᶠ[𝓝 x] fun _ => 0 := fun x hx => by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy using
        hz y fun h => hy (Ioo_subset_Icc_self h)
    have hz1 : ∀ x, x ∉ Ioo p q → deriv τ x = 0 := by
      have h1 : EqOn (deriv τ) (fun _ => 0) (closure (Icc p q)ᶜ) :=
        EqOn.closure (fun x hx => by rw [(hout x hx).deriv_eq]; simp)
          hτ.derivative.smooth.continuous continuous_const
      intro x hx
      refine h1 ?_
      rw [closure_compl, interior_Icc]; exact hx
    have hz2 : ∀ x, x ∉ Ioo p q → deriv (deriv τ) x = 0 := by
      have h1 : EqOn (deriv (deriv τ)) (fun _ => 0) (closure (Icc p q)ᶜ) :=
        EqOn.closure (fun x hx => by
          have h2 : deriv τ =ᶠ[𝓝 x] fun _ => 0 := by
            filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy using
              hz1 y fun h => hy (Ioo_subset_Icc_self h)
          rw [h2.deriv_eq]; simp) hτ.derivative.derivative.smooth.continuous continuous_const
      intro x hx
      refine h1 ?_
      rw [closure_compl, interior_Icc]; exact hx
    have hτac : AbsolutelyContinuousOnInterval τ p q := absolutelyContinuous_of_hasDerivAt
      (fun x _ => hτ.hasDerivAt x) hτ.derivative.smooth.continuous.continuousOn
    have hτac' : AbsolutelyContinuousOnInterval (deriv τ) p q := absolutelyContinuous_of_hasDerivAt
      (fun x _ => hτ.derivative.hasDerivAt x) hτ.derivative.derivative.smooth.continuous.continuousOn
    have hQac : AbsolutelyContinuousOnInterval Q p q := absolutelyContinuous_of_hasDerivAt
      (fun x hx => hQd x (hsub x hx)) (hPco.mono hsub)
    have hnp : p ∉ Ioo p q := fun h => lt_irrefl _ h.1
    have hnq : q ∉ Ioo p q := fun h => lt_irrefl _ h.2
    -- by parts, twice
    have i1 : ∫ x, Q x * deriv (deriv τ) x = ∫ x, g x * τ x := by
      rw [IsTest.integral_mul_eq hpq hz2, IsTest.integral_mul_eq hpq hz,
        hQac.integral_mul_deriv_eq_deriv_mul hτac', hz1 p hnp, hz1 q hnq]
      have e1 : ∫ x in p..q, deriv Q x * deriv τ x = ∫ x in p..q, P x * deriv τ x :=
        intervalIntegral.integral_congr fun x hx => by
          simp only [(hQd x (hsub x hx)).deriv]
      rw [e1, (hPac p hp q hq).integral_mul_deriv_eq_deriv_mul hτac, hz p hnp, hz q hnq]
      have e2 : ∫ x in p..q, deriv P x * τ x = ∫ x in p..q, g x * τ x :=
        intervalIntegral.integral_congr_ae (by
          filter_upwards [hPd] with x hx hxm
          rw [(hx (hsub x (uIoc_subset_uIcc hxm))).deriv])
      rw [e2]; ring
    exact i1

/-- A function with the mean curvature `g` agrees at almost every distance with one that has a slope whose changes
are the integrals of `g`. -/
theorem exists_slope_of_average_ae (hai : LocallyIntegrableOn a (Ioi c)) (hgi : LocallyIntegrableOn g (Ioi c))
    (h0 : ∀ τ, IsTest c τ → ∫ x, a x * deriv (deriv τ) x = ∫ x, g x * τ x) :
    ∃ b b' : ℝ → ℝ, (∀ᵐ r, c < r → a r = b r) ∧ (∀ r, c < r → HasDerivAt b (b' r) r) ∧
      (∀ x, c < x → ∀ y, c < y → AbsolutelyContinuousOnInterval b' x y) ∧
      (∀ᵐ r, c < r → HasDerivAt b' (g r) r) ∧
      ∀ x, c < x → ∀ y, c < y → b' y - b' x = ∫ t in x..y, g t := by
  obtain ⟨Q, P, hQd, hPac, hPd, hPi, hQ⟩ := exists_curved hgi
  have hQc : ContinuousOn Q (Ioi c) := fun x hx => (hQd x hx).continuousAt.continuousWithinAt
  have hQi := hQc.locallyIntegrableOn (μ := volume) measurableSet_Ioi
  obtain ⟨A, B, hAB⟩ := exists_eq_line_ae (h := fun x => a x - Q x) (hai.sub hQi) fun τ hτ => by
    simp only [sub_mul]
    rw [integral_sub (hτ.derivative.derivative.integrable_mul hai) (hτ.derivative.derivative.integrable_mul hQi), hQ τ hτ,
      h0 τ hτ, sub_self]
  refine ⟨fun x => Q x + (A + B * x), fun x => P x + B, ?_, fun r hr => ?_, ?_, ?_, fun x hx y hy => ?_⟩
  · filter_upwards [hAB] with r h1 hr
    have := h1 hr; linarith
  · have h2 := (hQd r hr).add (((hasDerivAt_id' r).const_mul B).const_add A)
    rw [mul_one] at h2
    exact h2
  · exact fun x hx y hy => (hPac x hx y hy).add
      (absolutelyContinuous_of_hasDerivAt (fun z _ => hasDerivAt_const z B) continuousOn_const)
  · filter_upwards [hPd] with r hr hcr
    exact (hr hcr).add_const B
  · rw [← hPi x hx y hy]; ring

/-- **A continuous function with the mean curvature `g` has a slope whose changes are the integrals of
`g`.** -/
theorem exists_slope_of_average (ha : ContinuousOn a (Ioi c)) (hgi : LocallyIntegrableOn g (Ioi c))
    (h0 : ∀ τ, IsTest c τ → ∫ x, a x * deriv (deriv τ) x = ∫ x, g x * τ x) :
    ∃ a' : ℝ → ℝ, (∀ r, c < r → HasDerivAt a (a' r) r) ∧
      (∀ x, c < x → ∀ y, c < y → AbsolutelyContinuousOnInterval a' x y) ∧
      (∀ᵐ r, c < r → HasDerivAt a' (g r) r) ∧
      ∀ x, c < x → ∀ y, c < y → a' y - a' x = ∫ t in x..y, g t := by
  obtain ⟨b, b', h1, h2, h3, h4, h5⟩ := exists_slope_of_average_ae (ha.locallyIntegrableOn (μ := volume) measurableSet_Ioi) hgi h0
  have hb : ContinuousOn b (Ioi c) := fun x hx => (h2 x hx).continuousAt.continuousWithinAt
  refine ⟨b', fun r hr => (h2 r hr).congr_of_eventuallyEq ?_, h3, h4, h5⟩
  filter_upwards [lt_mem_nhds hr] with x hx using eq_of_ae_eq ha hb h1 hx

/-- **A continuous function that solves the radial equation on average solves it.** -/
theorem exists_radialSolution {W : ℝ → ℝ} (ha : ContinuousOn a (Ioi c))
    (hW : LocallyIntegrableOn W (Ioi c))
    (h0 : ∀ τ, IsTest c τ → ∫ x, a x * (deriv (deriv τ) x - W x * τ x) = 0) :
    ∃ a', RadialSolution W c a a' := by
  have hgi : LocallyIntegrableOn (fun x => W x * a x) (Ioi c) :=
    hW.mul_continuousOn ha isOpen_Ioi.isLocallyClosed
  obtain ⟨a', h1, h2, h3, -⟩ := exists_slope_of_average ha hgi fun τ hτ => by
    have h1 := h0 τ hτ
    have e3 : ∀ x, a x * (deriv (deriv τ) x - W x * τ x) = a x * deriv (deriv τ) x - W x * a x * τ x :=
      fun x => by ring
    simp only [e3] at h1
    rw [integral_sub (hτ.derivative.derivative.integrable_mul
      (ha.locallyIntegrableOn (μ := volume) measurableSet_Ioi)) (hτ.integrable_mul hgi)] at h1
    exact sub_eq_zero.1 h1
  exact ⟨a', h1, h2, h3⟩

/-- **A function that solves the radial equation on average agrees with a solution** at almost every distance, also
when it is only locally integrable. -/
theorem exists_radialSolution_ae {W : ℝ → ℝ} (ha : LocallyIntegrableOn a (Ioi c))
    (hW : LocallyIntegrableOn (fun x => W x * a x) (Ioi c))
    (h0 : ∀ τ, IsTest c τ → ∫ x, a x * (deriv (deriv τ) x - W x * τ x) = 0) :
    ∃ b b', (∀ᵐ r, c < r → a r = b r) ∧ RadialSolution W c b b' := by
  obtain ⟨b, b', h1, h2, h3, h4, -⟩ := exists_slope_of_average_ae ha hW fun τ hτ => by
    have h1 := h0 τ hτ
    have e3 : ∀ x, a x * (deriv (deriv τ) x - W x * τ x) = a x * deriv (deriv τ) x - W x * a x * τ x :=
      fun x => by ring
    simp only [e3] at h1
    rw [integral_sub (hτ.derivative.derivative.integrable_mul ha) (hτ.integrable_mul hW)] at h1
    exact sub_eq_zero.1 h1
  refine ⟨b, b', h1, h2, h3, ?_⟩
  filter_upwards [h1, h4] with r e1 e2 hr
  rw [← e1 hr]; exact e2 hr

end PhyslibColdAtoms.Scattering
