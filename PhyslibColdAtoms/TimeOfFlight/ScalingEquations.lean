/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# The scaling equations of a released condensate

## Overview

A condensate in the Thomas-Fermi regime that is released from a trap with frequencies `ωᵢ` keeps its
shape, and its length along axis `i` grows by a factor `bᵢ(t)` with

`b̈ᵢ = ωᵢ² / (bᵢ ∏ⱼ bⱼ)`, `bᵢ(0) = 1`, `ḃᵢ(0) = 0`.

Why these are the equations is the subject of `TimeOfFlight/CondensateExpansion`. This file is about
their solution, in any number of dimensions. No smallness of an aspect ratio is assumed.

## Key results

* `exists_isScaling`, `IsScaling.unique` : there is one solution, and it exists for all times.
* `IsScaling.sum_sq_eq` : energy, `∑ (ḃᵢ/ωᵢ)² = 2 (1 - 1/∏ bⱼ)`.
* `IsScaling.exists_velocity` : the expansion speeds settle, `ḃᵢ → vᵢ > 0` and `bᵢ/t → vᵢ`, with
  `∑ (vᵢ/ωᵢ)² = 2`.
* `IsScaling.inversion` : **the aspect ratio inverts**. If `ωⱼ < ωᵢ`, the cloud starts out shorter along
  `i`, the two lengths `bᵢ/ωᵢ` and `bⱼ/ωⱼ` are equal at exactly one time, and from then on the cloud
  is longer along `i`. `IsScaling.limit_ratio` : their ratio tends to a limit above one.
* `IsScaling.speed_div_mono` : the speeds `ḃᵢ/ωᵢ` are ordered like the frequencies at all times.
* `isScaling_tube` : for an infinitely long tube, `b = √(1 + ω²t²)` across and `1` along.
-/

namespace PhyslibColdAtoms.TimeOfFlight

open Filter Topology Set
open Finset hiding Ico Ioo Icc Ioi

/-! ## A. Two tools: monotone functions from a derivative -/

private theorem le_of_deriv {f f' : ℝ → ℝ} (h : ∀ t, HasDerivAt f (f' t) t) {a b : ℝ} (hab : a ≤ b)
    (h0 : ∀ t ∈ Ioo a b, 0 ≤ f' t) : f a ≤ f b := by
  rcases hab.eq_or_lt with rfl | hab
  · exact le_rfl
  obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope f f' hab
    (fun t _ => (h t).continuousAt.continuousWithinAt) fun t _ => h t
  have h1 := h0 c hc
  rw [e, le_div_iff₀ (sub_pos.2 hab)] at h1
  linarith

private theorem lt_of_deriv {f f' : ℝ → ℝ} (h : ∀ t, HasDerivAt f (f' t) t) {a b : ℝ} (hab : a < b)
    (h0 : ∀ t ∈ Ioo a b, 0 < f' t) : f a < f b := by
  obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope f f' hab
    (fun t _ => (h t).continuousAt.continuousWithinAt) fun t _ => h t
  have h1 := h0 c hc
  rw [e, lt_div_iff₀ (sub_pos.2 hab)] at h1
  linarith

/-- A function whose slope never falls below its slope at `a` lies above its tangent there. -/
private theorem tangent_le {f f' f'' : ℝ → ℝ} (h : ∀ t, HasDerivAt f (f' t) t)
    (h' : ∀ t, HasDerivAt f' (f'' t) t) {a b : ℝ} (hab : a ≤ b) (h0 : ∀ t ∈ Ioo a b, 0 ≤ f'' t) :
    f a + f' a * (b - a) ≤ f b := by
  have h1 := le_of_deriv (f := fun t => f t - f' a * (t - a)) (f' := fun t => f' t - f' a)
    (fun t => (h t).sub (by simpa using ((hasDerivAt_id t).sub_const a).const_mul (f' a))) hab
    fun t ht => sub_nonneg.2 (le_of_deriv h' ht.1.le fun s hs => h0 s ⟨hs.1, hs.2.trans ht.2⟩)
  simp only [sub_self, mul_zero, sub_zero] at h1
  linarith

/-! ## B. Two lengths driven by one pressure

`u` and `w` stand for the lengths along two axes, in units in which `ü = P/u` and `ẅ = P/w` with the
same factor `P`. -/

/-- Two lengths that start at rest and obey `ü = P/u`, `ẅ = P/w`. -/
private structure Pair (u w u' w' P : ℝ → ℝ) : Prop where
  du : ∀ t, HasDerivAt u (u' t) t
  dw : ∀ t, HasDerivAt w (w' t) t
  du' : ∀ t, HasDerivAt u' (P t / u t) t
  dw' : ∀ t, HasDerivAt w' (P t / w t) t
  u'0 : u' 0 = 0
  w'0 : w' 0 = 0
  hu : ∀ t, 0 < u t
  hw : ∀ t, 0 < w t
  hP : ∀ t, 0 < P t
  anti : ∀ s t, 0 ≤ s → s ≤ t → P t ≤ P s
  lt : u 0 < w 0

namespace Pair

variable {u w u' w' P : ℝ → ℝ} (h : Pair u w u' w' P)
include h

private theorem u'_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ u' t := by
  rw [← h.u'0]; exact le_of_deriv h.du' ht fun s _ => (div_pos (h.hP s) (h.hu s)).le

private theorem w'_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ w' t := by
  rw [← h.w'0]; exact le_of_deriv h.dw' ht fun s _ => (div_pos (h.hP s) (h.hw s)).le

private theorem dD (t : ℝ) : HasDerivAt (fun t => w t - u t) (w' t - u' t) t := (h.dw t).sub (h.du t)

private theorem dD' (t : ℝ) :
    HasDerivAt (fun t => w' t - u' t) (-(P t / (u t * w t) * (w t - u t))) t := by
  refine ((h.dw' t).sub (h.du' t)).congr_deriv ?_
  have := (h.hu t).ne'; have := (h.hw t).ne'
  field_simp; ring

private theorem q_pos (t : ℝ) : 0 < P t / (u t * w t) := div_pos (h.hP t) (mul_pos (h.hu t) (h.hw t))

/-- While `u < w` on `(0, t)` the gap closes at a speed that has grown from zero. -/
private theorem slope_neg {t : ℝ} (ht : 0 < t) (hD : ∀ s ∈ Ioo 0 t, u s < w s) : w' t < u' t := by
  have h1 := lt_of_deriv (f := fun t => -(w' t - u' t)) (fun t => (h.dD' t).neg) ht fun s hs => by
    rw [neg_neg]; exact mul_pos (h.q_pos s) (sub_pos.2 (hD s hs))
  simp only [h.u'0, h.w'0, sub_self, neg_zero] at h1
  linarith

/-- **The two lengths meet.** -/
private theorem exists_meet : ∃ t₁, 0 < t₁ ∧ (∀ t ∈ Ico 0 t₁, u t < w t) ∧ u t₁ = w t₁ := by
  have hc : Continuous fun t => w t - u t := continuous_iff_continuousAt.2 fun t => (h.dD t).continuousAt
  have hne : ∃ t, 0 ≤ t ∧ w t - u t ≤ 0 := by
    by_contra hcon
    push Not at hcon
    have hs : w' 1 < u' 1 := h.slope_neg one_pos fun s hs => sub_pos.1 (hcon s hs.1.le)
    set s := u' 1 - w' 1 with hsdef
    have hs0 : 0 < s := sub_pos.2 hs
    have hD1 : 0 < w 1 - u 1 := hcon 1 zero_le_one
    have hT : 1 ≤ 1 + (w 1 - u 1) / s := le_add_of_nonneg_right (div_pos hD1 hs0).le
    have h1 := tangent_le (f := fun t => -(w t - u t)) (f' := fun t => -(w' t - u' t))
      (fun t => (h.dD t).neg) (fun t => (h.dD' t).neg) hT fun t ht => by
        rw [neg_neg]
        exact mul_nonneg (h.q_pos t).le (hcon t (zero_le_one.trans ht.1.le)).le
    have h2 := hcon (1 + (w 1 - u 1) / s) (zero_le_one.trans hT)
    have e : -(w' 1 - u' 1) * (1 + (w 1 - u 1) / s - 1) = w 1 - u 1 := by
      rw [show -(w' 1 - u' 1) = s by rw [hsdef]; ring]; field_simp; ring
    simp only [e] at h1
    linarith
  let S := {t | 0 ≤ t ∧ w t - u t ≤ 0}
  have hS : IsClosed S := isClosed_Ici.inter (isClosed_le hc continuous_const)
  have hbd : BddBelow S := ⟨0, fun t ht => ht.1⟩
  have hmem := hS.csInf_mem hne hbd
  set t₁ := sInf S
  have hlow : ∀ t ∈ Ico 0 t₁, u t < w t := fun t ht => by
    by_contra hcon
    exact absurd (csInf_le hbd (show t ∈ S from ⟨ht.1, by linarith⟩)) (not_le.2 ht.2)
  have hpos : 0 < t₁ := by
    rcases hmem.1.eq_or_lt with h0 | h0
    · have := hmem.2; rw [← h0] at this; linarith [h.lt]
    · exact h0
  refine ⟨t₁, hpos, hlow, le_antisymm ?_ (by linarith [hmem.2])⟩
  have hev : ∀ᶠ t in 𝓝[<] t₁, 0 ≤ w t - u t := by
    filter_upwards [Ioo_mem_nhdsLT hpos] with t ht
    exact (sub_pos.2 (hlow t ⟨ht.1.le, ht.2⟩)).le
  exact sub_nonneg.1 (ge_of_tendsto (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hev)

variable {t₁ : ℝ}

/-- When they meet, each has grown by at least the starting length of the other. -/
private theorem add_le_meet (h1 : 0 < t₁) (hlt : ∀ t ∈ Ico 0 t₁, u t < w t) (he : u t₁ = w t₁) :
    u 0 + w 0 ≤ u t₁ := by
  have hD0 : 0 < w 0 - u 0 := sub_pos.2 h.lt
  set c := w 0 / (w 0 - u 0) with hc
  have hc0 : 0 < c := div_pos (h.hw 0) hD0
  have key := tangent_le (f := fun t => u t + c * (w t - u t)) (f' := fun t => u' t + c * (w' t - u' t))
    (f'' := fun t => P t / u t + c * -(P t / (u t * w t) * (w t - u t)))
    (fun t => (h.du t).add ((h.dD t).const_mul c)) (fun t => (h.du' t).add ((h.dD' t).const_mul c))
    h1.le fun t ht => by
      -- `w` has grown and the gap has shrunk
      have hw0 : w 0 ≤ w t := le_of_deriv h.dw ht.1.le fun s hs => h.w'_nonneg hs.1.le
      have hDt : w t - u t ≤ w 0 - u 0 := by
        have := le_of_deriv (f := fun t => -(w t - u t)) (fun t => (h.dD t).neg) ht.1.le fun s hs => by
          have := h.slope_neg hs.1 fun r hr => hlt r ⟨hr.1.le, hr.2.trans (hs.2.trans ht.2)⟩
          linarith
        linarith
      have e : P t / u t + c * -(P t / (u t * w t) * (w t - u t)) =
          P t / (u t * w t) * (w t - c * (w t - u t)) := by
        have := (h.hu t).ne'; have := (h.hw t).ne'
        field_simp; ring
      rw [e]
      refine mul_nonneg (h.q_pos t).le (sub_nonneg.2 ?_)
      calc c * (w t - u t) ≤ c * (w 0 - u 0) := mul_le_mul_of_nonneg_left hDt hc0.le
        _ = w 0 := div_mul_cancel₀ _ hD0.ne'
        _ ≤ w t := hw0
  simp only [h.u'0, h.w'0, he, sub_self, mul_zero, add_zero, zero_mul] at key
  rw [he]
  have : c * (w 0 - u 0) = w 0 := div_mul_cancel₀ _ hD0.ne'
  linarith

/-- Speed gained while the factor `P` was at least its present value. -/
private theorem log_le (f f' : ℝ → ℝ) (df : ∀ t, HasDerivAt f (f' t) t)
    (df' : ∀ t, HasDerivAt f' (P t / f t) t) (h0 : f' 0 = 0) (hf : ∀ t, 0 < f t)
    (hf' : ∀ t, 0 ≤ t → 0 ≤ f' t) {t : ℝ} (ht : 0 ≤ t) :
    2 * P t * (Real.log (f t) - Real.log (f 0)) ≤ f' t ^ 2 := by
  have key := le_of_deriv (f := fun s => f' s ^ 2 - 2 * P t * Real.log (f s))
    (f' := fun s => 2 * f' s * (P s / f s) - 2 * P t * (f' s / f s))
    (fun s => (((df' s).pow 2).congr_deriv (by simp)).sub (((df s).log (hf s).ne').const_mul _)) ht
    fun s hs => by
      have e : 2 * f' s * (P s / f s) - 2 * P t * (f' s / f s) = 2 * (f' s / f s) * (P s - P t) := by
        ring
      rw [e]
      exact mul_nonneg (mul_nonneg zero_le_two (div_nonneg (hf' s hs.1.le) (hf s).le))
        (sub_nonneg.2 (h.anti s t hs.1.le hs.2.le))
  simp only [h0] at key
  linarith

/-- **When they meet they are fast**: `2P < u̇² + 2ẇ²`. -/
private theorem speed_at_meet (h1 : 0 < t₁) (hlt : ∀ t ∈ Ico 0 t₁, u t < w t) (he : u t₁ = w t₁) :
    2 * P t₁ < u' t₁ ^ 2 + 2 * w' t₁ ^ 2 := by
  have hu := h.log_le u u' h.du h.du' h.u'0 h.hu (fun t => h.u'_nonneg) h1.le
  have hw := h.log_le w w' h.dw h.dw' h.w'0 h.hw (fun t => h.w'_nonneg) h1.le
  have hsum := h.add_le_meet h1 hlt he
  have a := h.hu 0
  have b := h.hw 0
  have hP := h.hP t₁
  -- `u₁ w₁² ≥ (u₀ + w₀)³ ≥ (27/4) u₀ w₀²`
  have hcube : 27 / 4 * (u 0 * w 0 ^ 2) ≤ u t₁ * w t₁ ^ 2 := by
    rw [← he]
    have h2 : (u 0 + w 0) ^ 3 ≤ u t₁ ^ 3 := by gcongr
    have h3 : 27 / 4 * (u 0 * w 0 ^ 2) ≤ (u 0 + w 0) ^ 3 := by
      have e : (u 0 + w 0) ^ 3 - 27 / 4 * (u 0 * w 0 ^ 2) = (w 0 - 2 * u 0) ^ 2 * (w 0 + u 0 / 4) := by
        ring
      have : 0 ≤ (w 0 - 2 * u 0) ^ 2 * (w 0 + u 0 / 4) := by positivity
      linarith
    calc _ ≤ _ := h3
      _ ≤ _ := h2
      _ = _ := by ring
  have hlog : 1 < Real.log (u t₁) - Real.log (u 0) + 2 * (Real.log (w t₁) - Real.log (w 0)) := by
    have hu1 := h.hu t₁
    have hw1 := h.hw t₁
    have e : Real.log (u t₁) - Real.log (u 0) + 2 * (Real.log (w t₁) - Real.log (w 0)) =
        Real.log (u t₁ * w t₁ ^ 2) - Real.log (u 0 * w 0 ^ 2) := by
      rw [Real.log_mul hu1.ne' (by positivity), Real.log_mul a.ne' (by positivity), Real.log_pow,
        Real.log_pow]
      push_cast; ring
    rw [e, ← Real.log_div (by positivity) (by positivity), Real.lt_log_iff_exp_lt (by positivity)]
    calc Real.exp 1 < 27 / 4 := by linarith [Real.exp_one_lt_d9]
      _ ≤ _ := by rwa [le_div_iff₀ (by positivity)]
  nlinarith [mul_lt_mul_of_pos_left hlog (mul_pos two_pos hP)]

/-- **After they have met the order stays reversed**, and the gap opens at a speed bounded below. -/
private theorem gap_after (h1 : 0 < t₁) (hlt : ∀ t ∈ Ico 0 t₁, u t < w t) (he : u t₁ = w t₁)
    (hen : ∀ t, t₁ ≤ t → w' t ^ 2 ≤ w' t₁ ^ 2 + 2 * P t₁) :
    ∃ δ > 0, ∀ t, t₁ ≤ t → δ * (t - t₁) ≤ u t - w t ∧ δ ≤ u' t - w' t := by
  have hs : 0 < u' t₁ - w' t₁ := sub_pos.2 (h.slope_neg h1 fun s hs => hlt s ⟨hs.1.le, hs.2⟩)
  set s := u' t₁ - w' t₁ with hsdef
  have hw1 := h.w'_nonneg h1.le
  have hu1 : 0 < u' t₁ := by linarith
  set κ := √(w' t₁ ^ 2 + 2 * P t₁) with hκ
  have hκ2 : κ < w' t₁ + u' t₁ := by
    rw [hκ, Real.sqrt_lt' (by linarith)]
    nlinarith [h.speed_at_meet h1 hlt he, mul_nonneg hw1 hs.le]
  have hwκ : ∀ t, t₁ ≤ t → w' t ≤ κ := fun t ht => Real.le_sqrt_of_sq_le (hen t ht)
  set δ := s * (1 - (κ - w' t₁) / u' t₁) with hδ
  have hδ0 : 0 < δ := mul_pos hs (by rw [sub_pos, div_lt_one hu1]; linarith)
  have dd : ∀ t, HasDerivAt (fun t => u t - w t) (u' t - w' t) t := fun t => (h.du t).sub (h.dw t)
  have dd' : ∀ t, HasDerivAt (fun t => u' t - w' t) (-(P t / (u t * w t) * (u t - w t))) t :=
    fun t => ((h.du' t).sub (h.dw' t)).congr_deriv (by
      have := (h.hu t).ne'; have := (h.hw t).ne'
      field_simp; ring)
  -- as long as the order has been reversed, the gap opens
  have step : ∀ T, t₁ ≤ T → (∀ t ∈ Ioo t₁ T, 0 ≤ u t - w t) → δ ≤ u' T - w' T := by
    intro T hT hd
    have hup : ∀ t ∈ Ioo t₁ T, u t - w t ≤ s * (t - t₁) := fun t ht => by
      have := tangent_le (f := fun t => -(u t - w t)) (f' := fun t => -(u' t - w' t))
        (fun t => (dd t).neg) (fun t => (dd' t).neg) ht.1.le fun r hr => by
          rw [neg_neg]; exact mul_nonneg (h.q_pos r).le (hd r ⟨hr.1, hr.2.trans ht.2⟩)
      simp only [he, sub_self, neg_zero, zero_add] at this
      rw [hsdef]; linarith
    have hul : ∀ t ∈ Ioo t₁ T, u' t₁ * (t - t₁) ≤ u t := fun t ht => by
      have := tangent_le h.du h.du' ht.1.le fun r _ => (div_pos (h.hP r) (h.hu r)).le
      linarith [h.hu t₁]
    have key := le_of_deriv (f := fun t => (u' t - w' t) + s / u' t₁ * w' t)
      (fun t => (dd' t).add ((h.dw' t).const_mul (s / u' t₁))) hT fun t ht => by
        have e : -(P t / (u t * w t) * (u t - w t)) + s / u' t₁ * (P t / w t) =
            P t / (u t * w t) * (s / u' t₁ * u t - (u t - w t)) := by
          have := (h.hu t).ne'; have := (h.hw t).ne'
          field_simp; ring
        rw [e]
        refine mul_nonneg (h.q_pos t).le (sub_nonneg.2 ((hup t ht).trans ?_))
        calc s * (t - t₁) = s / u' t₁ * (u' t₁ * (t - t₁)) := by field_simp
          _ ≤ s / u' t₁ * u t := mul_le_mul_of_nonneg_left (hul t ht) (div_pos hs hu1).le
    have hk := mul_le_mul_of_nonneg_left (hwκ T hT) (div_pos hs hu1).le
    have e : δ = s + s / u' t₁ * w' t₁ - s / u' t₁ * κ := by rw [hδ]; field_simp; ring
    rw [e]; linarith
  -- so the order cannot change back
  have hpos : ∀ t, t₁ < t → 0 < u t - w t := by
    intro t ht
    by_contra hcon
    have hcon : u t - w t ≤ 0 := not_lt.1 hcon
    obtain ⟨ε, hε, hεd'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1
      (nhdsWithin_le_nhds ((dd' t₁).continuousAt.eventually (lt_mem_nhds hs)))
    have hε : t₁ < ε := hε
    have hεd : ∀ r ∈ Ioo t₁ ε, 0 < u r - w r := fun r hr => by
      have := lt_of_deriv dd hr.1 fun q hq => hεd' ⟨hq.1, hq.2.trans hr.2⟩
      simpa only [he, sub_self] using this
    have hc : Continuous fun t => u t - w t := continuous_iff_continuousAt.2 fun t => (dd t).continuousAt
    let S := {r | r ∈ Icc ((t₁ + ε) / 2) t ∧ u r - w r ≤ 0}
    have hεt : (t₁ + ε) / 2 ≤ t := by
      by_contra hlt'
      exact absurd (hεd t ⟨ht, by linarith⟩) (not_lt.2 hcon)
    have hS : IsClosed S := isClosed_Icc.inter (isClosed_le hc continuous_const)
    have hbd : BddBelow S := ⟨(t₁ + ε) / 2, fun r hr => hr.1.1⟩
    have hmem := hS.csInf_mem ⟨t, ⟨hεt, le_rfl⟩, hcon⟩ hbd
    set m := sInf S
    have hm1 : t₁ < m := by linarith [hmem.1.1]
    have hbefore : ∀ r ∈ Ioo t₁ m, 0 < u r - w r := fun r hr => by
      by_cases hr2 : r < ε
      · exact hεd r ⟨hr.1, hr2⟩
      · by_contra hc'
        exact absurd (csInf_le hbd (show r ∈ S from
          ⟨⟨by linarith [not_lt.1 hr2], hr.2.le.trans hmem.1.2⟩, not_lt.1 hc'⟩)) (not_le.2 hr.2)
    have := lt_of_deriv dd hm1 fun r hr => hδ0.trans_le
      (step r hr.1.le fun q hq => (hbefore q ⟨hq.1, hq.2.trans hr.2⟩).le)
    simp only [he, sub_self] at this
    linarith [hmem.2]
  refine ⟨δ, hδ0, fun t ht => ⟨?_, step t ht fun r hr => (hpos r hr.1).le⟩⟩
  have := le_of_deriv (f := fun t => u t - w t - δ * (t - t₁)) (f' := fun t => u' t - w' t - δ)
    (fun t => (dd t).sub (by simpa using ((hasDerivAt_id t).sub_const t₁).const_mul δ)) ht
    fun r hr => sub_nonneg.2 (step r hr.1.le fun q hq => (hpos q hq.1).le)
  simp only [he, sub_self, mul_zero] at this
  linarith

end Pair

/-! ## C. The scaling equations -/

variable {d : ℕ}

/-- `b t i` is the factor by which the cloud has grown along axis `i` and `v t i` its rate of change:
`b̈ᵢ = ωᵢ² / (bᵢ ∏ⱼ bⱼ)`, starting from `bᵢ = 1` at rest. -/
structure IsScaling (ω : Fin d → ℝ) (b v : ℝ → Fin d → ℝ) : Prop where
  deriv : ∀ t i, HasDerivAt (fun t => b t i) (v t i) t
  deriv_speed : ∀ t i, HasDerivAt (fun t => v t i) (ω i ^ 2 / (b t i * ∏ j, b t j)) t
  one : ∀ i, b 0 i = 1
  rest : ∀ i, v 0 i = 0
  pos : ∀ t i, 0 < b t i

/-- A convex function that starts from one at rest stays above one, before and after. -/
private theorem one_le_of_convex {f f' f'' : ℝ → ℝ} (h : ∀ t, HasDerivAt f (f' t) t)
    (h' : ∀ t, HasDerivAt f' (f'' t) t) (h1 : f 0 = 1) (h0 : f' 0 = 0) (hc : ∀ t, 0 ≤ f'' t) (t : ℝ) :
    1 ≤ f t := by
  rcases le_total 0 t with ht | ht
  · have := tangent_le h h' ht fun s _ => hc s
    simpa [h1, h0] using this
  · have := tangent_le (f := fun s => f (-s)) (f' := fun s => -f' (-s)) (f'' := fun s => f'' (-s))
      (fun s => ((h (-s)).comp s (hasDerivAt_neg s)).congr_deriv (by ring))
      (fun s => ((h' (-s)).comp s (hasDerivAt_neg s)).neg.congr_deriv (by ring)) (neg_nonneg.2 ht)
      fun s _ => hc (-s)
    simpa [h1, h0] using this

namespace IsScaling

variable {ω : Fin d → ℝ} {b v : ℝ → Fin d → ℝ} (h : IsScaling ω b v)
include h

theorem volume_pos (t : ℝ) : 0 < ∏ j, b t j := prod_pos fun j _ => h.pos t j

theorem accel_nonneg (t : ℝ) (i : Fin d) : 0 ≤ ω i ^ 2 / (b t i * ∏ j, b t j) :=
  div_nonneg (sq_nonneg _) (mul_pos (h.pos t i) (h.volume_pos t)).le

theorem accel_pos {i : Fin d} (hi : 0 < ω i) (t : ℝ) : 0 < ω i ^ 2 / (b t i * ∏ j, b t j) :=
  div_pos (pow_pos hi 2) (mul_pos (h.pos t i) (h.volume_pos t))

/-- The cloud never gets smaller than it was in the trap. -/
theorem one_le (t : ℝ) (i : Fin d) : 1 ≤ b t i :=
  one_le_of_convex (fun t => h.deriv t i) (fun t => h.deriv_speed t i) (h.one i) (h.rest i)
    (fun t => h.accel_nonneg t i) t

theorem speed_mono {s t : ℝ} (hst : s ≤ t) (i : Fin d) : v s i ≤ v t i :=
  le_of_deriv (fun t => h.deriv_speed t i) hst fun r _ => h.accel_nonneg r i

theorem speed_nonneg {t : ℝ} (ht : 0 ≤ t) (i : Fin d) : 0 ≤ v t i := by
  rw [← h.rest i]; exact h.speed_mono ht i

theorem speed_pos {t : ℝ} (ht : 0 < t) {i : Fin d} (hi : 0 < ω i) : 0 < v t i := by
  rw [← h.rest i]
  exact lt_of_deriv (fun t => h.deriv_speed t i) ht fun r _ => h.accel_pos hi r

theorem mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (i : Fin d) : b s i ≤ b t i :=
  le_of_deriv (fun t => h.deriv t i) hst fun _ hr => h.speed_nonneg (hs.trans hr.1.le) i

/-- The cloud outruns uniform motion at the speed it has at time `s`. -/
theorem ge_linear {s t : ℝ} (hst : s ≤ t) (i : Fin d) : b s i + v s i * (t - s) ≤ b t i :=
  tangent_le (fun t => h.deriv t i) (fun t => h.deriv_speed t i) hst fun r _ => h.accel_nonneg r i

theorem volume_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : ∏ j, b s j ≤ ∏ j, b t j :=
  prod_le_prod₀ (fun j _ => (h.pos s j).le) fun j _ => h.mono hs hst j

theorem le_volume (t : ℝ) (i : Fin d) : b t i ≤ ∏ j, b t j := by
  rw [← mul_prod_erase univ _ (mem_univ i)]
  refine le_mul_of_one_le_right (h.pos t i).le ?_
  calc (1 : ℝ) = ∏ _j ∈ univ.erase i, (1 : ℝ) := by simp
    _ ≤ _ := prod_le_prod₀ (fun _ _ => zero_le_one) fun j _ => h.one_le t j

theorem hasDerivAt_volume (t : ℝ) :
    HasDerivAt (fun t => ∏ j, b t j) ((∏ j, b t j) * ∑ i, v t i / b t i) t := by
  refine (HasDerivAt.fun_finsetProd (u := univ) fun i _ => h.deriv t i).congr_deriv ?_
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_prod_erase univ _ (mem_univ i), smul_eq_mul]
  have := (h.pos t i).ne'
  field_simp

/-- **Energy.** The interaction energy, which falls as `1/∏ bⱼ`, turns into motion:
`∑ (ḃᵢ/ωᵢ)² = 2 (1 - 1/∏ bⱼ)`. -/
theorem sum_sq_eq (hω : ∀ i, 0 < ω i) (t : ℝ) :
    ∑ i, (v t i / ω i) ^ 2 = 2 * (1 - 1 / ∏ j, b t j) := by
  have hd : ∀ t, HasDerivAt (fun t => ∑ i, (v t i / ω i) ^ 2 + 2 * (∏ j, b t j)⁻¹) 0 t := by
    intro t
    have hV := (h.volume_pos t).ne'
    have h1 := HasDerivAt.fun_sum (u := univ) fun i _ => ((h.deriv_speed t i).div_const (ω i)).pow 2
    refine (h1.add (((h.hasDerivAt_volume t).inv hV).const_mul 2)).congr_deriv ?_
    have e : 2 * (-((∏ j, b t j) * ∑ i, v t i / b t i) / (∏ j, b t j) ^ 2) =
        -∑ i, 2 * (v t i / b t i) / ∏ j, b t j := by
      rw [← sum_div, ← mul_sum]; field_simp
    rw [e, ← sub_eq_add_neg, sub_eq_zero]
    refine sum_congr rfl fun i _ => ?_
    have := (hω i).ne'; have := (h.pos t i).ne'
    rw [show 2 - 1 = 1 from rfl, pow_one]
    push_cast; field_simp
  have hc := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0
  simp only [h.rest, h.one, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sum_const_zero, prod_const_one, inv_one, zero_add, mul_one] at hc
  rw [one_div]; linarith

/-- No axis expands faster than `√2 ωᵢ`. -/
theorem speed_sq_le (hω : ∀ i, 0 < ω i) (t : ℝ) (i : Fin d) : (v t i / ω i) ^ 2 ≤ 2 := by
  have h1 := single_le_sum (fun j _ => sq_nonneg (v t j / ω j)) (mem_univ i)
  rw [h.sum_sq_eq hω t] at h1
  have : 0 < 1 / ∏ j, b t j := one_div_pos.2 (h.volume_pos t)
  linarith

/-- **The speeds settle.** Each `ḃᵢ` rises to a limit `Vᵢ > 0`, the cloud grows as `Vᵢ t`, and in the
end all of the interaction energy is motion, `∑ (Vᵢ/ωᵢ)² = 2`. -/
theorem exists_velocity (hω : ∀ i, 0 < ω i) (hd : 0 < d) : ∃ V : Fin d → ℝ, (∀ i, 0 < V i) ∧
    (∀ i, Tendsto (fun t => v t i) atTop (𝓝 (V i))) ∧
    (∀ i, Tendsto (fun t => b t i / t) atTop (𝓝 (V i))) ∧ ∑ i, (V i / ω i) ^ 2 = 2 := by
  have hbd : ∀ t i, v t i ≤ √2 * ω i := fun t i => by
    rw [← div_le_iff₀ (hω i)]; exact Real.le_sqrt_of_sq_le (h.speed_sq_le hω t i)
  have hex : ∀ i, ∃ V, Tendsto (fun t => v t i) atTop (𝓝 V) := fun i =>
    ⟨_, tendsto_atTop_ciSup (fun s t hst => h.speed_mono hst i)
      ⟨√2 * ω i, by rintro _ ⟨t, rfl⟩; exact hbd t i⟩⟩
  choose V hV using hex
  have hle : ∀ t i, v t i ≤ V i := fun t i =>
    (show Monotone fun t => v t i from fun s t hst => h.speed_mono hst i).ge_of_tendsto (hV i) t
  have hpos : ∀ i, 0 < V i := fun i => (h.speed_pos one_pos (hω i)).trans_le (hle 1 i)
  have hinv : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  refine ⟨V, hpos, hV, fun i => tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩, ?_⟩
  · -- from below by the motion at the speed of a late time `s`
    obtain ⟨s, hs⟩ := ((hV i).eventually (lt_mem_nhds ha)).exists
    have hl : Tendsto (fun t : ℝ => v s i - v s i * s * t⁻¹) atTop (𝓝 (v s i)) := by
      simpa using tendsto_const_nhds.sub (hinv.const_mul (v s i * s))
    filter_upwards [hl.eventually (lt_mem_nhds hs), eventually_ge_atTop s, eventually_gt_atTop 0]
      with t h1 h2 h3
    refine h1.trans_le ?_
    rw [le_div_iff₀ h3]
    have := h.ge_linear h2 i
    have := h.pos s i
    calc (v s i - v s i * s * t⁻¹) * t = v s i * (t - s) := by field_simp
      _ ≤ _ := by linarith
  · have hl : Tendsto (fun t : ℝ => V i + t⁻¹) atTop (𝓝 (V i)) := by
      simpa using tendsto_const_nhds.add hinv
    filter_upwards [hl.eventually (gt_mem_nhds ha), eventually_gt_atTop 0] with t h1 h3
    refine lt_of_le_of_lt ?_ h1
    rw [div_le_iff₀ h3]
    have := le_of_deriv (f := fun t => V i * t - b t i) (f' := fun t => V i - v t i)
      (fun t => (by simpa using (hasDerivAt_id t).const_mul (V i) : HasDerivAt (fun t => V i * t) (V i) t).sub
        (h.deriv t i)) h3.le fun r _ => sub_nonneg.2 (hle r i)
    simp only [h.one i, mul_zero] at this
    calc b t i ≤ V i * t + 1 := by linarith
      _ = (V i + t⁻¹) * t := by field_simp
  · let i₀ : Fin d := ⟨0, hd⟩
    have hvol : Tendsto (fun t => ∏ j, b t j) atTop atTop := by
      have hs := h.speed_pos one_pos (hω i₀)
      refine tendsto_atTop_mono' atTop ?_
        ((tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id).const_mul_atTop hs)
      filter_upwards [eventually_ge_atTop 1] with t ht
      have h1 := h.ge_linear ht i₀
      have h2 := h.pos 1 i₀
      have h3 := h.le_volume t i₀
      simp only [id_eq]; linarith
    have h1 : Tendsto (fun t => ∑ i, (v t i / ω i) ^ 2) atTop (𝓝 (∑ i, (V i / ω i) ^ 2)) :=
      tendsto_finsetSum _ fun i _ => ((hV i).div_const _).pow 2
    have h2 : Tendsto (fun t => 2 * (1 - 1 / ∏ j, b t j)) atTop (𝓝 (2 * (1 - 0))) :=
      (tendsto_const_nhds.sub (hvol.inv_tendsto_atTop.congr fun t => by simp)).const_mul 2
    simp_rw [h.sum_sq_eq hω] at h1
    simpa using tendsto_nhds_unique h1 h2

/-! ## D. Inversion of the aspect ratio -/

private theorem pair (hω : ∀ i, 0 < ω i) {i j : Fin d} (hij : ω j < ω i) :
    Pair (fun t => b t i / ω i) (fun t => b t j / ω j) (fun t => v t i / ω i) (fun t => v t j / ω j)
      (fun t => 1 / ∏ k, b t k) := by
  have acc : ∀ k t, HasDerivAt (fun t => v t k / ω k) (1 / (∏ l, b t l) / (b t k / ω k)) t :=
    fun k t => ((h.deriv_speed t k).div_const (ω k)).congr_deriv (by
      have := (hω k).ne'; have := (h.pos t k).ne'; have := (h.volume_pos t).ne'
      field_simp)
  exact
    { du := fun t => (h.deriv t i).div_const _
      dw := fun t => (h.deriv t j).div_const _
      du' := acc i
      dw' := acc j
      u'0 := by simp [h.rest]
      w'0 := by simp [h.rest]
      hu := fun t => div_pos (h.pos t i) (hω i)
      hw := fun t => div_pos (h.pos t j) (hω j)
      hP := fun t => one_div_pos.2 (h.volume_pos t)
      anti := fun s t hs hst => one_div_le_one_div_of_le (h.volume_pos s) (h.volume_mono hs hst)
      lt := by simp only [h.one]; exact one_div_lt_one_div_of_lt (hω j) hij }

private theorem energy_after (hω : ∀ i, 0 < ω i) (j : Fin d) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (v t j / ω j) ^ 2 ≤ (v s j / ω j) ^ 2 + 2 * (1 / ∏ k, b s k) := by
  have h1 : ∑ i, ((v t i / ω i) ^ 2 - (v s i / ω i) ^ 2) =
      2 * (1 / ∏ k, b s k) - 2 * (1 / ∏ k, b t k) := by
    rw [sum_sub_distrib, h.sum_sq_eq hω, h.sum_sq_eq hω]; ring
  have h2 := single_le_sum (f := fun i => (v t i / ω i) ^ 2 - (v s i / ω i) ^ 2) (fun i _ => by
    have a := div_nonneg (h.speed_nonneg hs i) (hω i).le
    have b := div_le_div_of_nonneg_right (h.speed_mono hst i) (hω i).le
    exact sub_nonneg.2 (pow_le_pow_left₀ a b 2)) (mem_univ j)
  have h3 : 0 < 1 / ∏ k, b t k := one_div_pos.2 (h.volume_pos t)
  simp only [h1] at h2
  linarith

/-- **The aspect ratio inverts, once and for good.** The half lengths of the cloud are proportional to
`bᵢ/ωᵢ`. If the trap is tighter along `i` than along `j`, the cloud starts out shorter along `i`, the
two lengths are equal at a time `t₁ > 0`, and at every later time the cloud is longer along `i`. This
holds for any two axes of any harmonic trap, however close their frequencies are. -/
theorem inversion (hω : ∀ i, 0 < ω i) {i j : Fin d} (hij : ω j < ω i) :
    ∃ t₁, 0 < t₁ ∧ (∀ t ∈ Ico 0 t₁, b t i / ω i < b t j / ω j) ∧ b t₁ i / ω i = b t₁ j / ω j ∧
      ∀ t, t₁ < t → b t j / ω j < b t i / ω i := by
  obtain ⟨t₁, h1, hlt, he⟩ := (h.pair hω hij).exists_meet
  obtain ⟨δ, hδ, hgap⟩ := (h.pair hω hij).gap_after h1 hlt he fun t ht => h.energy_after hω j h1.le ht
  refine ⟨t₁, h1, hlt, he, fun t ht => ?_⟩
  have h2 := (hgap t ht.le).1
  have h3 := mul_pos hδ (sub_pos.2 ht)
  exact sub_pos.1 (h3.trans_le h2)

/-- **The final aspect ratio** has a limit above one: far away the cloud is still longer along the axis
that was tight. A thermal cloud ends up round instead (`tendsto_thermal_ratio`). -/
theorem limit_ratio (hω : ∀ i, 0 < ω i) {i j : Fin d} (hij : ω j < ω i) :
    ∃ r, 1 < r ∧ Tendsto (fun t => (b t i / ω i) / (b t j / ω j)) atTop (𝓝 r) := by
  obtain ⟨t₁, h1, hlt, he⟩ := (h.pair hω hij).exists_meet
  obtain ⟨δ, hδ, hgap⟩ := (h.pair hω hij).gap_after h1 hlt he fun t ht => h.energy_after hω j h1.le ht
  obtain ⟨V, hV, hvel, hlen, -⟩ := h.exists_velocity hω i.pos
  have hj : 0 < V j / ω j := div_pos (hV j) (hω j)
  have hdiff : δ ≤ V i / ω i - V j / ω j :=
    ge_of_tendsto (((hvel i).div_const _).sub ((hvel j).div_const _))
      ((eventually_ge_atTop t₁).mono fun t ht => (hgap t ht).2)
  refine ⟨(V i / ω i) / (V j / ω j), (one_lt_div hj).2 (by linarith), ?_⟩
  refine (((hlen i).div_const (ω i)).div ((hlen j).div_const (ω j)) hj.ne').congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have := (h.pos t j).ne'; have := (hω j).ne'; have := (hω i).ne'
  simp only [Pi.div_apply]
  field_simp

end IsScaling

/-! ## E. The solution exists and is unique -/

/-- The accelerations, written so that they make sense for every `x`: they agree with
`ωᵢ² / (xᵢ ∏ xⱼ)` where all `xⱼ ≥ 1`. -/
private noncomputable def rate (ω x : Fin d → ℝ) : Fin d → ℝ := fun i =>
  ω i ^ 2 * ((max 1 (x i))⁻¹ * ∏ j, (max 1 (x j))⁻¹)

private theorem rate_eq (ω : Fin d → ℝ) {x : Fin d → ℝ} (hx : ∀ i, 1 ≤ x i) (i : Fin d) :
    rate ω x i = ω i ^ 2 / (x i * ∏ j, x j) := by
  simp only [rate, max_eq_right (hx _), prod_inv_distrib, div_eq_mul_inv, mul_inv]

private theorem inv_max_mem (a : ℝ) : 0 ≤ (max 1 a)⁻¹ ∧ (max 1 a)⁻¹ ≤ 1 :=
  ⟨inv_nonneg.2 (zero_le_one.trans (le_max_left _ _)), inv_le_one_of_one_le₀ (le_max_left _ _)⟩

private theorem inv_max_sub (a c : ℝ) : |(max 1 a)⁻¹ - (max 1 c)⁻¹| ≤ |a - c| := by
  have ha : (1 : ℝ) ≤ max 1 a := le_max_left _ _
  have hc : (1 : ℝ) ≤ max 1 c := le_max_left _ _
  have h1 : (1 : ℝ) ≤ max 1 a * max 1 c := one_le_mul_of_one_le_of_one_le ha hc
  rw [inv_sub_inv (by linarith) (by linarith), abs_div, abs_of_pos (by linarith : 0 < max 1 a * max 1 c)]
  refine (div_le_self (abs_nonneg _) h1).trans ?_
  rw [abs_sub_comm, max_comm 1 a, max_comm 1 c]
  exact abs_max_sub_max_le_abs a c 1

private theorem abs_prod_sub_le {ι : Type*} (s : Finset ι) {f g : ι → ℝ} {D : ℝ}
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1) (hD : ∀ i, |f i - g i| ≤ D) :
    |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ s.card * D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, card_insert_of_notMem ha]
    have p0 : 0 ≤ ∏ i ∈ s, f i := prod_nonneg fun i _ => (hf i).1
    have p1 : ∏ i ∈ s, f i ≤ 1 := prod_le_one₀ (fun i _ => (hf i).1) fun i _ => (hf i).2
    have e : f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i =
        (f a - g a) * ∏ i ∈ s, f i + g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg p0, abs_of_nonneg (hg a).1]
    have h1 := mul_le_mul (hD a) p1 p0 ((abs_nonneg _).trans (hD a))
    have h2 := mul_le_mul (hg a).2 ih (abs_nonneg _) zero_le_one
    push_cast; linarith

private theorem rate_mem (ω x : Fin d → ℝ) (i : Fin d) : 0 ≤ rate ω x i ∧ rate ω x i ≤ ω i ^ 2 := by
  have h1 := inv_max_mem (x i)
  have p0 : 0 ≤ ∏ j, (max 1 (x j))⁻¹ := prod_nonneg fun j _ => (inv_max_mem _).1
  have p1 : ∏ j, (max 1 (x j))⁻¹ ≤ 1 :=
    prod_le_one₀ (fun j _ => (inv_max_mem _).1) fun j _ => (inv_max_mem _).2
  exact ⟨mul_nonneg (sq_nonneg _) (mul_nonneg h1.1 p0),
    mul_le_of_le_one_right (sq_nonneg _) ((mul_le_mul h1.2 p1 p0 zero_le_one).trans_eq (one_mul 1))⟩

private theorem norm_rate_le (ω x : Fin d → ℝ) : ‖rate ω x‖ ≤ ∑ i, ω i ^ 2 := by
  rw [pi_norm_le_iff_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)]
  intro i
  rw [Real.norm_eq_abs, abs_of_nonneg (rate_mem ω x i).1]
  exact (rate_mem ω x i).2.trans (single_le_sum (fun j _ => sq_nonneg (ω j)) (mem_univ i))

private theorem lipschitz_rate (ω : Fin d → ℝ) :
    LipschitzWith (Real.toNNReal ((∑ i, ω i ^ 2) * (d + 1))) (rate ω) := by
  have hS : 0 ≤ ∑ i, ω i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.coe_toNNReal _ (by positivity), dist_pi_le_iff (by positivity)]
  intro i
  have hD : ∀ j, |(max 1 (x j))⁻¹ - (max 1 (y j))⁻¹| ≤ dist x y := fun j =>
    (inv_max_sub _ _).trans (by rw [← Real.dist_eq]; exact dist_le_pi_dist x y j)
  have hp := abs_prod_sub_le univ (fun j => inv_max_mem (x j)) (fun j => inv_max_mem (y j)) hD
  rw [card_univ, Fintype.card_fin] at hp
  have p0 : 0 ≤ ∏ j, (max 1 (x j))⁻¹ := prod_nonneg fun j _ => (inv_max_mem _).1
  have p1 : ∏ j, (max 1 (x j))⁻¹ ≤ 1 :=
    prod_le_one₀ (fun j _ => (inv_max_mem _).1) fun j _ => (inv_max_mem _).2
  have key : |(max 1 (x i))⁻¹ * ∏ j, (max 1 (x j))⁻¹ - (max 1 (y i))⁻¹ * ∏ j, (max 1 (y j))⁻¹| ≤
      (d + 1) * dist x y := by
    have e : (max 1 (x i))⁻¹ * ∏ j, (max 1 (x j))⁻¹ - (max 1 (y i))⁻¹ * ∏ j, (max 1 (y j))⁻¹ =
        ((max 1 (x i))⁻¹ - (max 1 (y i))⁻¹) * ∏ j, (max 1 (x j))⁻¹ +
          (max 1 (y i))⁻¹ * (∏ j, (max 1 (x j))⁻¹ - ∏ j, (max 1 (y j))⁻¹) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg p0, abs_of_nonneg (inv_max_mem (y i)).1]
    have h1 := mul_le_mul (hD i) p1 p0 dist_nonneg
    have h2 := mul_le_mul (inv_max_mem (y i)).2 hp (abs_nonneg _) zero_le_one
    linarith
  rw [Real.dist_eq, rate, rate, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _), mul_assoc]
  exact mul_le_mul (single_le_sum (fun j _ => sq_nonneg (ω j)) (mem_univ i)) key (abs_nonneg _) hS

/-- The equations as a flow on (sizes, speeds). -/
private noncomputable def flow (ω : Fin d → ℝ) (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    (Fin d → ℝ) × (Fin d → ℝ) := (z.2, rate ω z.1)

private theorem lipschitz_flow (ω : Fin d → ℝ) : ∃ K, LipschitzWith K (flow ω) :=
  ⟨_, LipschitzWith.prod_snd.prodMk ((lipschitz_rate ω).comp LipschitzWith.prod_fst)⟩

/-- A solution on `(-T, T)`. The accelerations are bounded, so the speeds are at most `(∑ ωᵢ²) T`; the
speeds are cut off there to have a bounded flow, and the cut is then seen never to act. -/
private theorem exists_local (ω : Fin d → ℝ) {T : ℝ} (hT : 0 < T) :
    ∃ α : ℝ → (Fin d → ℝ) × (Fin d → ℝ), α 0 = (1, 0) ∧
      ∀ t ∈ Ioo (-T) T, HasDerivAt α (flow ω (α t)) t := by
  set W := ∑ i, ω i ^ 2 with hW
  have hW0 : 0 ≤ W := sum_nonneg fun _ _ => sq_nonneg _
  set M := W * T with hM
  have hM0 : 0 ≤ M := mul_nonneg hW0 hT.le
  let cut : (Fin d → ℝ) → (Fin d → ℝ) := fun u i => max (min (u i) M) (-M)
  have hcut : LipschitzWith 1 cut := LipschitzWith.of_dist_le_mul fun x y => by
    rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
    intro i
    rw [Real.dist_eq]
    refine (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _), ← Real.dist_eq]
    exact dist_le_pi_dist x y i
  have hcutM : ∀ u, ‖cut u‖ ≤ M := fun u => by
    rw [pi_norm_le_iff_of_nonneg hM0]
    intro i
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith)⟩
  let f : (Fin d → ℝ) × (Fin d → ℝ) → (Fin d → ℝ) × (Fin d → ℝ) := fun z => (cut z.2, rate ω z.1)
  have hf : LipschitzWith _ f :=
    (hcut.comp LipschitzWith.prod_snd).prodMk ((lipschitz_rate ω).comp LipschitzWith.prod_fst)
  let L : NNReal := ⟨M + W, add_nonneg hM0 hW0⟩
  let a : NNReal := ⟨(M + W) * T, mul_nonneg (add_nonneg hM0 hW0) hT.le⟩
  have hbound : ∀ z, ‖f z‖ ≤ L := fun z => by
    refine max_le ((hcutM _).trans ?_) ((norm_rate_le ω _).trans ?_)
    · exact le_add_of_nonneg_right hW0
    · exact le_add_of_nonneg_left hM0
  have hPL : IsPicardLindelof (fun _ => f) (tmin := -T) (tmax := T) ⟨0, by constructor <;> linarith⟩
      ((1, 0) : (Fin d → ℝ) × (Fin d → ℝ)) a 0 L _ :=
    IsPicardLindelof.of_time_independent (fun z _ => hbound z) hf.lipschitzOnWith (by
      change (M + W) * max (T - 0) (0 - -T) ≤ (M + W) * T - 0
      simp)
  obtain ⟨α, h0, hα⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨α, h0, fun t ht => ?_⟩
  have hd := (hα t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  -- the cut never acts
  have hsp : ‖(α t).2‖ ≤ M := by
    have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => (α t).2)
      (f' := fun t => rate ω (α t).1) (C := W) (s := Icc (-T) T) (x := 0) (y := t)
      (fun s hs => (ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin d → ℝ)).hasFDerivAt.comp_hasDerivWithinAt
        s (hα s hs)) (fun s _ => norm_rate_le ω _) (convex_Icc _ _) ⟨by linarith, hT.le⟩
      ⟨ht.1.le, ht.2.le⟩
    simp only [show α 0 = (1, 0) from h0, sub_zero] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hW0)
    rw [Real.norm_eq_abs]; exact (abs_lt.2 ht).le
  have e : f (α t) = flow ω (α t) := by
    refine Prod.ext (funext fun i => ?_) rfl
    have := abs_le.1 ((norm_le_pi_norm (α t).2 i).trans hsp)
    change max (min ((α t).2 i) M) (-M) = (α t).2 i
    rw [min_eq_left this.2, max_eq_left this.1]
  rw [← e]; exact hd

/-- **The scaling equations have a solution for all times.** -/
theorem exists_isScaling (ω : Fin d → ℝ) : ∃ b v, IsScaling ω b v := by
  obtain ⟨K, hK⟩ := lipschitz_flow ω
  choose α h0 hα using fun n : ℕ => exists_local ω (T := n + 1) (by positivity)
  -- the solutions on growing intervals agree
  have agree : ∀ m n : ℕ, m ≤ n → EqOn (α m) (α n) (Ioo (-(m + 1 : ℝ)) (m + 1)) := fun m n hmn => by
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    exact ODE_solution_unique_of_mem_Ioo (v := fun _ => flow ω) (s := fun _ => univ) (t₀ := 0)
      (fun _ _ => hK.lipschitzOnWith) ⟨by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)], by positivity⟩
      (fun t ht => ⟨hα m t ht, mem_univ _⟩)
      (fun t ht => ⟨hα n t ⟨by linarith [ht.1], by linarith [ht.2]⟩, mem_univ _⟩) (by rw [h0, h0])
  let β : ℝ → (Fin d → ℝ) × (Fin d → ℝ) := fun t => α ⌈|t|⌉₊ t
  have hβ : ∀ t, HasDerivAt β (flow ω (β t)) t := fun t => by
    have loc : ∀ s : ℝ, |s| < |t| + 1 → β s = α (⌈|t|⌉₊ + 1) s := fun s hs => by
      refine agree _ _ (Nat.ceil_le.2 ?_) ?_
      · push_cast; linarith [Nat.le_ceil |t|]
      · exact abs_lt.1 (by linarith [Nat.le_ceil |s|])
    have hmem : t ∈ Ioo (-(((⌈|t|⌉₊ + 1 : ℕ) : ℝ) + 1)) (((⌈|t|⌉₊ + 1 : ℕ) : ℝ) + 1) :=
      abs_lt.1 (by push_cast; linarith [Nat.le_ceil |t|])
    rw [loc t (lt_add_one _)]
    refine (hα _ t hmem).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_abs.tendsto t).eventually (gt_mem_nhds (lt_add_one |t|))] with s hs
    exact loc s hs
  have hβ0 : β 0 = (1, 0) := h0 _
  have d1 : ∀ t i, HasDerivAt (fun t => (β t).1 i) ((β t).2 i) t := fun t i =>
    (hasDerivAt_pi.1 ((ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin d → ℝ)).hasFDerivAt.comp_hasDerivAt
      t (hβ t))) i
  have d2 : ∀ t i, HasDerivAt (fun t => (β t).2 i) (rate ω (β t).1 i) t := fun t i =>
    (hasDerivAt_pi.1 ((ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin d → ℝ)).hasFDerivAt.comp_hasDerivAt
      t (hβ t))) i
  have h1 : ∀ i, (β 0).1 i = 1 := fun i => by rw [hβ0]; rfl
  have h2 : ∀ i, (β 0).2 i = 0 := fun i => by rw [hβ0]; rfl
  have hge : ∀ t i, 1 ≤ (β t).1 i := fun t i =>
    one_le_of_convex (fun t => d1 t i) (fun t => d2 t i) (h1 i) (h2 i) (fun t => (rate_mem ω _ i).1) t
  exact ⟨fun t => (β t).1, fun t => (β t).2, d1, fun t i => rate_eq ω (hge t) i ▸ d2 t i, h1, h2,
    fun t i => zero_lt_one.trans_le (hge t i)⟩

/-- **There is only one solution.** -/
theorem IsScaling.unique {ω : Fin d → ℝ} {b v b₁ v₁ : ℝ → Fin d → ℝ} (h : IsScaling ω b v)
    (h₁ : IsScaling ω b₁ v₁) : b = b₁ ∧ v = v₁ := by
  obtain ⟨K, hK⟩ := lipschitz_flow ω
  have sol : ∀ {b v}, IsScaling ω b v → ∀ t, HasDerivAt (fun t => (b t, v t)) (flow ω (b t, v t)) t :=
    fun h t => (hasDerivAt_pi.2 fun i => h.deriv t i).prodMk
      (hasDerivAt_pi.2 fun i => by simpa only [rate_eq ω (h.one_le t)] using h.deriv_speed t i)
  have := ODE_solution_unique_univ (v := fun _ => flow ω) (s := fun _ => univ) (t₀ := 0)
    (fun _ => hK.lipschitzOnWith) (fun t => ⟨sol h t, mem_univ _⟩) (fun t => ⟨sol h₁ t, mem_univ _⟩)
    (Prod.ext (funext fun i => (h.one i).trans (h₁.one i).symm)
      (funext fun i => (h.rest i).trans (h₁.rest i).symm))
  exact ⟨funext fun t => congrArg Prod.fst (congrFun this t),
    funext fun t => congrArg Prod.snd (congrFun this t)⟩

/-- Axes with the same frequency stay equally long. -/
theorem IsScaling.eq_of_eq {ω : Fin d → ℝ} {b v : ℝ → Fin d → ℝ} (h : IsScaling ω b v) {i j : Fin d}
    (hij : ω i = ω j) (t : ℝ) : b t i = b t j := by
  let σ := Equiv.swap i j
  have hσ : ∀ k, ω (σ k) = ω k := fun k => by
    rcases eq_or_ne k i with rfl | hi
    · rw [Equiv.swap_apply_left, hij]
    rcases eq_or_ne k j with rfl | hj
    · rw [Equiv.swap_apply_right, hij]
    · rw [Equiv.swap_apply_of_ne_of_ne hi hj]
  have h₁ : IsScaling ω (fun t k => b t (σ k)) fun t k => v t (σ k) :=
    { deriv := fun t k => h.deriv t (σ k)
      deriv_speed := fun t k => by
        rw [Equiv.prod_comp σ (fun k => b t k), ← hσ k]; exact h.deriv_speed t (σ k)
      one := fun k => h.one _
      rest := fun k => h.rest _
      pos := fun t k => h.pos t _ }
  have := congrFun (congrFun (h.unique h₁).1 t) i
  simpa [σ] using this

/-- **The tight axis is the fast one**: in units of the trap frequencies the speeds `ḃᵢ/ωᵢ` are ordered
like the frequencies at every time, before and after the lengths have crossed. -/
theorem IsScaling.speed_div_mono {ω : Fin d → ℝ} {b v : ℝ → Fin d → ℝ} (h : IsScaling ω b v)
    (hω : ∀ i, 0 < ω i) {i j : Fin d} (hij : ω j ≤ ω i) {t : ℝ} (ht : 0 ≤ t) :
    v t j / ω j ≤ v t i / ω i := by
  rcases hij.eq_or_lt with he | hlt
  · have hb : (fun t => b t i) = fun t => b t j := funext fun t => h.eq_of_eq he.symm t
    have hv : v t i = v t j := (h.deriv t i).unique (by rw [hb]; exact h.deriv t j)
    rw [hv, he]
  · obtain ⟨t₁, h1, hl, he⟩ := (h.pair hω hlt).exists_meet
    rcases le_total t t₁ with h2 | h2
    · rcases ht.eq_or_lt with rfl | h0
      · simp [h.rest]
      · exact ((h.pair hω hlt).slope_neg h0 fun s hs => hl s ⟨hs.1.le, hs.2.trans_le h2⟩).le
    · obtain ⟨δ, hδ, hgap⟩ :=
        (h.pair hω hlt).gap_after h1 hl he fun t ht => h.energy_after hω j h1.le ht
      exact sub_nonneg.1 (hδ.le.trans (hgap t h2).2)

/-- **An infinitely long tube**, with no confinement along the third axis, expands across as
`√(1 + ω²t²)` and not at all along. -/
theorem isScaling_tube (w : ℝ) :
    IsScaling ![w, w, 0] (fun t => ![√(1 + w ^ 2 * t ^ 2), √(1 + w ^ 2 * t ^ 2), 1])
      fun t => ![w ^ 2 * t / √(1 + w ^ 2 * t ^ 2), w ^ 2 * t / √(1 + w ^ 2 * t ^ 2), 0] := by
  have hp : ∀ t : ℝ, 0 < 1 + w ^ 2 * t ^ 2 := fun t => by positivity
  have hs : ∀ t : ℝ, 0 < √(1 + w ^ 2 * t ^ 2) := fun t => Real.sqrt_pos.2 (hp t)
  have d1 : ∀ t : ℝ, HasDerivAt (fun t => √(1 + w ^ 2 * t ^ 2)) (w ^ 2 * t / √(1 + w ^ 2 * t ^ 2)) t :=
    fun t => by
      have h1 : HasDerivAt (fun t : ℝ => 1 + w ^ 2 * t ^ 2) (w ^ 2 * (2 * t)) t := by
        simpa using ((hasDerivAt_pow 2 t).const_mul (w ^ 2)).const_add 1
      refine (h1.sqrt (hp t).ne').congr_deriv ?_
      have := (hs t).ne'
      field_simp
  have d2 : ∀ t : ℝ, HasDerivAt (fun t => w ^ 2 * t / √(1 + w ^ 2 * t ^ 2))
      (w ^ 2 / (√(1 + w ^ 2 * t ^ 2) * (√(1 + w ^ 2 * t ^ 2) * √(1 + w ^ 2 * t ^ 2) * 1))) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => w ^ 2 * t) (w ^ 2) t := by
      simpa using (hasDerivAt_id t).const_mul (w ^ 2)
    refine (h1.div (d1 t) (hs t).ne').congr_deriv ?_
    have := (hs t).ne'
    have hsq : √(1 + w ^ 2 * t ^ 2) ^ 2 = 1 + w ^ 2 * t ^ 2 := Real.sq_sqrt (hp t).le
    field_simp
    rw [hsq]; ring
  refine ⟨fun t i => ?_, fun t i => ?_, fun i => ?_, fun i => ?_, fun t i => ?_⟩
  · fin_cases i
    · exact d1 t
    · exact d1 t
    · exact hasDerivAt_const t (1 : ℝ)
  · rw [Fin.prod_univ_three]
    fin_cases i
    · exact d2 t
    · exact d2 t
    · simpa using hasDerivAt_const t (0 : ℝ)
  · fin_cases i <;> simp
  · fin_cases i <;> simp
  · fin_cases i
    · exact hs t
    · exact hs t
    · exact one_pos

end PhyslibColdAtoms.TimeOfFlight
