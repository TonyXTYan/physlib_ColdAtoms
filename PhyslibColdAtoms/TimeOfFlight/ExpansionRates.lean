/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import PhyslibColdAtoms.TimeOfFlight.ScalingEquations

/-!
# How fast every axis of a released condensate expands

## Overview

`TimeOfFlight/MomentEquations` bounds what the quantum pressure does to a released condensate. The bound
is as good as the slowest axis allows, so it needs a function that no axis falls behind. Let `W` be the
tightest axis, and `κ` the smallest over the largest trap frequency. Then

`G(t) = 1 + κ² (b_W(t) - 1)`

has `G ≤ bⱼ` and `Ġ/G ≤ ḃⱼ/bⱼ` for every axis `j`, in every harmonic trap. In a round trap `G = b`.
The other quantity that enters is `∫ ωⱼ/(bⱼ G) dt`, for the worst axis. It is at most

`L(t) = (√6/κ) arctan(κ √(b_W(t) - 1))`,

which is below `√6 √(b_W - 1)`, whatever the shape of the trap, and below `√(3/2) π/κ` at all times.

## Key results

* `IsScaling.speed_ge`, `IsScaling.stretch_ge`, `IsScaling.stretch_le` : the growth of any axis compared
  with that of the tightest one.
* `Comparison`, `comparison` : `G` and `L` have the properties that the bounds use.
* `expansionLength_le_sqrt`, `expansionLength_le` : the two bounds on `L`.
-/

namespace PhyslibColdAtoms.TimeOfFlight

open Filter Topology Set
open Finset hiding Ico Ioo Icc Ioi

/-- A function with a non-negative slope inside an interval does not decrease. -/
theorem le_of_slope {f f' : ℝ → ℝ} {a c : ℝ} (hac : a ≤ c) (hf : ContinuousOn f (Icc a c))
    (h : ∀ t ∈ Ioo a c, HasDerivAt f (f' t) t) (h0 : ∀ t ∈ Ioo a c, 0 ≤ f' t) : f a ≤ f c := by
  rcases hac.eq_or_lt with rfl | hac
  · exact le_rfl
  obtain ⟨x, hx, e⟩ := exists_hasDerivAt_eq_slope f f' hac hf h
  have h1 := h0 x hx
  rw [e, le_div_iff₀ (sub_pos.2 hac)] at h1
  linarith

/-- What the bounds need of the functions `G` and `L`, with slopes `G'` and `L'`. -/
structure Comparison (ω : Fin 3 → ℝ) (b v : ℝ → Fin 3 → ℝ) (G G' L L' : ℝ → ℝ) : Prop where
  contG : ContinuousOn G (Ici 0)
  contL : ContinuousOn L (Ici 0)
  derivG : ∀ t, 0 < t → HasDerivAt G (G' t) t
  derivL : ∀ t, 0 < t → HasDerivAt L (L' t) t
  G_zero : G 0 = 1
  L_zero : L 0 = 0
  G_pos : ∀ t, 0 ≤ t → 0 < G t
  slow : ∀ t, 0 < t → ∀ j, G' t ≤ v t j / b t j * G t
  rate : ∀ t, 0 < t → ∀ j, ω j / b t j ≤ L' t * G t

namespace IsScaling

variable {ω : Fin 3 → ℝ} {b v : ℝ → Fin 3 → ℝ} (h : IsScaling ω b v) (hω : ∀ i, 0 < ω i)
  {i₀ j₀ : Fin 3} (hi : ∀ j, ω j ≤ ω i₀) (hj : ∀ j, ω j₀ ≤ ω j)

/-! ## A. All axes against the tightest one -/

include h in
theorem continuous_stretch (j : Fin 3) : Continuous fun t => b t j :=
  continuous_iff_continuousAt.2 fun t => (h.deriv t j).continuousAt

include h in
theorem continuous_speed (j : Fin 3) : Continuous fun t => v t j :=
  continuous_iff_continuousAt.2 fun t => (h.deriv_speed t j).continuousAt

include h hω hi in
theorem speed_le {t : ℝ} (ht : 0 ≤ t) (j : Fin 3) : v t j ≤ ω j / ω i₀ * v t i₀ := by
  have h1 := h.speed_div_mono hω (hi j) ht
  rw [div_le_iff₀ (hω j)] at h1
  calc v t j ≤ v t i₀ / ω i₀ * ω j := h1
    _ = _ := by ring

include h hω hi in
/-- No axis stretches more than in proportion to its frequency. -/
theorem stretch_le {t : ℝ} (ht : 0 ≤ t) (j : Fin 3) : b t j ≤ 1 + ω j / ω i₀ * (b t i₀ - 1) := by
  have h1 := le_of_slope (f := fun t => ω j / ω i₀ * b t i₀ - b t j)
    (f' := fun t => ω j / ω i₀ * v t i₀ - v t j) ht
    (((h.continuous_stretch i₀).const_mul _).sub (h.continuous_stretch j)).continuousOn
    (fun t _ => ((h.deriv t i₀).const_mul _).sub (h.deriv t j))
    fun t ht => sub_nonneg.2 (h.speed_le hω hi ht.1.le j)
  simp only [h.one] at h1
  linarith

include h hω hi in
theorem stretch_le_tight {t : ℝ} (ht : 0 ≤ t) (j : Fin 3) : b t j ≤ b t i₀ := by
  have h1 := h.stretch_le hω hi ht j
  have h2 : ω j / ω i₀ ≤ 1 := (div_le_one (hω i₀)).2 (hi j)
  have h3 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 (h.one_le t i₀))
  linarith

include h hω hi in
/-- Every axis has at least the share `(ωⱼ/ω_W)²` of the speed of the tightest one. -/
theorem speed_ge {t : ℝ} (ht : 0 ≤ t) (j : Fin 3) : (ω j / ω i₀) ^ 2 * v t i₀ ≤ v t j := by
  have h1 := le_of_slope (f := fun t => v t j - (ω j / ω i₀) ^ 2 * v t i₀)
    (f' := fun t => ω j ^ 2 / (b t j * ∏ k, b t k) -
      (ω j / ω i₀) ^ 2 * (ω i₀ ^ 2 / (b t i₀ * ∏ k, b t k))) ht
    ((h.continuous_speed j).sub ((h.continuous_speed i₀).const_mul _)).continuousOn
    (fun t _ => (h.deriv_speed t j).sub ((h.deriv_speed t i₀).const_mul _)) fun t ht => by
      have hB := h.volume_pos t
      have hbj := h.pos t j
      have hle := h.stretch_le_tight hω hi ht.1.le j
      have e : (ω j / ω i₀) ^ 2 * (ω i₀ ^ 2 / (b t i₀ * ∏ k, b t k)) =
          ω j ^ 2 / (b t i₀ * ∏ k, b t k) := by
        have := (hω i₀).ne'
        field_simp
      rw [e, sub_nonneg]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hbj hB)
        (mul_le_mul_of_nonneg_right hle hB.le)
  simp only [h.rest] at h1
  linarith

include h hω hi in
theorem stretch_ge {t : ℝ} (ht : 0 ≤ t) (j : Fin 3) :
    1 + (ω j / ω i₀) ^ 2 * (b t i₀ - 1) ≤ b t j := by
  have h1 := le_of_slope (f := fun t => b t j - (ω j / ω i₀) ^ 2 * b t i₀)
    (f' := fun t => v t j - (ω j / ω i₀) ^ 2 * v t i₀) ht
    ((h.continuous_stretch j).sub ((h.continuous_stretch i₀).const_mul _)).continuousOn
    (fun t _ => (h.deriv t j).sub ((h.deriv t i₀).const_mul _))
    fun t ht => sub_nonneg.2 (h.speed_ge hω hi ht.1.le j)
  simp only [h.one] at h1
  linarith

include h hω hi in
/-- The tightest axis carries at least a third of the energy of the expansion. -/
theorem speed_tight_ge {t : ℝ} (ht : 0 ≤ t) :
    2 * ω i₀ ^ 2 * (b t i₀ - 1) ≤ 3 * v t i₀ ^ 2 * b t i₀ := by
  have hb := h.pos t i₀
  have hw := hω i₀
  have h1 := h.sum_sq_eq hω t
  have h2 : ∑ j, (v t j / ω j) ^ 2 ≤ 3 * (v t i₀ / ω i₀) ^ 2 := by
    refine (sum_le_sum fun j _ => pow_le_pow_left₀
      (div_nonneg (h.speed_nonneg ht j) (hω j).le) (h.speed_div_mono hω (hi j) ht) 2).trans_eq ?_
    simp
  have h3 : 1 / ∏ j, b t j ≤ 1 / b t i₀ := one_div_le_one_div_of_le hb (h.le_volume t i₀)
  have h4 : 2 * (1 - 1 / b t i₀) ≤ 3 * (v t i₀ / ω i₀) ^ 2 := by linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (mul_pos (pow_pos hw 2) hb).le
  have e1 : ω i₀ ^ 2 * b t i₀ * (2 * (1 - 1 / b t i₀)) = 2 * ω i₀ ^ 2 * (b t i₀ - 1) := by
    field_simp
  have e2 : ω i₀ ^ 2 * b t i₀ * (3 * (v t i₀ / ω i₀) ^ 2) = 3 * v t i₀ ^ 2 * b t i₀ := by
    field_simp
  rwa [e1, e2] at h5

include h hω in
theorem one_lt_stretch {t : ℝ} (ht : 0 < t) (j : Fin 3) : 1 < b t j := by
  have h1 := h.ge_linear (s := t / 2) (t := t) (by linarith) j
  have h2 := h.one_le (t / 2) j
  have h3 := mul_pos (h.speed_pos (half_pos ht) (hω j)) (show 0 < t - t / 2 by linarith)
  linarith

end IsScaling

/-! ## B. The slowest factor and the length -/

/-- `G = 1 + κ² (b_W - 1)`. -/
noncomputable def slowFactor (κ : ℝ) (β : ℝ → ℝ) (t : ℝ) : ℝ := 1 + κ ^ 2 * (β t - 1)

/-- `L = (√6/κ) arctan(κ √(b_W - 1))`. -/
noncomputable def expansionLength (κ : ℝ) (β : ℝ → ℝ) (t : ℝ) : ℝ :=
  √6 / κ * Real.arctan (κ * √(β t - 1))

theorem expansionLength_nonneg {κ : ℝ} (hκ : 0 < κ) (β : ℝ → ℝ) (t : ℝ) : 0 ≤ expansionLength κ β t :=
  mul_nonneg (div_nonneg (Real.sqrt_nonneg _) hκ.le)
    (Real.arctan_nonneg.2 (mul_nonneg hκ.le (Real.sqrt_nonneg _)))

private theorem arctan_le {x : ℝ} (hx : 0 ≤ x) : Real.arctan x ≤ x := by
  have h1 := le_of_slope (f := fun x => x - Real.arctan x) (f' := fun x => 1 - 1 / (1 + x ^ 2)) hx
    (by fun_prop) (fun y _ => (hasDerivAt_id y).sub (Real.hasDerivAt_arctan y)) fun y _ => by
      rw [sub_nonneg, div_le_one (by positivity)]
      nlinarith [sq_nonneg y]
  simp only [Real.arctan_zero, sub_zero] at h1
  linarith

/-- A bound that does not see the shape of the trap. -/
theorem expansionLength_le_sqrt {κ : ℝ} (hκ : 0 < κ) (β : ℝ → ℝ) (t : ℝ) :
    expansionLength κ β t ≤ √6 * √(β t - 1) := by
  have h1 := arctan_le (mul_nonneg hκ.le (Real.sqrt_nonneg (β t - 1)))
  calc _ ≤ √6 / κ * (κ * √(β t - 1)) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by field_simp

/-- A bound that does not see the time. -/
theorem expansionLength_le {κ : ℝ} (hκ : 0 < κ) (β : ℝ → ℝ) (t : ℝ) :
    expansionLength κ β t ≤ √6 / κ * (Real.pi / 2) :=
  mul_le_mul_of_nonneg_left (Real.arctan_lt_pi_div_two _).le (by positivity)

namespace IsScaling

variable {ω : Fin 3 → ℝ} {b v : ℝ → Fin 3 → ℝ} (h : IsScaling ω b v) (hω : ∀ i, 0 < ω i)
  {i₀ j₀ : Fin 3} (hi : ∀ j, ω j ≤ ω i₀) (hj : ∀ j, ω j₀ ≤ ω j)

include h in
theorem hasDerivAt_slowFactor (κ t : ℝ) :
    HasDerivAt (slowFactor κ fun t => b t i₀) (κ ^ 2 * v t i₀) t :=
  (((h.deriv t i₀).sub_const 1).const_mul (κ ^ 2)).const_add 1

include h in
theorem one_le_slowFactor (κ t : ℝ) : 1 ≤ slowFactor κ (fun t => b t i₀) t := by
  have := mul_nonneg (sq_nonneg κ) (sub_nonneg.2 (h.one_le t i₀))
  rw [slowFactor]; linarith

include h hω hi hj in
/-- `G ≤ bⱼ`. -/
theorem slowFactor_le {t : ℝ} (ht : 0 ≤ t) (j : Fin 3) :
    slowFactor (ω j₀ / ω i₀) (fun t => b t i₀) t ≤ b t j := by
  refine le_trans ?_ (h.stretch_ge hω hi ht j)
  have h1 : (ω j₀ / ω i₀) ^ 2 ≤ (ω j / ω i₀) ^ 2 := pow_le_pow_left₀
    (div_nonneg (hω j₀).le (hω i₀).le) (div_le_div_of_nonneg_right (hj j) (hω i₀).le) 2
  have h2 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 (h.one_le t i₀))
  rw [slowFactor]; linarith

/-- The inequality behind `slowFactor_rate`. -/
private theorem rate_aux {w wj wm s β : ℝ} (hw : 0 < w) (hwm : 0 < wm) (h1 : wm ≤ wj)
    (hs : 0 ≤ s) (hβ0 : 0 < β) (hβ : β ≤ 1 + wj / w * s) :
    wm ^ 2 * β ^ 2 ≤ wj ^ 2 * ((1 + s) * (1 + (wm / w) ^ 2 * s)) := by
  have hwj : 0 < wj := hwm.trans_le h1
  obtain ⟨k, hk⟩ : ∃ k, wj / w = k := ⟨_, rfl⟩
  have ek : wj = k * w := by rw [← hk]; field_simp
  have hk0 : 0 < k := by rw [← hk]; positivity
  rw [hk] at hβ
  have a1 : β ^ 2 ≤ (1 + k * s) ^ 2 := pow_le_pow_left₀ hβ0.le hβ 2
  have a2 : (1 + k * s) ^ 2 ≤ (1 + s) * (1 + k ^ 2 * s) := by
    nlinarith [mul_nonneg hs (sq_nonneg (1 - k))]
  have a3 : wm ^ 2 * (1 + k ^ 2 * s) ≤ wj ^ 2 * (1 + (wm / w) ^ 2 * s) := by
    have e : wj ^ 2 * (1 + (wm / w) ^ 2 * s) = wj ^ 2 + wm ^ 2 * (k ^ 2 * s) := by
      rw [ek]; field_simp
    have h3 : wm ^ 2 ≤ wj ^ 2 := pow_le_pow_left₀ hwm.le h1 2
    rw [e]; linarith
  calc wm ^ 2 * β ^ 2 ≤ wm ^ 2 * ((1 + s) * (1 + k ^ 2 * s)) :=
        mul_le_mul_of_nonneg_left (a1.trans a2) (sq_nonneg _)
    _ = (1 + s) * (wm ^ 2 * (1 + k ^ 2 * s)) := by ring
    _ ≤ (1 + s) * (wj ^ 2 * (1 + (wm / w) ^ 2 * s)) :=
        mul_le_mul_of_nonneg_left a3 (by linarith)
    _ = _ := by ring

include h hω hi hj in
/-- `Ġ/G ≤ ḃⱼ/bⱼ`: no axis grows at a lower relative rate than `G`. -/
theorem slowFactor_rate {t : ℝ} (ht : 0 ≤ t) (j : Fin 3) :
    (ω j₀ / ω i₀) ^ 2 * v t i₀ ≤ v t j / b t j * slowFactor (ω j₀ / ω i₀) (fun t => b t i₀) t := by
  obtain ⟨κ, hκ⟩ : ∃ κ, ω j₀ / ω i₀ = κ := ⟨_, rfl⟩
  have hbj := h.pos t j
  have hw := (hω i₀).ne'
  have dG : ∀ t, HasDerivAt (fun t => 1 + κ ^ 2 * (b t i₀ - 1)) (κ ^ 2 * v t i₀) t := fun t =>
    (((h.deriv t i₀).sub_const 1).const_mul (κ ^ 2)).const_add 1
  have dX : ∀ t, HasDerivAt (fun t => v t j * (1 + κ ^ 2 * (b t i₀ - 1)) - b t j * (κ ^ 2 * v t i₀))
      ((ω j ^ 2 * (b t i₀ * (1 + κ ^ 2 * (b t i₀ - 1))) - ω j₀ ^ 2 * b t j ^ 2) /
        (b t j * b t i₀ * ∏ k, b t k)) t := fun t => by
    have hB := (h.volume_pos t).ne'
    have hb := (h.pos t j).ne'
    have hb0 := (h.pos t i₀).ne'
    refine (((h.deriv_speed t j).mul (dG t)).sub
      ((h.deriv t j).mul ((h.deriv_speed t i₀).const_mul (κ ^ 2)))).congr_deriv ?_
    have e : ω j₀ = κ * ω i₀ := by rw [← hκ]; field_simp
    rw [e]
    generalize ∏ k, b t k = B at hB ⊢
    field_simp
    ring
  have key := le_of_slope ht
    (continuous_iff_continuousAt.2 fun t => (dX t).continuousAt).continuousOn
    (fun t _ => dX t) fun t ht => by
      have hB := h.volume_pos t
      have hb := h.pos t j
      have hb0 := h.pos t i₀
      have a := rate_aux (hω i₀) (hω j₀) (hj j) (sub_nonneg.2 (h.one_le t i₀)) hb
        (h.stretch_le hω hi ht.1.le j)
      rw [add_sub_cancel, hκ] at a
      exact div_nonneg (sub_nonneg.2 a) (by positivity)
  simp only [h.rest, mul_zero, zero_mul, sub_zero] at key
  rw [hκ, slowFactor, div_mul_eq_mul_div, le_div_iff₀ hbj]
  linarith

include h hω hi hj in
/-- **Both comparison functions exist for every harmonic trap.** -/
theorem comparison : Comparison ω b v (slowFactor (ω j₀ / ω i₀) fun t => b t i₀)
    (fun t => (ω j₀ / ω i₀) ^ 2 * v t i₀) (expansionLength (ω j₀ / ω i₀) fun t => b t i₀)
    (fun t => √6 / 2 * (v t i₀ / (√(b t i₀ - 1) *
      slowFactor (ω j₀ / ω i₀) (fun t => b t i₀) t))) := by
  set κ := ω j₀ / ω i₀ with hκdef
  have hκ : 0 < κ := div_pos (hω j₀) (hω i₀)
  have hGc : Continuous (slowFactor κ fun t => b t i₀) := continuous_iff_continuousAt.2 fun t =>
    (h.hasDerivAt_slowFactor κ t).continuousAt
  have hbc := h.continuous_stretch i₀
  refine
    { contG := hGc.continuousOn
      contL := by unfold expansionLength; fun_prop
      derivG := fun t _ => h.hasDerivAt_slowFactor κ t
      derivL := fun t ht => ?_
      G_zero := by simp [slowFactor, h.one]
      L_zero := by simp [expansionLength, h.one]
      G_pos := fun t _ => zero_lt_one.trans_le (h.one_le_slowFactor κ t)
      slow := fun t ht j => h.slowFactor_rate hω hi hj ht.le j
      rate := fun t ht j => ?_ }
  · have hs := sub_pos.2 (h.one_lt_stretch hω ht i₀)
    have hs' := Real.sqrt_pos.2 hs
    have hsq : √(b t i₀ - 1) ^ 2 = b t i₀ - 1 := Real.sq_sqrt hs.le
    refine (((((h.deriv t i₀).sub_const 1).sqrt hs.ne').const_mul κ).arctan.const_mul
      (√6 / κ)).congr_deriv ?_
    rw [slowFactor, mul_pow, hsq]
    have : 0 < 1 + κ ^ 2 * (b t i₀ - 1) := by positivity
    field_simp
  · have hs := sub_pos.2 (h.one_lt_stretch hω ht i₀)
    have hs' := Real.sqrt_pos.2 hs
    have hsq : √(b t i₀ - 1) ^ 2 = b t i₀ - 1 := Real.sq_sqrt hs.le
    have hG := zero_lt_one.trans_le (h.one_le_slowFactor (i₀ := i₀) κ t)
    have hb := h.pos t j
    have hb0 := h.pos t i₀
    have hw := hω i₀
    have hwj := hω j
    have hv := h.speed_nonneg ht.le i₀
    have e : √6 / 2 * (v t i₀ / (√(b t i₀ - 1) * slowFactor κ (fun t => b t i₀) t)) *
        slowFactor κ (fun t => b t i₀) t = √6 / 2 * v t i₀ / √(b t i₀ - 1) := by field_simp
    rw [e, div_le_div_iff₀ hb hs']
    refine le_of_sq_le_sq ?_ (by positivity)
    have h6 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    rw [mul_pow, mul_pow, mul_pow, div_pow, h6, hsq]
    -- `ωⱼ² b_W ≤ ω_W² bⱼ²`
    have a1 : ω j ^ 2 * b t i₀ ≤ ω i₀ ^ 2 * b t j ^ 2 := by
      obtain ⟨k, hk⟩ : ∃ k, ω j / ω i₀ = k := ⟨_, rfl⟩
      have ek : ω j = k * ω i₀ := by rw [← hk]; field_simp
      have hk0 : 0 < k := by rw [← hk]; positivity
      have hk1 : k ≤ 1 := by rw [← hk]; exact (div_le_one hw).2 (hi j)
      have a2 := h.stretch_ge hω hi ht.le j
      rw [hk] at a2
      have a3 : (1 + k ^ 2 * (b t i₀ - 1)) ^ 2 ≤ b t j ^ 2 := pow_le_pow_left₀ (by positivity) a2 2
      have a4 : k ^ 2 * b t i₀ ≤ (1 + k ^ 2 * (b t i₀ - 1)) ^ 2 := by
        nlinarith [mul_nonneg (sq_nonneg k) hs.le, sq_nonneg (k ^ 2 * (b t i₀ - 1)),
          mul_nonneg (sub_nonneg.2 hk1) (by linarith : 0 ≤ 1 + k)]
      rw [ek]
      calc (k * ω i₀) ^ 2 * b t i₀ = ω i₀ ^ 2 * (k ^ 2 * b t i₀) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (a4.trans a3) (sq_nonneg _)
    have a5 := h.speed_tight_ge hω hi ht.le
    refine le_of_mul_le_mul_right ?_ hb0
    calc ω j ^ 2 * (b t i₀ - 1) * b t i₀ = (ω j ^ 2 * b t i₀) * (b t i₀ - 1) := by ring
      _ ≤ (ω i₀ ^ 2 * b t j ^ 2) * (b t i₀ - 1) := mul_le_mul_of_nonneg_right a1 hs.le
      _ = b t j ^ 2 / 2 * (2 * ω i₀ ^ 2 * (b t i₀ - 1)) := by ring
      _ ≤ b t j ^ 2 / 2 * (3 * v t i₀ ^ 2 * b t i₀) := mul_le_mul_of_nonneg_left a5 (by positivity)
      _ = _ := by ring

end IsScaling

end PhyslibColdAtoms.TimeOfFlight
