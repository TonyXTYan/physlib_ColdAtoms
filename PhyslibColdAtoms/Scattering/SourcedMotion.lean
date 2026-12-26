/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.OneMotion

/-!
# How far a motion is from a wave that nearly solves the equation

## Overview

Let `Φ` be a motion with the energy `T - β`, and let `w` be a wave that solves the same equation up to a source,
`w' + i c (T - β) w = F`. The distance between the two changes by at most `∫ ‖F‖ dt`, because the flow keeps every
distance. So if they meet in the end, their distance at the time `t` is at most what the source still adds from `t` on
(Cook's argument).

## Key results

* `EnergyOn.IsMotion.hasDerivAt_resolvent` : the slope of `R Φ` in time, with the inverse energy `R`.
* `EnergyOn.IsMotion.hasDerivAt_inner` : the slope of `⟪Φ, w⟫` is `⟪Φ, F⟫`.
* `EnergyOn.IsMotion.norm_sub_le` : **the distance grows by the source at most**.
* `EnergyOn.IsMotion.norm_sub_le_of_tendsto` : **the distance of two waves that meet in the end**.
-/

namespace PhyslibColdAtoms.Scattering

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate InnerProductSpace

namespace EnergyOn

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {D : Type*} [AddCommGroup D] [Module ℂ D]
  {E : EnergyOn H D} {β c : ℝ} {Φ : ℝ → H}

/-- The inverse energy makes a motion smooth in time. -/
lemma IsMotion.hasDerivAt_resolvent (h : E.IsMotion β c Φ) (hc : c ≠ 0) (t : ℝ) :
    HasDerivAt (fun t => E.resolvent (Φ t)) ((Complex.I * c * β) • E.resolvent (Φ t) - (Complex.I * c) • Φ t) t := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  have hX : HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, Φ s) (Φ t) t := (h.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hRX : HasDerivAt (fun t => E.resolvent (∫ s in (0 : ℝ)..t, Φ s)) (E.resolvent (Φ t)) t :=
    (E.resolvent.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hX
  have e : (fun t => E.resolvent (Φ t)) = fun t => E.resolvent (Φ 0) +
      ((Complex.I * c * β) • E.resolvent (∫ s in (0 : ℝ)..t, Φ s) - (Complex.I * c) • ∫ s in (0 : ℝ)..t, Φ s) := funext fun t => by
    have h1 := h.integral_eq hc 0 t
    obtain ⟨X, hX⟩ : ∃ X, X = ∫ s in (0 : ℝ)..t, Φ s := ⟨_, rfl⟩
    rw [← hX] at h1 ⊢
    rw [map_add, map_smul, map_smul, map_sub] at h1
    have h2 : (Complex.I * c) • X = (Complex.I * c * β) • E.resolvent X - (E.resolvent (Φ t) - E.resolvent (Φ 0)) := by
      conv_lhs => rw [h1]
      rw [smul_add, smul_smul, smul_smul, show Complex.I * c * (Complex.I / c) = -1 by field_simp; rw [Complex.I_sq]]
      module
    rw [h2]; abel
  rw [e]
  exact ((hRX.const_smul _).sub (hX.const_smul _)).const_add _

/-- **The product of a motion and a wave with a source.** -/
lemma IsMotion.hasDerivAt_inner (h : E.IsMotion β c Φ) (hc : c ≠ 0) {w : ℝ → H} {w' g : H} {t : ℝ} (hw : HasDerivAt w w' t)
    (hg : w t = E.resolvent g) :
    HasDerivAt (fun s => ⟪Φ s, w s⟫_ℂ) ⟪Φ t, w' + (Complex.I * c) • (g - (β : ℂ) • w t)⟫_ℂ t := by
  have h1 : HasDerivAt (fun s => ⟪Φ s, w s - w t⟫_ℂ) ⟪Φ t, w'⟫_ℂ t := by
    rw [hasDerivAt_iff_tendsto_slope] at hw ⊢
    have h2 : Tendsto (fun s => ⟪Φ s, slope w t s⟫_ℂ) (𝓝[≠] t) (𝓝 ⟪Φ t, w'⟫_ℂ) :=
      ((h.continuous.tendsto t).mono_left nhdsWithin_le_nhds).inner hw
    refine h2.congr fun s => ?_
    simp only [slope_def_module, sub_self, inner_zero_right, sub_zero]
    rw [← Complex.coe_smul (s - t)⁻¹, inner_smul_right, Complex.real_smul]
  have h3 : HasDerivAt (fun s => ⟪E.resolvent (Φ s), g⟫_ℂ) ⟪(Complex.I * c * β) • E.resolvent (Φ t) - (Complex.I * c) • Φ t, g⟫_ℂ t := by
    simpa using (h.hasDerivAt_resolvent hc t).inner ℂ (hasDerivAt_const t g)
  convert h1.add h3 using 1
  · funext s
    rw [Pi.add_apply, inner_sub_right, hg, ← E.resolvent_symm]; ring
  · rw [inner_add_right, inner_smul_right, inner_sub_right, inner_smul_right, inner_sub_left, inner_smul_left, inner_smul_left,
      hg, E.resolvent_symm]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; ring

/-- **The distance of a motion from a wave with a source** grows by the source at most. `b` bounds the size of the source and is
the slope of `B`. -/
theorem IsMotion.norm_sub_le (h : E.IsMotion β c Φ) (hc : c ≠ 0) {w w' g : ℝ → H} {b B : ℝ → ℝ} {t T : ℝ} (htT : t ≤ T)
    (hw : ∀ s ∈ Icc t T, HasDerivAt w (w' s) s) (hg : ∀ s ∈ Icc t T, w s = E.resolvent (g s))
    (hF : ∀ s ∈ Icc t T, ‖w' s + (Complex.I * c) • (g s - (β : ℂ) • w s)‖ ≤ b s) (hB : ∀ s ∈ Icc t T, HasDerivAt B (b s) s) :
    ‖Φ t - w t‖ ≤ ‖Φ T - w T‖ + (B T - B t) := by
  obtain ⟨U, U0, Ua, Un, hU⟩ := exists_motion E β hc
  have hΦ : ∀ s, Φ s = U s (Φ 0) := h.eq_of_start (hU (Φ 0)) hc (a := 0) (U0 _).symm
  have Ui : ∀ s x y, ⟪U s x, U s y⟫_ℂ = ⟪x, y⟫_ℂ := fun s x y =>
    (⟨(U s : H →ₗ[ℂ] H), Un s⟩ : H →ₗᵢ[ℂ] H).inner_map_map x y
  obtain ⟨v, hv⟩ : ∃ v, v = Φ t - w t := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, U t x = v := ⟨U (-t) v, by rw [Ua, add_neg_cancel, U0]⟩
  have nx : ‖x‖ = ‖v‖ := by rw [← hx, Un]
  have hd := fun s hs => (hU x).hasDerivAt_inner hc (hw s hs) (hg s hs)
  -- the product with the wave
  have h1 : ‖⟪U T x, w T⟫_ℂ - ⟪U t x, w t⟫_ℂ‖ ≤ ‖v‖ * (B T - B t) := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := t) (b := T) (f := fun s => ⟪U s x, w s⟫_ℂ - ⟪U t x, w t⟫_ℂ)
      (B := fun s => ‖v‖ * (B s - B t)) (B' := fun s => ‖v‖ * b s) (fun s hs => ((hd s hs).sub_const _).continuousAt.continuousWithinAt)
      (fun s hs => ((hd s (Ico_subset_Icc_self hs)).sub_const _).hasDerivWithinAt) (by simp) ?_ ?_ ?_ (right_mem_Icc.2 htT)
    · exact fun s hs => (((hB s hs).sub_const _).const_mul _).continuousAt.continuousWithinAt
    · exact fun s hs => (((hB s (Ico_subset_Icc_self hs)).sub_const _).const_mul _).hasDerivWithinAt
    · intro s hs
      refine (norm_inner_le_norm _ _).trans ?_
      rw [Un, nx]
      exact mul_le_mul_of_nonneg_left (hF s (Ico_subset_Icc_self hs)) (norm_nonneg _)
  -- the product with the motion stays the same
  have h2 : ⟪U T x, Φ T⟫_ℂ = ⟪U t x, Φ t⟫_ℂ := by rw [hΦ T, hΦ t, Ui, Ui]
  have h3 : ((‖v‖ ^ 2 : ℝ) : ℂ) = ⟪U T x, Φ T - w T⟫_ℂ + (⟪U T x, w T⟫_ℂ - ⟪U t x, w t⟫_ℂ) := by
    have h4 : ((‖v‖ ^ 2 : ℝ) : ℂ) = ⟪v, v⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [h4]
    nth_rewrite 1 [← hx]
    rw [hv, inner_sub_right, inner_sub_right, h2]; ring
  have h5 : ‖v‖ ^ 2 ≤ ‖v‖ * (‖Φ T - w T‖ + (B T - B t)) := by
    have h6 := congrArg norm h3
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at h6
    rw [h6, mul_add]
    refine (norm_add_le _ _).trans (add_le_add ?_ h1)
    refine (norm_inner_le_norm _ _).trans (le_of_eq ?_)
    rw [Un, nx]
  rw [← hv]
  by_cases hv0 : ‖v‖ = 0
  · rw [hv0] at h1 ⊢
    have h7 := monotoneOn_of_deriv_nonneg (convex_Icc t T) (f := B) (fun s hs => (hB s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hB s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => by rw [(hB s (interior_subset hs)).deriv]; exact (norm_nonneg _).trans (hF s (interior_subset hs)))
      (left_mem_Icc.2 htT) (right_mem_Icc.2 htT) htT
    linarith [norm_nonneg (Φ T - w T)]
  · rw [sq] at h5
    exact le_of_mul_le_mul_left h5 (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv0))

/-- **Two waves that meet in the end.** Their distance at the time `t` is at most what the source still adds, here `C/t` for a source of
the size `C/s²`. -/
theorem IsMotion.norm_sub_le_of_tendsto (h : E.IsMotion β c Φ) (hc : c ≠ 0) {w w' g : ℝ → H} {C t : ℝ} (ht : 0 < t)
    (hw : ∀ s, t ≤ s → HasDerivAt w (w' s) s) (hg : ∀ s, t ≤ s → w s = E.resolvent (g s))
    (hF : ∀ s, t ≤ s → ‖w' s + (Complex.I * c) • (g s - (β : ℂ) • w s)‖ ≤ C / s ^ 2)
    (hlim : Tendsto (fun s => ‖Φ s - w s‖) atTop (𝓝 0)) : ‖Φ t - w t‖ ≤ C / t := by
  have h1 : ∀ T, t ≤ T → ‖Φ t - w t‖ ≤ ‖Φ T - w T‖ + (-C / T - -C / t) := fun T hT => by
    refine h.norm_sub_le hc (b := fun s => C / s ^ 2) (B := fun s => -C / s) hT (fun s hs => hw s hs.1) (fun s hs => hg s hs.1)
      (fun s hs => hF s hs.1) fun s hs => ?_
    have hs0 : s ≠ 0 := (ht.trans_le hs.1).ne'
    have h2 := (hasDerivAt_inv hs0).const_mul (-C)
    rw [show -C * -(s ^ 2)⁻¹ = C / s ^ 2 by rw [div_eq_mul_inv]; ring] at h2
    simpa only [div_eq_mul_inv] using h2
  have h3 : Tendsto (fun T => ‖Φ T - w T‖ + (-C / T - -C / t)) atTop (𝓝 (0 + (0 - -C / t))) :=
    hlim.add ((tendsto_const_nhds.div_atTop tendsto_id).sub_const _)
  have h4 := ge_of_tendsto h3 ((eventually_ge_atTop t).mono h1)
  exact h4.trans_eq (by ring)

end EnergyOn
end PhyslibColdAtoms.Scattering
