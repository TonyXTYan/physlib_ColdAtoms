/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.MomentaSlopes

/-!
# A collision keeps the angular momentum, so its wave is smooth across the angles

## Overview

The potential depends only on the distance, so a turned beam scatters into the turned final momenta. This is the conservation of the
angular momentum. If a small turn changes the beam by little, it changes the final momenta by little. No sum over partial waves with a power of `l`
is needed, which a slope of each `P_l` would bring in. Together with the slopes along each ray (`MomentaSlopes`) the final momenta of a smooth beam change
by at most `C M |K - K'|` between any two momenta.

## Key results

* `LongTail.outMomenta_turn` : **a turned beam gives the turned final momenta**.
* `exists_turn_to` : a turn that takes one direction to another and moves no other direction by more than four times as much.
* `LongTail.exists_outMomenta_le` : the final momenta are at most a constant times the largest amplitude of the beam.
* `LongTail.exists_outMomenta_lipschitz` : **the final momenta of a smooth beam change by at most `C M |K - K'|`**.

## Hypotheses

The potential is bounded outside the core and `|U| ≤ D/r⁶` from some distance on, and the beam has wave numbers from `k₁ > 0` to `k₂`. The constants are
shown to exist. They aren't worked out as numbers.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace

/-! ## A. Small turns -/

/-- The turn by a half around the line of a unit vector. -/
lemma halfTurn_apply {m : Space3} (hm : ‖m‖ = 1) (x : Space3) : (ℝ ∙ m).reflection x = (2 * ⟪m, x⟫_ℝ) • m - x := by
  rw [Submodule.reflection_apply, Submodule.starProjection_unit_singleton ℝ hm, two_smul, ← add_smul, ← two_mul]

/-- **A small turn from one direction to another** moves every vector by little. -/
lemma exists_turn_to (n n' : Direction) : ∃ T : Space3 ≃ₗᵢ[ℝ] Space3, T n = n' ∧ ∀ x, ‖T x - x‖ ≤ 4 * ‖(n : Space3) - n'‖ * ‖x‖ := by
  have h1 := norm_direction n
  have h2 := norm_direction n'
  rcases le_or_gt 1 ‖(n : Space3) - n'‖ with h | h
  · refine ⟨(ℝ ∙ ((n : Space3) - n'))ᗮ.reflection, Submodule.reflection_sub (h1.trans h2.symm), fun x => ?_⟩
    refine (norm_sub_le _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    nlinarith [norm_nonneg x]
  obtain ⟨s, hs⟩ : ∃ s, s = ‖(n : Space3) + n'‖ := ⟨_, rfl⟩
  have s1 : 2 - s ≤ ‖(n : Space3) - n'‖ := by
    have h3 : ‖(2 : ℝ) • (n : Space3)‖ ≤ ‖(n : Space3) + n'‖ + ‖(n : Space3) - n'‖ := by
      refine le_trans (le_of_eq ?_) (norm_add_le _ _)
      congr 1; module
    rw [norm_smul, h1, Real.norm_of_nonneg (by norm_num)] at h3
    rw [hs]; linarith
  have s0 : 0 < s := by linarith
  have s2 : s ≤ 2 := by rw [hs]; refine (norm_add_le _ _).trans ?_; rw [h1, h2]; norm_num
  have ss : s ^ 2 = 2 + 2 * ⟪(n : Space3), n'⟫_ℝ := by rw [hs, norm_add_sq_real, h1, h2]; ring
  obtain ⟨m, hm⟩ : ∃ m : Space3, m = s⁻¹ • ((n : Space3) + n') := ⟨_, rfl⟩
  have m1 : ‖m‖ = 1 := by rw [hm, norm_smul, ← hs, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ s0.ne']
  have mn : ⟪m, (n : Space3)⟫_ℝ = s / 2 := by
    rw [hm, real_inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq, h1, real_inner_comm]
    field_simp
    linarith
  have near : ‖(n : Space3) - m‖ ≤ ‖(n : Space3) - n'‖ := by
    have e : (n : Space3) - m = (2 : ℝ)⁻¹ • ((n : Space3) - n') + (2⁻¹ - s⁻¹) • ((n : Space3) + n') := by rw [hm]; module
    have h4 : |2⁻¹ - s⁻¹| = s⁻¹ - 2⁻¹ := by
      rw [abs_of_nonpos]; · ring
      rw [sub_nonpos]; exact inv_anti₀ s0 s2
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, ← hs, Real.norm_of_nonneg (by norm_num), Real.norm_eq_abs, h4]
    have h5 : (s⁻¹ - 2⁻¹) * s = (2 - s) / 2 := by field_simp
    rw [h5]; linarith
  refine ⟨(ℝ ∙ (n : Space3)).reflection.trans (ℝ ∙ m).reflection, ?_, fun x => ?_⟩
  · rw [LinearIsometryEquiv.trans_apply, halfTurn_apply h1, real_inner_self_eq_norm_sq, h1, halfTurn_apply m1]
    have e : (2 * (1 : ℝ) ^ 2) • (n : Space3) - n = n := by module
    rw [e, mn, hm, smul_smul, show 2 * (s / 2) * s⁻¹ = 1 by field_simp, one_smul, add_sub_cancel_left]
  · have e : x = (ℝ ∙ m).reflection ((ℝ ∙ m).reflection x) := (Submodule.reflection_reflection _ x).symm
    rw [LinearIsometryEquiv.trans_apply]
    conv_lhs => rw [e]
    rw [Submodule.reflection_reflection]
    conv_lhs => enter [1, 2]; rw [e]
    rw [← map_sub, LinearIsometryEquiv.norm_map, halfTurn_apply h1, halfTurn_apply m1]
    have e2 : (2 * ⟪(n : Space3), x⟫_ℝ) • (n : Space3) - x - ((2 * ⟪m, x⟫_ℝ) • m - x) =
        (2 * ⟪(n : Space3), x⟫_ℝ) • ((n : Space3) - m) + (2 * ⟪(n : Space3) - m, x⟫_ℝ) • m := by rw [inner_sub_left]; module
    rw [e2]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, m1, mul_one, norm_mul, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have a := abs_real_inner_le_norm (n : Space3) x
    have b := abs_real_inner_le_norm ((n : Space3) - m) x
    rw [h1, one_mul] at a
    simp only [Real.norm_eq_abs]
    have x0 := norm_nonneg x
    have q0 := norm_nonneg ((n : Space3) - m)
    calc _ ≤ 2 * ‖x‖ * ‖(n : Space3) - m‖ + 2 * (‖(n : Space3) - m‖ * ‖x‖) := by gcongr
      _ = 4 * ‖(n : Space3) - m‖ * ‖x‖ := by ring
      _ ≤ _ := by gcongr

/-! ## B. A turned beam -/

lemma IsPacket.turned {k₁ k₂ : ℝ} {φ : Space3 → ℂ} (h : IsPacket k₁ k₂ φ) (T : Space3 ≃ₗᵢ[ℝ] Space3) : IsPacket k₁ k₂ fun K => φ (T K) :=
  ⟨h.pos, h.le, h.continuous.comp T.continuous, fun K hK => h.range _ fun hs => hK (by
    have h1 : ‖T K‖ ∈ Icc k₁ k₂ := hs
    rwa [LinearIsometryEquiv.norm_map] at h1)⟩

lemma IsPacket.sub {k₁ k₂ : ℝ} {φ χ : Space3 → ℂ} (h : IsPacket k₁ k₂ φ) (h' : IsPacket k₁ k₂ χ) : IsPacket k₁ k₂ fun K => φ K - χ K :=
  ⟨h.pos, h.le, h.continuous.sub h'.continuous, fun K hK => by rw [h.range K hK, h'.range K hK, sub_zero]⟩

namespace LongTail

lemma ampAt_turn (L : LongTail) (T : Space3 ≃ₗᵢ[ℝ] Space3) (k : ℝ) (e x : Space3) : L.ampAt k (T e) (T x) = L.ampAt k e x := by
  simp only [ampAt, cosAngle, LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.norm_map]

/-- **A turned beam gives the turned final momenta**: the collision keeps the angular momentum. -/
theorem outMomenta_turn (L : LongTail) (T : Space3 ≃ₗᵢ[ℝ] Space3) (φ : Space3 → ℂ) (K : Space3) :
    L.outMomenta (fun K => φ (T K)) K = L.outMomenta φ (T K) := by
  rw [outMomenta, outMomenta, scatteredMomenta, scatteredMomenta, LinearIsometryEquiv.norm_map,
    ← integral_turn T fun e : Direction => φ (‖K‖ • (e : Space3)) * L.ampAt ‖K‖ e (T K)]
  simp only [coe_turn, ampAt_turn, map_smul]

variable {L : LongTail} {D R k₁ k₂ : ℝ} (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6)
include hR hD

lemma outMomenta_sub {φ χ : Space3 → ℂ} (h : Continuous φ) (h' : Continuous χ) (K : Space3) :
    L.outMomenta (fun K => φ K - χ K) K = L.outMomenta φ K - L.outMomenta χ K := by
  have e : (fun K => φ K - χ K) = fun K => φ K + (fun K => (-1) * χ K) K := funext fun K => by ring
  have h2 : Continuous fun K => (-1) * χ K := continuous_const.mul h'
  rw [e, outMomenta, scatteredMomenta_add hR hD h h2, scatteredMomenta_const_mul, outMomenta, outMomenta]
  ring

/-- The final momenta are at most a constant times the largest amplitude of the beam. -/
theorem exists_outMomenta_le (k₁ k₂ : ℝ) : ∃ C, 0 ≤ C ∧ ∀ {φ : Space3 → ℂ} {B : ℝ}, IsPacket k₁ k₂ φ → (∀ K, ‖φ K‖ ≤ B) → ∀ K, ‖L.outMomenta φ K‖ ≤ C * B := by
  by_cases hr : 0 < k₁ ∧ k₁ ≤ k₂
  swap
  · exact ⟨0, le_rfl, fun h _ => absurd ⟨h.pos, h.le⟩ hr⟩
  obtain ⟨hk₁, hk⟩ := hr
  obtain ⟨H, hH0, hH⟩ := exists_range_bound hR hD hk₁ hk
  have hk₂ : 0 < k₂ := hk₁.trans_le hk
  have hπ := Real.pi_pos
  refine ⟨1 + 2 * k₂ * H, by positivity, fun {φ B} h hB K => ?_⟩
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  rw [outMomenta]
  have s : ‖L.scatteredMomenta φ K‖ ≤ 2 * k₂ * H * B := by
    by_cases hK : K ∈ shell k₁ k₂
    swap
    · rw [scatteredMomenta_eq_zero h hK, norm_zero]; positivity
    rw [scatteredMomenta, norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, norm_norm,
      Real.norm_of_nonneg hπ.le, Complex.norm_ofNat]
    have i : ‖∫ e : Direction, φ (‖K‖ • (e : Space3)) * L.ampAt ‖K‖ e K ∂solidAngle‖ ≤ B * H * (4 * Real.pi) := by
      refine (norm_integral_le_of_norm_le_const (C := B * H) (ae_of_all _ fun e => ?_)).trans_eq (by rw [solidAngle_univ])
      rw [norm_mul]
      exact mul_le_mul (hB _) (hH ‖K‖ hK e (norm_direction e) K).1 (norm_nonneg _) B0
    calc _ ≤ k₂ / (2 * Real.pi) * (B * H * (4 * Real.pi)) := mul_le_mul (div_le_div_of_nonneg_right hK.2 (by positivity)) i (norm_nonneg _) (by positivity)
      _ = _ := by field_simp; ring
  refine (norm_add_le _ _).trans ((add_le_add (hB K) s).trans (le_of_eq (by ring)))

/-! ## C. Between any two momenta -/

/-- **The final momenta of a smooth beam are smooth in all directions.** `M` bounds the beam, its two slopes along each ray, and how much it changes between two momenta. -/
theorem exists_outMomenta_lipschitz (k₁ k₂ : ℝ) : ∃ C, 0 ≤ C ∧ ∀ {φ : Space3 → ℂ} {M : ℝ}, IsPacket k₁ k₂ φ → RayBounds M φ → (∀ K K', ‖φ K - φ K'‖ ≤ M * ‖K - K'‖) →
    ∀ K K', ‖L.outMomenta φ K - L.outMomenta φ K'‖ ≤ C * M * ‖K - K'‖ := by
  by_cases hr : 0 < k₁ ∧ k₁ ≤ k₂
  swap
  · exact ⟨0, le_rfl, fun h _ => absurd ⟨h.pos, h.le⟩ hr⟩
  obtain ⟨hk₁, hk⟩ := hr
  have hk₂ : 0 < k₂ := hk₁.trans_le hk
  obtain ⟨C₁, C₁0, h₁⟩ := exists_outMomenta_le hR hD k₁ k₂
  obtain ⟨C₂, C₂0, h₂⟩ := exists_outMomenta_rayBounds hR hD k₁ k₂
  refine ⟨C₂ + C₁ * (8 * k₂ / k₁), by positivity, fun {φ M} h hφ hl K K' => ?_⟩
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hφ.size 0)
  have rad := h₂ h hφ
  have out := isPacket_outMomenta hR hD h
  -- along a ray
  have ray : ∀ (n : Direction) (r r' : ℝ), ‖L.outMomenta φ (r • (n : Space3)) - L.outMomenta φ (r' • (n : Space3))‖ ≤ C₂ * M * |r - r'| := fun n r r' => by
    have := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := fun r : ℝ => L.outMomenta φ (r • (n : Space3))) (s := univ) (x := r') (y := r) (C := C₂ * M)
      (fun r _ => (rad.smooth n).differentiable (by simp) r) (fun r _ => rad.slope n r) convex_univ (mem_univ _) (mem_univ _)
    simpa using this
  -- across the rays
  have across : ∀ (n n' : Direction) (r : ℝ), 0 ≤ r → ‖L.outMomenta φ (r • (n : Space3)) - L.outMomenta φ (r • (n' : Space3))‖ ≤ C₁ * (4 * k₂ / k₁) * M * (r * ‖(n : Space3) - n'‖) := fun n n' r hr0 => by
    have nr : ∀ n : Direction, ‖r • (n : Space3)‖ = r := fun n => by rw [norm_smul, norm_direction, mul_one, Real.norm_of_nonneg hr0]
    by_cases hm : k₁ ≤ r
    swap
    · have z : ∀ n : Direction, L.outMomenta φ (r • (n : Space3)) = 0 := fun n => out.range _ fun hs => hm (by
        have h3 : ‖r • (n : Space3)‖ ∈ Icc k₁ k₂ := hs
        rw [nr] at h3; exact h3.1)
      rw [z, z, sub_zero, norm_zero]; positivity
    obtain ⟨T, hT, hT'⟩ := exists_turn_to n n'
    have e : L.outMomenta φ (r • (n' : Space3)) = L.outMomenta (fun K => φ (T K)) (r • (n : Space3)) := by rw [outMomenta_turn, map_smul, hT]
    rw [norm_sub_rev, e, ← outMomenta_sub hR hD (h.turned T).continuous h.continuous]
    refine (h₁ (B := M * (4 * ‖(n : Space3) - n'‖ * k₂)) ((h.turned T).sub h) (fun K => ?_) _).trans ?_
    · by_cases hK : K ∈ shell k₁ k₂
      · refine (hl _ _).trans ?_
        gcongr
        refine (hT' K).trans ?_
        gcongr
        exact hK.2
      · rw [(h.turned T).range K hK, h.range K hK, sub_zero, norm_zero]; positivity
    · have h4 : ‖(n : Space3) - n'‖ ≤ r / k₁ * ‖(n : Space3) - n'‖ := le_mul_of_one_le_left (norm_nonneg _) ((one_le_div hk₁).2 hm)
      calc _ ≤ C₁ * (M * (4 * (r / k₁ * ‖(n : Space3) - n'‖) * k₂)) := by gcongr
        _ = _ := by ring
  have dir : ∀ K : Space3, ∃ n : Direction, K = ‖K‖ • (n : Space3) := fun K => by
    by_cases hK : K = 0
    · exact ⟨⟨EuclideanSpace.single 0 1, by simp⟩, by rw [hK, norm_zero, zero_smul]⟩
    · exact ⟨⟨‖K‖⁻¹ • K, by simp [norm_smul, hK]⟩, by rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hK), one_smul]⟩
  obtain ⟨n, hn⟩ := dir K
  obtain ⟨n', hn'⟩ := dir K'
  have a : |‖K‖ - ‖K'‖| ≤ ‖K - K'‖ := abs_norm_sub_norm_le K K'
  have b : ‖K‖ * ‖(n : Space3) - n'‖ ≤ 2 * ‖K - K'‖ := by
    have e : ‖K‖ • ((n : Space3) - n') = (K - K') + (‖K'‖ - ‖K‖) • (n' : Space3) := by
      rw [smul_sub, ← hn, sub_smul, ← hn']; abel
    calc _ = ‖‖K‖ • ((n : Space3) - n')‖ := by rw [norm_smul, norm_norm]
      _ ≤ ‖K - K'‖ + ‖(‖K'‖ - ‖K‖) • (n' : Space3)‖ := by rw [e]; exact norm_add_le _ _
      _ ≤ _ := by rw [norm_smul, norm_direction, mul_one, Real.norm_eq_abs, abs_sub_comm]; linarith
  have e : L.outMomenta φ K - L.outMomenta φ K' = (L.outMomenta φ (‖K‖ • (n : Space3)) - L.outMomenta φ (‖K‖ • (n' : Space3))) +
      (L.outMomenta φ (‖K‖ • (n' : Space3)) - L.outMomenta φ (‖K'‖ • (n' : Space3))) := by rw [← hn, ← hn']; abel
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add (across n n' ‖K‖ (norm_nonneg _)) (ray n' ‖K‖ ‖K'‖)).trans ?_)
  calc _ ≤ C₁ * (4 * k₂ / k₁) * M * (2 * ‖K - K'‖) + C₂ * M * ‖K - K'‖ := by gcongr
    _ = _ := by ring

end LongTail

end PhyslibColdAtoms.Scattering
