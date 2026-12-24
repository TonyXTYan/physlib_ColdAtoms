/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import PhyslibColdAtoms.Scattering.Coupling
import PhyslibColdAtoms.Scattering.LowEnergy

/-!
# Two atoms in a large sphere: the energy that the contact term reproduces

## Overview

Two atoms are kept within a distance `L` of each other: the relative wave vanishes at `r = L`.
Without interaction the s-wave levels are `E⁰ₙ = ħ²(nπ/L)²/m`. This file finds the levels with the
true potential for large `L` and compares the shift with first-order perturbation theory for a
contact term `g δ(x₁ - x₂)`, which is `g |φₙ(0)|²`.

The two agree exactly when `g = 4πħ²a/m`. This is a second, independent reading of the coupling: the
first is `∫ V ψ₀ d³x` in `Coupling.lean`. It holds with a hard core too, where `V` itself could
never be treated as a small perturbation.

## Key results

* `ShortRange.exists_level` : for large `L` there is a level with `kL` within `1` of `nπ`.
* `ShortRange.tendsto_level_shift` : for any such levels, `L³(k² - (nπ/L)²) → 2π²n²a`.
* `freePairWave`, `integral_freePairWave_sq`, `tendsto_freePairWave` : the free level is normalised
  and has `|φₙ(0)|² = πn²/(2L³)`.
* `ShortRange.tendsto_energy_sub_contact` : **`L³ (Eₙ - E⁰ₙ - g|φₙ(0)|²) → 0` for `g = 4πħ²a/m`**.
* `ShortRange.eq_coupling_of_tendsto` : no other `g` does this.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter Constants
open scoped Topology

namespace ShortRange

variable (S : ShortRange)

/-! ## A. The levels with the true potential -/

/-- The condition for a level in terms of the distance `θ = kL - nπ` to the free level. -/
lemma level_iff {k : ℝ} (hk : k ≠ 0) (n : ℕ) {L : ℝ} (hL : S.range ≤ L) :
    S.u k L = 0 ↔ S.cosPart k * Real.sin (k * L - n * Real.pi) +
      S.sinPart k * Real.cos (k * L - n * Real.pi) = 0 := by
  have h := S.k_mul_u hk hL
  have e : k * L = (k * L - n * Real.pi) + n * Real.pi := by ring
  have h1 : ((-1 : ℝ) ^ n) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [e, Real.sin_add_nat_mul_pi, Real.cos_add_nat_mul_pi] at h
  constructor
  · intro h0
    rw [h0, mul_zero] at h
    refine (mul_eq_zero.1 (?_ : (-1 : ℝ) ^ n * _ = 0)).resolve_left h1
    linear_combination -h
  · intro h0
    refine (mul_eq_zero.1 (?_ : k * S.u k L = 0)).resolve_left hk
    linear_combination h + (-1 : ℝ) ^ n * h0

lemma one_lt_nat_mul_pi {n : ℕ} (hn : 1 ≤ n) : 1 < n * Real.pi := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [Real.pi_gt_three]

/-- **Levels exist**: for `n ≥ 1` and every large enough `L` there is a level with `kL` within `1`
of its free value `nπ`. -/
theorem exists_level (hp : S.p 0 S.range ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    ∀ᶠ L in atTop, ∃ k, 0 < k ∧ |k * L - n * Real.pi| ≤ 1 ∧ S.u k L = 0 := by
  have hπ := one_lt_nat_mul_pi hn
  -- the matching function at `kL = nπ + t`
  set F : ℝ → ℝ → ℝ := fun L t => S.cosPart ((n * Real.pi + t) / L) * Real.sin t +
    S.sinPart ((n * Real.pi + t) / L) * Real.cos t
  have hF : ∀ t, Tendsto (fun L => F L t) atTop (𝓝 (S.p 0 S.range * Real.sin t)) := fun t => by
    have h0 : Tendsto (fun L : ℝ => (n * Real.pi + t) / L) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h1 := (S.continuous_cosPart.tendsto 0).comp h0
    have h2 := (S.continuous_sinPart.tendsto 0).comp h0
    have h := (h1.mul_const (Real.sin t)).add (h2.mul_const (Real.cos t))
    rw [S.sinPart_zero, S.cosPart_zero, zero_mul, add_zero] at h
    exact h
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hprod := (hF (-1)).mul (hF 1)
  have hneg : S.p 0 S.range * Real.sin (-1) * (S.p 0 S.range * Real.sin 1) < 0 := by
    rw [Real.sin_neg]
    have : 0 < (S.p 0 S.range * Real.sin 1) ^ 2 := by positivity
    nlinarith
  filter_upwards [hprod.eventually (gt_mem_nhds hneg), eventually_ge_atTop S.range,
    eventually_gt_atTop 0] with L hL hLR hL0
  have hc : ContinuousOn (F L) (uIcc (-1) 1) := by
    have h1 : Continuous fun t : ℝ => (n * Real.pi + t) / L := by fun_prop
    exact (((S.continuous_cosPart.comp h1).mul Real.continuous_sin).add
      ((S.continuous_sinPart.comp h1).mul Real.continuous_cos)).continuousOn
  have hz : (0 : ℝ) ∈ uIcc (F L (-1)) (F L 1) := by
    rw [mem_uIcc]
    rcases mul_neg_iff.1 hL with h | h
    · exact Or.inr ⟨h.2.le, h.1.le⟩
    · exact Or.inl ⟨h.1.le, h.2.le⟩
  obtain ⟨t, ht, hFt⟩ := intermediate_value_uIcc hc hz
  rw [uIcc_of_le (by norm_num)] at ht
  have hk : 0 < (n * Real.pi + t) / L := div_pos (by linarith [ht.1]) hL0
  have e : (n * Real.pi + t) / L * L - n * Real.pi = t := by field_simp; ring
  refine ⟨_, hk, ?_, (S.level_iff hk.ne' n hLR).2 ?_⟩
  · rw [e]; exact abs_le.2 ht
  · rw [e]; exact hFt

/-- **The shift of the levels**: `L³ (k² - (nπ/L)²) → 2π²n²a`. It holds for any choice of levels
`k(L)` with `kL` within `1` of `nπ`, and depends on the potential only through `a`. -/
theorem tendsto_level_shift (hp : S.p 0 S.range ≠ 0) {n : ℕ} (hn : 1 ≤ n) {k : ℝ → ℝ}
    (h1 : ∀ᶠ L in atTop, |k L * L - n * Real.pi| ≤ 1) (h0 : ∀ᶠ L in atTop, S.u (k L) L = 0) :
    Tendsto (fun L => L ^ 3 * (k L ^ 2 - (n * Real.pi / L) ^ 2)) atTop
      (𝓝 (2 * Real.pi ^ 2 * n ^ 2 * S.scatteringLength)) := by
  have hπ := one_lt_nat_mul_pi hn
  have hkne : ∀ᶠ L in atTop, k L ≠ 0 := by
    filter_upwards [h1] with L hL h
    rw [h, zero_mul, zero_sub, abs_neg, abs_of_pos (by linarith)] at hL
    linarith
  have hk0 : Tendsto k atTop (𝓝 0) := by
    have h2 : Tendsto (fun L : ℝ => (n * Real.pi + 1) / L) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [h1, eventually_gt_atTop 0] with L hL hL0
    rw [Real.norm_eq_abs, le_div_iff₀ hL0]
    have h3 := abs_sub_abs_le_abs_sub (k L * L) (n * Real.pi)
    rw [abs_mul, abs_of_pos hL0, abs_of_pos (by linarith : 0 < n * Real.pi)] at h3
    linarith
  have hk0' : Tendsto k atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2 ⟨hk0, hkne⟩
  have hC := S.tendsto_cosPart.comp hk0
  have hSk := S.tendsto_sinPart_div.comp hk0'
  have hS := S.tendsto_sinPart.comp hk0'
  rw [S.sub_eq_neg_mul hp] at hSk
  set θ : ℝ → ℝ := fun L => k L * L - n * Real.pi
  have heq : ∀ᶠ L in atTop, S.cosPart (k L) ≠ 0 ∧
      Real.sin (θ L) = -(S.sinPart (k L) / S.cosPart (k L) * Real.cos (θ L)) := by
    filter_upwards [h0, hkne, eventually_ge_atTop S.range, hC.eventually_ne hp] with L hL hk hLR hc
    have hc : S.cosPart (k L) ≠ 0 := hc
    refine ⟨hc, ?_⟩
    have := (S.level_iff hk n hLR).1 hL
    field_simp
    linear_combination this
  -- the distance to the free level goes to zero
  have hsin : Tendsto (fun L => Real.sin (θ L)) atTop (𝓝 0) := by
    have h2 := (hS.div hC hp).abs
    rw [zero_div, abs_zero] at h2
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [heq] with L hL
    rw [hL.2, norm_neg, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
  have hθ : Tendsto θ atTop (𝓝 0) := by
    have h2 := hsin.abs.const_mul (Real.pi / 2)
    rw [abs_zero, mul_zero] at h2
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [h1] with L hL
    have h3 := Real.mul_abs_le_abs_sin (hL.trans (by linarith [Real.pi_gt_three]) :
      |θ L| ≤ Real.pi / 2)
    rw [Real.norm_eq_abs]
    calc |θ L| = Real.pi / 2 * (2 / Real.pi * |θ L|) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  have hkL : Tendsto (fun L => k L * L) atTop (𝓝 (n * Real.pi)) := by
    have := hθ.add_const (n * Real.pi)
    rw [zero_add] at this
    refine this.congr fun L => ?_
    simp only [θ]; ring
  have hcos : Tendsto (fun L => Real.cos (θ L)) atTop (𝓝 1) := by
    have := (Real.continuous_cos.tendsto 0).comp hθ
    rwa [Real.cos_zero] at this
  have hsinc : Tendsto (fun L => Real.sinc (θ L)) atTop (𝓝 1) := by
    have := (Real.continuous_sinc.tendsto 0).comp hθ
    rwa [Real.sinc_zero] at this
  -- `L θ → n π a`
  have hLθ : Tendsto (fun L => L * θ L) atTop (𝓝 (S.scatteringLength * (n * Real.pi))) := by
    have h2 := (((hSk.mul hkL).mul hcos).div (hC.mul hsinc) (by simpa using hp)).neg
    have e : -(-(S.p 0 S.range * S.scatteringLength) * (n * Real.pi) * 1 / (S.p 0 S.range * 1)) =
        S.scatteringLength * (n * Real.pi) := by field_simp
    rw [e] at h2
    refine h2.congr' ?_
    filter_upwards [heq, hkne, hsinc.eventually_ne one_ne_zero] with L hL hk hs
    have h3 : Real.sin (θ L) = Real.sinc (θ L) * θ L := by
      rcases eq_or_ne (θ L) 0 with h | h
      · simp [h]
      · rw [Real.sinc_of_ne_zero h]; field_simp
    have h4 : θ L = -(S.sinPart (k L) / S.cosPart (k L) * Real.cos (θ L)) / Real.sinc (θ L) := by
      rw [← hL.2, h3]; field_simp
    have hc := hL.1
    simp only [Pi.div_apply, Function.comp_apply]
    conv_rhs => rw [h4]
    field_simp
  have h5 := hLθ.mul (hkL.add_const (n * Real.pi))
  have e : S.scatteringLength * (n * Real.pi) * (n * Real.pi + n * Real.pi) =
      2 * Real.pi ^ 2 * n ^ 2 * S.scatteringLength := by ring
  rw [e] at h5
  refine h5.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  simp only [θ]
  field_simp
  ring

end ShortRange

/-! ## B. The free levels and the contact term -/

/-- The `n`-th s-wave of two free atoms within a distance `L`: `sin(nπr/L)/(r√(2πL))`. -/
noncomputable def freePairWave (n : ℕ) (L r : ℝ) : ℝ :=
  Real.sin (n * Real.pi / L * r) / (r * √(2 * Real.pi * L))

/-- It is normalised: `∫_{|x| ≤ L} φₙ² d³x = 1`. -/
theorem integral_freePairWave_sq {n : ℕ} (hn : 1 ≤ n) {L : ℝ} (hL : 0 < L) :
    ∫ x in Metric.closedBall (0 : Space3) L, freePairWave n L ‖x‖ ^ 2 = 1 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hπ := Real.pi_pos
  set f : ℝ → ℝ := (Iic L).indicator fun r => freePairWave n L r ^ 2
  have h1 : ∫ x in Metric.closedBall (0 : Space3) L, freePairWave n L ‖x‖ ^ 2 =
      ∫ x : Space3, f ‖x‖ := by
    rw [← integral_indicator Metric.isClosed_closedBall.measurableSet]
    congr 1
    ext x
    simp only [f, indicator, mem_closedBall_zero_iff, mem_Iic]
  rw [h1, integral_radial_of_range hL.le fun r hr => by
    simp [f, not_le.2 hr]]
  have hq : n * Real.pi / L ≠ 0 := by positivity
  have h2 : ∫ r in (0 : ℝ)..L, r ^ 2 * f r =
      ∫ r in (0 : ℝ)..L, 1 / (2 * Real.pi * L) * Real.sin (n * Real.pi / L * r) ^ 2 := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hL.le] at hr
    have hs : √(2 * Real.pi * L) ^ 2 = 2 * Real.pi * L := Real.sq_sqrt (by positivity)
    simp only [f, indicator_of_mem (mem_Iic.2 hr.2), freePairWave]
    rw [div_pow, mul_pow, hs]
    rcases eq_or_ne r 0 with rfl | h
    · simp
    · field_simp
  rw [h2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun x => Real.sin x ^ 2) hq, integral_sin_sq]
  have h3 : n * Real.pi / L * L = n * Real.pi := by field_simp
  rw [h3, Real.sin_nat_mul_pi]
  simp only [mul_zero, Real.sin_zero, zero_mul, sub_zero, smul_eq_mul]
  field_simp
  ring

/-- Its value at contact: `φₙ(0) = nπ/(L√(2πL))`. -/
theorem tendsto_freePairWave (n : ℕ) (L : ℝ) :
    Tendsto (freePairWave n L) (𝓝[≠] 0) (𝓝 (n * Real.pi / L / √(2 * Real.pi * L))) := by
  have h := (ShortRange.tendsto_sin_mul_div (n * Real.pi / L)).div_const (√(2 * Real.pi * L))
  refine h.congr fun r => ?_
  rw [freePairWave, div_div, mul_comm r (n * Real.pi / L)]

/-- First-order energy of the contact term `g δ(x₁ - x₂)` in the `n`-th free level:
`g |φₙ(0)|²`. -/
noncomputable def contactEnergy (g : ℝ) (n : ℕ) (L : ℝ) : ℝ :=
  g * (n * Real.pi / L / √(2 * Real.pi * L)) ^ 2

lemma contactEnergy_eq (g : ℝ) (n : ℕ) {L : ℝ} (hL : 0 < L) :
    contactEnergy g n L = g * (Real.pi * n ^ 2 / (2 * L ^ 3)) := by
  have hπ := Real.pi_pos
  rw [contactEnergy, div_pow, Real.sq_sqrt (by positivity)]
  field_simp

namespace ShortRange

variable (S : ShortRange)

/-- The energy shift, compared with a contact term of any strength `g`. -/
lemma tendsto_energy_sub_contact_aux (hp : S.p 0 S.range ≠ 0) (m g : ℝ) {n : ℕ} (hn : 1 ≤ n)
    {k : ℝ → ℝ} (h1 : ∀ᶠ L in atTop, |k L * L - n * Real.pi| ≤ 1)
    (h0 : ∀ᶠ L in atTop, S.u (k L) L = 0) :
    Tendsto (fun L => L ^ 3 * (ℏ ^ 2 * k L ^ 2 / m - ℏ ^ 2 * (n * Real.pi / L) ^ 2 / m -
      contactEnergy g n L)) atTop
      (𝓝 (Real.pi * n ^ 2 / 2 * (4 * Real.pi * ℏ ^ 2 * S.scatteringLength / m - g))) := by
  have h := ((S.tendsto_level_shift hp hn h1 h0).const_mul (ℏ ^ 2 / m)).sub_const
    (g * (Real.pi * n ^ 2 / 2))
  have e : ℏ ^ 2 / m * (2 * Real.pi ^ 2 * n ^ 2 * S.scatteringLength) - g * (Real.pi * n ^ 2 / 2) =
      Real.pi * n ^ 2 / 2 * (4 * Real.pi * ℏ ^ 2 * S.scatteringLength / m - g) := by ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  rw [contactEnergy_eq g n hL]
  field_simp

/-- **The contact term reproduces the energy of two atoms.** With `g = 4πħ²a/m`, the true energy
shift of each s-wave level in a large sphere equals the first-order shift `g|φₙ(0)|²`, up to terms
smaller than `1/L³`. This holds for every short-range potential, with or without a hard core. -/
theorem tendsto_energy_sub_contact (hp : S.p 0 S.range ≠ 0) (m : ℝ) {n : ℕ} (hn : 1 ≤ n)
    {k : ℝ → ℝ} (h1 : ∀ᶠ L in atTop, |k L * L - n * Real.pi| ≤ 1)
    (h0 : ∀ᶠ L in atTop, S.u (k L) L = 0) :
    Tendsto (fun L => L ^ 3 * (ℏ ^ 2 * k L ^ 2 / m - ℏ ^ 2 * (n * Real.pi / L) ^ 2 / m -
      contactEnergy (4 * Real.pi * ℏ ^ 2 * S.scatteringLength / m) n L)) atTop (𝓝 0) := by
  have h := S.tendsto_energy_sub_contact_aux hp m
    (4 * Real.pi * ℏ ^ 2 * S.scatteringLength / m) hn h1 h0
  rwa [sub_self, mul_zero] at h

/-- **No other coupling does**: if a contact term of strength `g` reproduces the shift of one level,
then `g = 4πħ²a/m`. -/
theorem eq_coupling_of_tendsto (hp : S.p 0 S.range ≠ 0) (m : ℝ) {g : ℝ} {n : ℕ} (hn : 1 ≤ n)
    {k : ℝ → ℝ} (h1 : ∀ᶠ L in atTop, |k L * L - n * Real.pi| ≤ 1)
    (h0 : ∀ᶠ L in atTop, S.u (k L) L = 0)
    (hg : Tendsto (fun L => L ^ 3 * (ℏ ^ 2 * k L ^ 2 / m - ℏ ^ 2 * (n * Real.pi / L) ^ 2 / m -
      contactEnergy g n L)) atTop (𝓝 0)) :
    g = 4 * Real.pi * ℏ ^ 2 * S.scatteringLength / m := by
  have h := tendsto_nhds_unique hg (S.tendsto_energy_sub_contact_aux hp m g hn h1 h0)
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have h2 : Real.pi * (n : ℝ) ^ 2 / 2 ≠ 0 := by positivity
  linarith [(mul_eq_zero.1 h.symm).resolve_left h2]

/-- Levels as in `tendsto_energy_sub_contact` do exist, for every `n ≥ 1`. -/
theorem exists_levels (hp : S.p 0 S.range ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    ∃ k : ℝ → ℝ, (∀ᶠ L in atTop, 0 < k L) ∧ (∀ᶠ L in atTop, |k L * L - n * Real.pi| ≤ 1) ∧
      ∀ᶠ L in atTop, S.u (k L) L = 0 := by
  obtain ⟨k, hk⟩ := (S.exists_level hp hn).choice
  exact ⟨k, hk.mono fun _ h => h.1, hk.mono fun _ h => h.2.1, hk.mono fun _ h => h.2.2⟩

end ShortRange

end PhyslibColdAtoms.Scattering
