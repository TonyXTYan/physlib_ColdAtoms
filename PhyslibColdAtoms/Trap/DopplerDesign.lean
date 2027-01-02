/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Trap.DopplerLimit

/-!
# Fastest linear cooling for a temperature budget

## Overview

Let `θ = k_B T / (ħΓ)` be the equilibrium energy in linewidth units
and let `a = α / (ħk²)` measure the friction. Cooling is faster at
larger friction for a fixed mass. With red detuning `d = Δ/Γ` the
six-beam model gives the exact tradeoff

`2θ - 1 - 12aθ² = (2d + 1)² / (-4d)`.

At a prescribed temperature the optimum is always half a linewidth
to the red. Adjust brightness to achieve that temperature. With only
a ceiling on temperature, it never pays to go hotter than `θ = 1`.

## Key results

* `energy_scale` and `damping_scale` relate the dimensionless model
  to physical units.
* `tradeoff` gives the penalty for any other red detuning.
* `damping_max` and `damping_max_iff` give the unrestricted maximum
  and the unique setting that achieves it.
* `cap_optimum` and `cap_unique` give the fastest setting at or below
  a prescribed equilibrium energy.
* `fastest_relaxation` gives the corresponding time scale at full speed.

## Hypotheses

Use equal plane waves in all six directions and the linear friction
and independent-recoil model at the centre. Vary detuning and the
common per-beam saturation freely. A ceiling in units of `ħΓ` must
exceed `1/2` to be attainable with nonzero cooling. This optimises the
linear decay rate, with no restriction on laser power or capture
velocity.
-/

namespace PhyslibColdAtoms.Doppler

noncomputable section

/-- Multiply the equilibrium energy in linewidth units by `ħΓ`. -/
theorem energy_scale (ħ Γ Δ s : ℝ) :
    energy ħ Γ Δ s = ħ * Γ * energy 1 1 (Δ / Γ) s := by
  simp [energy]
  ring

/-- Multiply the dimensionless friction coefficient by `ħk²`. -/
theorem damping_scale (ħ k Γ Δ s : ℝ) :
    damping ħ k Γ Δ s = ħ * k ^ 2 * damping 1 1 1 (Δ / Γ) s := by
  simp [damping]
  ring

/-- The saturation per beam that reaches `θ` at half a linewidth to the red. -/
def designSaturation (θ : ℝ) : ℝ := (2 * θ - 1) / 3

/-- The maximum friction at a given equilibrium energy, in units of `ħk²`. -/
def designDamping (θ : ℝ) : ℝ := (2 * θ - 1) / (12 * θ ^ 2)

/-- The exact detuning cost when both temperature and friction matter. -/
theorem tradeoff {d s : ℝ} (hd : d < 0) (hs : 0 ≤ s) :
    let θ := energy 1 1 d s
    2 * θ - 1 - 12 * damping 1 1 1 d s * θ ^ 2 = (2 * d + 1) ^ 2 / (-4 * d) := by
  simp [energy, damping]
  have := hd.ne
  field_simp
  ring

/-- The proposed setting reaches the target energy and the corresponding
friction simultaneously. -/
theorem design_at {θ : ℝ} (hθ : 1 / 2 < θ) :
    0 < designSaturation θ ∧
    energy 1 1 (-1 / 2) (designSaturation θ) = θ ∧
    damping 1 1 1 (-1 / 2) (designSaturation θ) = designDamping θ := by
  have ht : 0 < θ := by linarith
  unfold designSaturation energy damping designDamping
  refine ⟨by linarith, by ring, ?_⟩
  rw [show 1 + 6 * ((2 * θ - 1) / 3) + 4 * (-1 / 2 / 1) ^ 2 = 4 * θ by ring]
  field_simp
  ring

private theorem design_gap {d s : ℝ} (hd : d < 0) (hs : 0 < s) :
    let θ := energy 1 1 d s
    designDamping θ - damping 1 1 1 d s = (2 * d + 1) ^ 2 / (-4 * d) / (12 * θ ^ 2) := by
  intro θ
  have ht : 0 < θ := lt_trans (by norm_num) (above_limit (by norm_num) (by norm_num) hs hd)
  rw [← tradeoff hd hs.le, designDamping]
  change (2 * θ - 1) / (12 * θ ^ 2) - damping 1 1 1 d s =
    (2 * θ - 1 - 12 * damping 1 1 1 d s * θ ^ 2) / (12 * θ ^ 2)
  field_simp

/-- No other red-detuned setting cools faster at its equilibrium energy. -/
theorem damping_bound {d s : ℝ} (hd : d < 0) (hs : 0 < s) :
    damping 1 1 1 d s ≤ designDamping (energy 1 1 d s) := by
  rw [← sub_nonneg, design_gap hd hs]
  exact div_nonneg (div_nonneg (sq_nonneg _) (by linarith)) (by positivity)

/-- Equality at fixed temperature forces both the detuning and brightness. -/
theorem damping_bound_iff {d s : ℝ} (hd : d < 0) (hs : 0 < s) :
    damping 1 1 1 d s = designDamping (energy 1 1 d s) ↔
      d = -1 / 2 ∧ s = designSaturation (energy 1 1 d s) := by
  have ht : 0 < energy 1 1 d s := lt_trans (by norm_num)
    (above_limit (by norm_num) (by norm_num) hs hd)
  rw [eq_comm, ← sub_eq_zero, design_gap hd hs]
  have he : (2 * d + 1) ^ 2 / (-4 * d) / (12 * energy 1 1 d s ^ 2) = 0 ↔ 2 * d + 1 = 0 := by
    simp [div_eq_zero_iff, hd.ne, ht.ne']
  rw [he]
  constructor
  · intro h
    have h' : d = -1 / 2 := by linarith
    refine ⟨h', ?_⟩
    rw [h', designSaturation, energy]
    ring
  · rintro ⟨h, _⟩
    linarith

private theorem ceiling_gap {θ : ℝ} (hθ : 0 < θ) :
    1 / 12 - designDamping θ = (θ - 1) ^ 2 / (12 * θ ^ 2) := by
  unfold designDamping
  field_simp
  ring

private theorem ceiling_bound {θ : ℝ} (hθ : 0 < θ) : designDamping θ ≤ 1 / 12 := by
  rw [← sub_nonneg, ceiling_gap hθ]
  positivity

private theorem ceiling_eq {θ : ℝ} (hθ : 0 < θ) :
    designDamping θ = 1 / 12 ↔ θ = 1 := by
  rw [eq_comm, ← sub_eq_zero, ceiling_gap hθ]
  simp [div_eq_zero_iff, hθ.ne', sub_eq_zero]

/-- The largest linear friction coefficient across all red detunings
and positive intensities is `ħk²/12`. -/
theorem damping_max {ħ k Γ Δ s : ℝ} (hħ : 0 < ħ) (hΓ : 0 < Γ)
    (hΔ : Δ < 0) (hs : 0 < s) :
    damping ħ k Γ Δ s ≤ ħ * k ^ 2 / 12 := by
  have hd := div_neg_of_neg_of_pos hΔ hΓ
  have ht : 0 < energy 1 1 (Δ / Γ) s := lt_trans (by norm_num)
    (above_limit (by norm_num) (by norm_num) hs hd)
  rw [damping_scale, ← mul_one_div (ħ * k ^ 2)]
  exact mul_le_mul_of_nonneg_left ((damping_bound hd hs).trans (ceiling_bound ht)) (by positivity)

/-- The maximum is achieved only with `Δ = -Γ/2` and saturation
`1/3` per beam. -/
theorem damping_max_iff {ħ k Γ Δ s : ℝ} (hħ : 0 < ħ) (hk : 0 < k)
    (hΓ : 0 < Γ) (hΔ : Δ < 0) (hs : 0 < s) :
    damping ħ k Γ Δ s = ħ * k ^ 2 / 12 ↔ Δ = -Γ / 2 ∧ s = 1 / 3 := by
  have hd := div_neg_of_neg_of_pos hΔ hΓ
  have ht : 0 < energy 1 1 (Δ / Γ) s := lt_trans (by norm_num)
    (above_limit (by norm_num) (by norm_num) hs hd)
  rw [damping_scale, ← mul_one_div (ħ * k ^ 2), mul_right_inj' (by positivity : ħ * k ^ 2 ≠ 0)]
  constructor
  · intro he
    have he₁ := le_antisymm (damping_bound hd hs) ((ceiling_bound ht).trans he.ge)
    have he₂ := (ceiling_eq ht).mp (he₁.symm.trans he)
    obtain ⟨h₁, h₂⟩ := (damping_bound_iff hd hs).mp he₁
    rw [he₂, designSaturation] at h₂
    rw [div_eq_iff hΓ.ne'] at h₁
    constructor <;> linarith
  · rintro ⟨h₁, h₂⟩
    rw [h₂, div_eq_iff hΓ.ne' |>.mpr (show Δ = -1 / 2 * Γ by linarith)]
    norm_num [damping]

/-- For energies up to one linewidth, more thermal allowance permits
strictly faster cooling. -/
theorem design_strict {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y ≤ 1) :
    designDamping x < designDamping y := by
  have hy' := hx.trans hxy
  unfold designDamping
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hp : 0 < x + y - 2 * x * y := by
    linarith [mul_nonneg hx.le (sub_nonneg.mpr hy),
      mul_pos hy' (sub_pos.mpr (lt_of_lt_of_le hxy hy))]
  linarith [mul_pos (sub_pos.mpr hxy) hp]

/-- For a ceiling `T` on dimensionless equilibrium energy, the fastest
setting reaches the lower of `T` and one linewidth of energy. -/
theorem cap_optimum {T : ℝ} (hT : 1 / 2 < T) :
    let θ := min T 1
    let s₀ := designSaturation θ
    0 < s₀ ∧ energy 1 1 (-1 / 2) s₀ ≤ T ∧
    ∀ d s : ℝ, d < 0 → 0 < s → energy 1 1 d s ≤ T →
      damping 1 1 1 d s ≤ damping 1 1 1 (-1 / 2) s₀ := by
  intro θ s₀
  have hθ : 1 / 2 < θ := lt_min hT (by norm_num)
  obtain ⟨hs₀, hE, hα⟩ := design_at hθ
  refine ⟨hs₀, hE.le.trans (min_le_left _ _), ?_⟩
  intro d s hd hs hcap
  rw [hα]
  apply (damping_bound hd hs).trans
  have he : 0 < energy 1 1 d s := lt_trans (by norm_num)
    (above_limit (by norm_num) (by norm_num) hs hd)
  by_cases hc : T ≤ 1
  · unfold θ
    rw [min_eq_left hc]
    rcases hcap.eq_or_lt with h|h
    · rw [h]
    · exact (design_strict he h hc).le
  · unfold θ
    rw [min_eq_right (le_of_not_ge hc), (ceiling_eq (by norm_num : (0 : ℝ) < 1)).mpr rfl]
    exact ceiling_bound he

/-- Equality in the temperature-constrained design fixes the two controls. -/
theorem cap_unique {T d s : ℝ} (hT : 1 / 2 < T) (hd : d < 0) (hs : 0 < s)
    (hcap : energy 1 1 d s ≤ T) :
    damping 1 1 1 d s = damping 1 1 1 (-1 / 2) (designSaturation (min T 1)) ↔
      d = -1 / 2 ∧ s = designSaturation (min T 1) := by
  constructor
  · intro he
    rw [(design_at (lt_min hT (by norm_num : (1 : ℝ) / 2 < 1))).2.2] at he
    have ht : 0 < energy 1 1 d s := lt_trans (by norm_num)
      (above_limit (by norm_num) (by norm_num) hs hd)
    have hle : designDamping (min T 1) ≤ designDamping (energy 1 1 d s) :=
      he.ge.trans (damping_bound hd hs)
    have hθ : energy 1 1 d s = min T 1 := by
      by_cases hc : T ≤ 1
      · rw [min_eq_left hc] at hle ⊢
        exact le_antisymm hcap (le_of_not_gt (fun h => (design_strict ht h hc).not_ge hle))
      · rw [min_eq_right (le_of_not_ge hc)] at hle ⊢
        rw [(ceiling_eq (by norm_num : (0 : ℝ) < 1)).mpr rfl] at hle
        exact (ceiling_eq ht).mp (le_antisymm (ceiling_bound ht) hle)
    rw [← hθ] at he ⊢
    exact (damping_bound_iff hd hs).mp he
  · rintro ⟨rfl, rfl⟩
    rfl

/-- At the fastest setting the equilibrium energy is one linewidth and
the second moment has time constant `6m/(ħk²)`. -/
theorem fastest_relaxation {ħ k Γ : ℝ} (hħ : 0 < ħ) (hk : 0 < k) (hΓ : 0 < Γ)
    (m E₀ t : ℝ) :
    relaxation ħ k Γ (-Γ / 2) (1 / 3) m E₀ t =
      ħ * Γ + (E₀ - ħ * Γ) * Real.exp (-(ħ * k ^ 2 / (6 * m)) * t) := by
  have he : energy ħ Γ (-Γ / 2) (1 / 3) = ħ * Γ := by
    rw [energy_scale, show -Γ / 2 / Γ = -1 / 2 by field_simp]
    norm_num [energy]
  have ha := (damping_max_iff hħ hk hΓ (show -Γ / 2 < 0 by linarith)
    (by norm_num : (0 : ℝ) < 1 / 3)).mpr ⟨rfl, rfl⟩
  rw [relaxation, he, ha, show 2 * (ħ * k ^ 2 / 12) / m = ħ * k ^ 2 / (6 * m) by ring]

end
end PhyslibColdAtoms.Doppler
