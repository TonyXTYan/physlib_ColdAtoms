/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.TransferError

/-!
# Counting momentum transfers in a cube

## Overview

In a periodic box of side L the reciprocal spacing is h = 2π/L. To retain
every transfer through wave number Q one can keep all indices with each
coordinate between −⌈Q/h⌉ and ⌈Q/h⌉. This includes the incident mode,
even though its term in the outgoing rate is zero.

The number of sites is close to (LQ/π)³. A bound on the rounding error
works whether the box grows, the cut-off grows or both grow together.

## Key results

* `cutoffCube_card` counts all sites, including the central one.
* `cutoffCube_density_bounds` bounds the count divided by (LQ)³.
* `tendsto_cutoffCube_density` gives the limiting value 1/π³.

## Hypotheses

The density bounds use positive L and Q. For the limit their product tends
to infinity. The count is for the full cube of indices, including its corners.
-/

namespace PhyslibColdAtoms.BoxSum

open Filter Real
open scoped Topology

/-- The origin is one of the sites in the cube. -/
theorem zero_mem_cutoffCube (h Q : ℝ) : (0 : Fin 3 → ℤ) ∈ cutoffCube h Q := by
  refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
  simp

/-- The cube contains 2⌈Q/h⌉ + 1 sites in each direction. -/
theorem cutoffCube_card (h Q : ℝ) :
    (cutoffCube h Q).card = (2 * ⌈Q / h⌉₊ + 1) ^ 3 := by
  have hi (m : ℕ) : (Finset.Icc (-(m : ℤ)) (m : ℤ)).card = 2 * m + 1 := by
    rw [Int.card_Icc, show (m : ℤ) + 1 - -m = ((2 * m + 1 : ℕ) : ℤ) by push_cast; ring,
      Int.toNat_natCast]
  rw [cutoffCube, Fintype.card_piFinset]
  simp only [hi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Boundary correction.** Rounding up both endpoints and counting the
central site adds at most three to the length LQ/π in each direction. -/
theorem cutoffCube_density_bounds {L Q : ℝ} (hL : 0 < L) (hQ : 0 < Q) :
    (1 / π) ^ 3 ≤ ((cutoffCube (2 * π / L) Q).card : ℝ) / (L * Q) ^ 3 ∧
    ((cutoffCube (2 * π / L) Q).card : ℝ) / (L * Q) ^ 3 ≤
      (1 / π + 3 / (L * Q)) ^ 3 := by
  let x := Q / (2 * π / L)
  have hx : 0 ≤ x := by unfold x; positivity
  have he : 1 / π * (L * Q) = 2 * x := by unfold x; field_simp
  have hlo : 1 / π ≤ (2 * (⌈x⌉₊ : ℝ) + 1) / (L * Q) := by
    rw [le_div_iff₀ (by positivity), he]
    linarith only [Nat.le_ceil x]
  have hup : (2 * (⌈x⌉₊ : ℝ) + 1) / (L * Q) ≤ 1 / π + 3 / (L * Q) := by
    rw [div_le_iff₀ (by positivity), add_mul, he, div_mul_cancel₀ _ (by positivity)]
    linarith only [Nat.ceil_lt_add_one hx]
  rw [cutoffCube_card, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one, ← div_pow]
  exact ⟨pow_le_pow_left₀ (by positivity) hlo 3, pow_le_pow_left₀ (by positivity) hup 3⟩

/-- **Density of sites in a growing cube.** Only the product LQ needs to
diverge. The two scales need no prescribed relative growth. -/
theorem tendsto_cutoffCube_density {L Q : ℕ → ℝ}
    (hpos : ∀ᶠ n in atTop, 0 < L n ∧ 0 < Q n)
    (h : Tendsto (fun n => L n * Q n) atTop atTop) :
    Tendsto (fun n => ((cutoffCube (2 * π / L n) (Q n)).card : ℝ) / (L n * Q n) ^ 3)
      atTop (𝓝 ((1 / π) ^ 3)) := by
  have hb := ((tendsto_const_nhds (x := 1 / π)).add
    ((tendsto_const_nhds (x := (3 : ℝ))).div_atTop h)).pow 3
  rw [add_zero] at hb
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (hpos.mono fun _ hn => (cutoffCube_density_bounds hn.1 hn.2).1)
    (hpos.mono fun _ hn => (cutoffCube_density_bounds hn.1 hn.2).2)

end PhyslibColdAtoms.BoxSum
