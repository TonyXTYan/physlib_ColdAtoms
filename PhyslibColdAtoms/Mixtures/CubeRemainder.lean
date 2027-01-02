/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Mixtures.ContactNorm
import PhyslibColdAtoms.Mixtures.ScaledRemainder
import PhyslibColdAtoms.Scattering.TransferCount

/-!
# Growth of the interaction norm and the perturbation bound

## Overview

For one pair, the norm of the interaction on the finite sector is the number
of transfer labels, including zero, times |g|/L³. The cube covering transfers
through Q contains about (LQ/π)³ such labels. The volume cancels, leaving a
norm asymptotic to |g|Q³/π³ for nonzero g.

The bound on the error of the state involves the square of this norm.
Squaring that bound and converting to a collision coefficient gives a term
proportional to ε²L³t³Q¹². Its coefficient has a finite limit.

## Key results

* `tendsto_pairNorm_cube` gives the limit of the interaction norm divided by Q³.
* `cubeCost_le` and `cubeCostBound_grow` give finite bounds before taking the limit.
* `tendsto_cubeCost` identifies the limit of the squared remainder bound.
* `tendsto_cubeCost_zero_iff` characterises when this bound tends to zero.

## Hypotheses

Use the full cube of transfer labels, a fixed real reference coupling g and
eventually positive side lengths, cut-offs and observation times. The product
LQ tends to infinity. Both incident mode labels may vary. The equivalence
requires g ≠ 0 and concerns the perturbation bound alone. It gives no lower
bound on the actual error in the dynamics.
-/

namespace PhyslibColdAtoms.Mixtures.Contact

open BoxSum Constants Filter Real
open scoped Topology

variable {L Q t ε : ℕ → ℝ} {g : ℝ}

/-- **Cubic growth with the transfer cut-off.** The leading coefficient of
the norm depends on g and the shape of the set of modes. For a cube the
factor is |g|/π³, independently of the incident modes. -/
theorem tendsto_pairNorm_cube (g : ℝ) (p i : ℕ → Fin 3 → ℤ)
    (hpos : ∀ᶠ n in atTop, 0 < L n ∧ 0 < Q n)
    (h : Tendsto (fun n => L n * Q n) atTop atTop) :
    Tendsto (fun n => pairNorm (L n) g (p n) (i n)
      (cutoffCube (2 * π / L n) (Q n)) / Q n ^ 3) atTop (𝓝 (|g| / π ^ 3)) := by
  have hd := (tendsto_cutoffCube_density hpos h).const_mul |g|
  rw [div_pow, one_pow, ← mul_div_assoc, mul_one] at hd
  refine hd.congr' ?_
  filter_upwards [hpos] with n hn
  rw [norm_onPair_transfers hn.1, Finset.card_insert_of_mem (zero_mem_cutoffCube _ _),
    abs_div, abs_of_pos (pow_pos hn.1 3), mul_pow]
  ring

/-- In the squared remainder term, separate the scale ε²L³t³Q¹² from
the fourth power of the norm divided by Q³. The identity holds for any
finite set, with a positive comparison scale Q. -/
theorem perturbationCost_factor (L g ε : ℝ) {t Q : ℝ} (ht : 0 < t) (hQ : 0 < Q)
    (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) :
    perturbationCost L t ε (pairRemainder L g t p i S) =
      ε ^ 2 * L ^ 3 * t ^ 3 * Q ^ 12 * ((pairNorm L g p i S / Q ^ 3) ^ 4 / (4 * ℏ ^ 4)) := by
  change L ^ 3 / t * (ε * ((t * pairNorm L g p i S / ℏ) ^ 2 / 2)) ^ 2 = _
  have := ℏ_pos
  field_simp
  ring

/-- A scalar upper bound on the perturbation cost for a cube of transfer
labels. The term 3/(LQ) allows for rounding the cut-off up to a lattice site. -/
noncomputable def cubeCostBound (L t Q g ε : ℝ) : ℝ :=
  ε ^ 2 * L ^ 3 * t ^ 3 * Q ^ 12 * ((|g| * (1 / π + 3 / (L * Q)) ^ 3) ^ 4 / (4 * ℏ ^ 4))

/-- The finite cube estimate is independent of the two incident mode labels. -/
theorem cubeCost_le {L t Q : ℝ} (hL : 0 < L) (ht : 0 < t) (hQ : 0 < Q) (g ε : ℝ)
    (p i : Fin 3 → ℤ) :
    perturbationCost L t ε (pairRemainder L g t p i (cutoffCube (2 * π / L) Q)) ≤
      cubeCostBound L t Q g ε := by
  rw [perturbationCost_factor L g ε ht hQ, norm_onPair_transfers hL,
    Finset.card_insert_of_mem (zero_mem_cutoffCube _ _), abs_div,
    abs_of_pos (pow_pos hL 3), cubeCostBound]
  grw [← (cutoffCube_density_bounds hL hQ).2]
  apply le_of_eq
  rw [mul_pow L Q]
  ring

/-- Increasing time and cut-off by r and the side length by r³, while
reducing the coupling by r¹³, gives at least quadratic decay of the bound. -/
theorem cubeCostBound_grow {L t Q : ℝ} (hL : 0 < L) (ht : 0 < t) (hQ : 0 < Q)
    (g c : ℝ) {r : ℝ} (hr : 1 ≤ r) :
    cubeCostBound (r ^ 3 * L) (r * t) (r * Q) g (c / r ^ 13) ≤
      cubeCostBound L t Q g c / r ^ 2 := by
  have hr' := zero_lt_one.trans_le hr
  have h : L * Q ≤ r ^ 3 * L * (r * Q) :=
    mul_le_mul (le_mul_of_one_le_left hL.le (one_le_pow₀ hr))
      (le_mul_of_one_le_left hQ.le hr) hQ.le (by positivity)
  unfold cubeCostBound
  grw [← h]
  apply le_of_eq
  field_simp

private lemma tendsto_norm_factor (g : ℝ) (p i : ℕ → Fin 3 → ℤ)
    (hpos : ∀ᶠ n in atTop, 0 < L n ∧ 0 < Q n)
    (h : Tendsto (fun n => L n * Q n) atTop atTop) :
    Tendsto (fun n => (pairNorm (L n) g (p n) (i n)
      (cutoffCube (2 * π / L n) (Q n)) / Q n ^ 3) ^ 4 / (4 * ℏ ^ 4)) atTop
        (𝓝 ((|g| / π ^ 3) ^ 4 / (4 * ℏ ^ 4))) :=
  ((tendsto_pairNorm_cube g p i hpos h).pow 4).div_const _

/-- **Limit of the perturbation cost.** If ε²L³t³Q¹² tends to b, the
squared state error bound in the scaled rate tends to b times a known
constant. Taking b = 0 makes the bound vanish. -/
theorem tendsto_cubeCost (g : ℝ) (p i : ℕ → Fin 3 → ℤ)
    (hpos : ∀ᶠ n in atTop, 0 < L n ∧ 0 < t n ∧ 0 < Q n)
    (h : Tendsto (fun n => L n * Q n) atTop atTop) {b : ℝ}
    (hb : Tendsto (fun n => ε n ^ 2 * L n ^ 3 * t n ^ 3 * Q n ^ 12) atTop (𝓝 b)) :
    Tendsto (fun n => perturbationCost (L n) (t n) (ε n)
      (pairRemainder (L n) g (t n) (p n) (i n) (cutoffCube (2 * π / L n) (Q n))))
        atTop (𝓝 (b * ((|g| / π ^ 3) ^ 4 / (4 * ℏ ^ 4)))) := by
  have hf := tendsto_norm_factor g p i (hpos.mono fun _ hn => ⟨hn.1, hn.2.2⟩) h
  refine (hb.mul hf).congr' ?_
  filter_upwards [hpos] with n hn
  exact (perturbationCost_factor _ _ _ hn.2.1 hn.2.2 _ _ _).symm

/-- **Exact condition for the bound to vanish.** At nonzero reference
coupling, ε²L³t³Q¹² tending to zero is necessary and sufficient for the
perturbation cost to tend to zero. The exact rate could converge under
weaker assumptions. -/
theorem tendsto_cubeCost_zero_iff (hg : g ≠ 0) (p i : ℕ → Fin 3 → ℤ)
    (hpos : ∀ᶠ n in atTop, 0 < L n ∧ 0 < t n ∧ 0 < Q n)
    (h : Tendsto (fun n => L n * Q n) atTop atTop) :
    Tendsto (fun n => perturbationCost (L n) (t n) (ε n)
      (pairRemainder (L n) g (t n) (p n) (i n) (cutoffCube (2 * π / L n) (Q n))))
        atTop (𝓝 0) ↔
    Tendsto (fun n => ε n ^ 2 * L n ^ 3 * t n ^ 3 * Q n ^ 12) atTop (𝓝 0) := by
  constructor
  · intro hc
    have hf := tendsto_norm_factor g p i (hpos.mono fun _ hn => ⟨hn.1, hn.2.2⟩) h
    have := ℏ_pos
    have hnz : (|g| / π ^ 3) ^ 4 / (4 * ℏ ^ 4) ≠ (0 : ℝ) := by positivity
    have hd := hc.div hf hnz
    rw [zero_div] at hd
    refine hd.congr' ?_
    filter_upwards [hpos, hf.eventually_ne hnz] with n hn hf'
    rw [Pi.div_apply, perturbationCost_factor _ _ _ hn.2.1 hn.2.2,
      mul_div_cancel_right₀ _ hf']
  · intro hb
    simpa only [zero_mul] using tendsto_cubeCost g p i hpos h hb

end PhyslibColdAtoms.Mixtures.Contact
