/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Measurement.CondensateCounts
import PhyslibQuantumMechanics.Nonlocality.MultipartiteGHZ

/-!
# Collective equatorial rotations in a two-component condensate

## Overview

Each site has a single spatial mode with two spin states. Represent a
spin string by the subset of slots in the second state. The slots are
tensor indices. The physical states considered here are symmetric under
permutations of these indices. The apparatus uses a common pulse and
counts atoms in each port, without resolving individual slots.

## Key results

* `pulse_unitary` verifies the tensor power of the equatorial analyser.
* `pulse_up` and `pulse_down` give its two fully polarised columns.
  The latter accumulates N times the single-atom phase, with a relative
  sign fixed by the parity of the second-port count.

The pulse is ideal and homogeneous within the cloud. The analyser rows
are eigenbras of the equatorial spin at the specified azimuth.
-/

namespace PhyslibColdAtoms.CondensateBell

open PhyslibQuantumMechanics Bragg Finset Matrix
open scoped ComplexConjugate

noncomputable section

/-- Spin strings with a fixed total number of atoms. -/
abbrev StringAt (N : ℕ) := Finset (Fin N)

/-- View a subset as a binary string. -/
def bits (N : ℕ) : StringAt N ≃ (Fin N → Bool) where
  toFun s i := decide (i ∈ s)
  invFun b := univ.filter fun i => b i
  left_inv s := by ext i; simp
  right_inv b := by funext i; simp

/-- Tensor power of the single-spin basis change. -/
def pulse (N : ℕ) (α : ℝ) : Matrix (StringAt N) (StringAt N) ℂ :=
  of fun s t => ∏ i, Multipartite.analyser α (bits N s i) (bits N t i)

theorem pulse_unitary (N : ℕ) (α : ℝ) : pulse N α ∈ unitaryGroup (StringAt N) ℂ := by
  rw [mem_unitaryGroup_iff]
  ext s t
  let f (i : Fin N) (b : Bool) := Multipartite.analyser α (bits N s i) b *
    conj (Multipartite.analyser α (bits N t i) b)
  have hf (i : Fin N) : (∑ b, f i b) = if bits N s i = bits N t i then 1 else 0 := by
    have h := congrFun (congrFun
      (mem_unitaryGroup_iff.mp (Multipartite.analyser_unitary α)) (bits N s i)) (bits N t i)
    simpa only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using! h
  rw [Matrix.mul_apply, Matrix.one_apply]
  calc
    _ = ∑ b : Fin N → Bool, ∏ i, f i (b i) := by
      apply Fintype.sum_equiv (bits N)
      intro u
      simp only [Matrix.star_apply, pulse, of_apply, starRingEnd_apply, star_prod,
        ← prod_mul_distrib, f]
    _ = _ := by
      rw [← Fintype.prod_sum]
      simp_rw [hf]
      by_cases h : s = t
      · simp [h]
      · have h' : bits N s ≠ bits N t := fun he => h ((bits N).injective he)
        obtain ⟨i, hi⟩ := Function.ne_iff.mp h'
        rw [ite_eq_right h]
        exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem pulse_up (N : ℕ) (α : ℝ) (s : StringAt N) :
    pulse N α s ∅ = Multipartite.coeff ^ N := by
  simp [pulse, bits, Multipartite.analyser]

private theorem ph_pow (N : ℕ) (α : ℝ) : ph (-α) ^ N = ph (-(N * α)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ, ih, ← ph_add, Nat.cast_succ]
    congr 1
    ring

/-- Each negative port contributes one minus sign on the down branch. -/
theorem pulse_down (N : ℕ) (α : ℝ) (s : StringAt N) :
    pulse N α s univ = Multipartite.coeff ^ N *
      (Circuit.sign (parity s.card) : ℂ) * ph (-(N * α)) := by
  have hs : (∏ i, (Multipartite.sign (bits N s i) : ℂ)) =
      (Circuit.sign (parity s.card) : ℂ) := by
    rw [← Complex.ofReal_prod]
    simp [Multipartite.sign, bits, sign_parity]
  simp only [pulse, of_apply, Multipartite.analyser,
    show ∀ i, bits N univ i = true by intro i; simp [bits],
    ↓reduceIte, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, hs, ph_pow]

end
end PhyslibColdAtoms.CondensateBell
