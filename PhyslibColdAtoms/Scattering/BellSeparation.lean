/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Real.Sqrt

/-!
# Sign separation at moderate disagreement counts

## Overview

Let x be the mean number of disagreements and d the bias of a positive
sign. A fluctuation of at most 3.75 √x below the mean leaves a useful
lower bound on the observed count m. Write u = √x. To guarantee a
margin c it suffices to check c² u³ ≤ 420² (u − 3.75). A chord of the
cubic between the endpoints of the allowed interval gives this bound.

## Key results

* `BellLaw.sign_separation` guarantees a margin of 3.34 for 6400 or
  more disagreements, and five below that threshold. It also rules
  out a zero count on the stated event.

## Hypotheses

The mean x is between zero and 12000 and the expected signed total
d x is at least 420. The bias is at most one. The implication is
deterministic and assumes only the stated lower bound on the count m.
-/

namespace PhyslibColdAtoms.Scattering.BellLaw

noncomputable section

private lemma sign_margin {x d c : ℝ} {m : ℕ} (hx : 0 < x) (hy : 420 ≤ d * x)
    (hm : x - 3.75 * Real.sqrt x ≤ (m : ℝ))
    (hc : c ^ 2 * Real.sqrt x ^ 3 ≤ 420 ^ 2 * (Real.sqrt x - 3.75)) :
    c ≤ d * Real.sqrt m := by
  have h : c ^ 2 * x ^ 2 ≤ 420 ^ 2 * (x - 3.75 * Real.sqrt x) := by
    have h' := mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg x)
    rw [mul_assoc, ← pow_succ, show 3 + 1 = 2 * 2 by rfl, pow_mul,
      Real.sq_sqrt hx.le] at h'
    linarith only [h', Real.sq_sqrt hx.le]
  apply le_of_mul_le_mul_right _ hx
  calc
    c * x ≤ 420 * Real.sqrt m := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      exact h.trans (mul_le_mul_of_nonneg_left hm (by norm_num))
    _ ≤ (d * x) * Real.sqrt m := mul_le_mul_of_nonneg_right hy (Real.sqrt_nonneg _)
    _ = d * Real.sqrt m * x := by ring

/-- The deviation condition gives a nonzero disagreement count. A low
count forces a stronger sign bias, giving the larger margin of five. -/
theorem sign_separation {x d : ℝ} {m : ℕ} (hx : 0 ≤ x) (hx' : x ≤ 12000)
    (hu : d ≤ 1) (hy : 420 ≤ d * x)
    (hm : x - 3.75 * Real.sqrt x ≤ (m : ℝ)) :
    0 < m ∧ (6400 ≤ m → 3.34 ≤ d * Real.sqrt m) ∧ (m < 6400 → 5 ≤ d * Real.sqrt m) := by
  have hl : 420 ≤ x := by simpa using hy.trans (mul_le_mul_of_nonneg_right hu hx)
  have hx0 : 0 < x := by linarith only [hl]
  let u := Real.sqrt x
  have hs : u ^ 2 = x := Real.sq_sqrt hx
  have h₁ : 20 ≤ u := Real.le_sqrt_of_sq_le (by linarith only [hl])
  have h₂ : u ≤ 110 := (Real.sqrt_le_left (by norm_num)).mpr (by linarith only [hx'])
  change x - 3.75 * u ≤ (m : ℝ) at hm
  refine ⟨?_, fun _ => sign_margin hx0 hy hm ?_, fun hm' => sign_margin hx0 hy hm ?_⟩
  · apply (Nat.cast_pos (α := ℝ)).mp
    have h : 0 < u * (u - 3.75) := mul_pos (by linarith only [h₁]) (by linarith only [h₁])
    linarith only [hm, hs, h]
  · have h : 0 ≤ (u - 20) * (110 - u) * (u + 130) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂))
        (by linarith only [h₁])
    change 3.34 ^ 2 * u ^ 3 ≤ 420 ^ 2 * (u - 3.75)
    linarith only [h₁, h₂, h]
  · have h₃ : u ≤ 82 := by
      by_contra! he
      have h₄ : (m : ℝ) < 6400 := by exact_mod_cast hm'
      have h : 0 < (u - 82) * (u + 82 - 3.75) :=
        mul_pos (sub_pos.mpr he) (by linarith only [he])
      linarith only [hm, hs, h₄, h]
    have h : 0 ≤ (u - 20) * (82 - u) * (u + 102) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₃))
        (by linarith only [h₁])
    change 5 ^ 2 * u ^ 3 ≤ 420 ^ 2 * (u - 3.75)
    linarith only [h₁, h₃, h]

end
end PhyslibColdAtoms.Scattering.BellLaw
