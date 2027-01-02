/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.TransverseRegion

/-!
# Disjoint copies of a transverse momentum region

## Overview

Take all coordinate permutations and all sign choices for `(1, 2, 3)`.
Each vector has length `√14`. Two distinct vectors differ by at least one
in some coordinate. After rescaling to length `1/4` their separation is
therefore at least `1/(4√14)`, more than the diameter of the selected ball.
The reflection taking the original centre to each new one preserves volume
and the norm of every momentum.

## Key results

* `exists_transverse_packing` gives 48 disjoint images of the original ball.

## Hypotheses

The region is the open momentum ball of radius `1/32` centred on the first
axis at momentum `1/4`.
-/

namespace PhyslibColdAtoms.Scattering

private abbrev SignedAxes := (Fin 3 → Bool) × Equiv.Perm (Fin 3)

private def signedCoordinate (a : SignedAxes) (j : Fin 3) : ℤ :=
  if a.1 j then ((a.2 j).val : ℤ) + 1 else -((a.2 j).val : ℤ) - 1

private lemma signedCoordinate_injective : Function.Injective signedCoordinate := by
  intro a b h
  have he (j : Fin 3) : a.1 j = b.1 j ∧ (a.2 j).val = (b.2 j).val := by
    have hc := congrFun h j
    unfold signedCoordinate at hc
    cases h₁ : a.1 j <;> cases h₂ : b.1 j <;>
      simp only [h₁, h₂, Bool.false_eq_true, ↓reduceIte] at hc <;> constructor <;> first | rfl | omega
  exact Prod.ext (funext fun j => (he j).1) (Equiv.ext fun j => Fin.ext (he j).2)

private noncomputable def signedPoint (a : SignedAxes) : Space3 :=
  WithLp.toLp 2 fun j => (signedCoordinate a j : ℝ)

private lemma norm_signedPoint (a : SignedAxes) : ‖signedPoint a‖ = Real.sqrt 14 := by
  rw [EuclideanSpace.norm_eq]
  have he (j : Fin 3) : ‖(signedPoint a).ofLp j‖ ^ 2 = ((a.2 j).val + 1 : ℝ) ^ 2 := by
    change ‖(signedCoordinate a j : ℝ)‖ ^ 2 = _
    rw [Real.norm_eq_abs, sq_abs]
    unfold signedCoordinate
    split <;> push_cast <;> ring
  simp_rw [he]
  rw [Equiv.sum_comp a.2 (fun j : Fin 3 => (j.val + 1 : ℝ) ^ 2)]
  norm_num [Fin.sum_univ_succ]

private lemma signedPoint_separation {a b : SignedAxes} (hab : a ≠ b) :
    1 ≤ ‖signedPoint a - signedPoint b‖ := by
  obtain ⟨j, hj⟩ : ∃ j, signedCoordinate a j ≠ signedCoordinate b j := by
    by_contra! he
    exact hab (signedCoordinate_injective (funext he))
  refine le_trans ?_ (PiLp.norm_apply_le (signedPoint a - signedPoint b) j)
  change 1 ≤ ‖(signedCoordinate a j : ℝ) - (signedCoordinate b j : ℝ)‖
  rw [Real.norm_eq_abs]
  exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hj)

/-- The transverse ball has at least 48 pairwise disjoint images under orthogonal
maps, all at the same distance from the origin. -/
theorem exists_transverse_packing :
    ∃ T : Fin 48 → (Space3 ≃ₗᵢ[ℝ] Space3),
      Set.PairwiseDisjoint Set.univ (fun i => T i '' transverseRegion) := by
  have hc : Fintype.card SignedAxes = 48 := by
    norm_num [SignedAxes, Fintype.card_prod, Fintype.card_fun, Fintype.card_perm, Nat.factorial]
  let E := (Fintype.equivFinOfCardEq hc).symm
  let c := (1 / 4 : ℝ) • (haloAxis 0 : Space3)
  let v (i : Fin 48) := (1 / (4 * Real.sqrt 14) : ℝ) • signedPoint (E i)
  have hs : 0 < Real.sqrt 14 := by positivity
  have hn (i : Fin 48) : ‖c‖ = ‖v i‖ := by
    simp only [c, v, norm_smul, norm_signedPoint, norm_direction, Real.norm_of_nonneg
      (by positivity : (0 : ℝ) ≤ 1 / (4 * Real.sqrt 14)), Real.norm_of_nonneg
      (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    field_simp
  let T (i : Fin 48) := (ℝ ∙ (c - v i))ᗮ.reflection
  have him (i : Fin 48) : T i '' transverseRegion = Metric.ball (v i) (1 / 32) := by
    have he : T i c = v i := Submodule.reflection_sub (hn i)
    rw [← he]
    exact (T i).toIsometryEquiv.image_ball _ _
  refine ⟨T, ?_⟩
  intro i _ j _ hij
  change Disjoint (T i '' transverseRegion) (T j '' transverseRegion)
  rw [him, him]
  apply Metric.ball_disjoint_ball
  rw [dist_eq_norm, show v i - v j =
      (1 / (4 * Real.sqrt 14) : ℝ) • (signedPoint (E i) - signedPoint (E j)) from (smul_sub _ _ _).symm,
    norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (4 * Real.sqrt 14))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (signedPoint_separation (E.injective.ne hij)) (by positivity))
  rw [mul_one, le_div_iff₀ (by positivity)]
  linarith [show Real.sqrt 14 ≤ 4 from Real.sqrt_le_iff.mpr (by norm_num)]

end PhyslibColdAtoms.Scattering
