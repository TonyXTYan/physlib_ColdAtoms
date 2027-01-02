/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.KickWindow

/-!
# Disjoint images of a slab containing both momentum inputs

## Overview

Use the sum and difference of the first two momentum components. The
difference is close to either a quarter or minus a quarter. Its very
small tolerance permits 25,000 disjoint angular positions in the first
coordinate plane. Reflecting the positions through the origin gives
another 25,000. The argument uses half the angle between two positions
so that a single tangent controls the displacement of both coordinates.

## Key results

* `measurableSet_shearSlab` permits integration over the two bands.
* `shearSlab_disjoint` gives 50,000 disjoint isometric images, including
  the boundaries, for use with a rotationally invariant error estimate.

## Hypotheses

The difference of the first two components has absolute value within
0.0000063 of 1/4, and their sum is between 0.229 and 0.271. The third
component is unrestricted. This is a geometric result. Applications
to probabilities require a separate invariance argument.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set
noncomputable section

/-- A common enclosure for the two inputs, symmetric under interchange
of the first and second momentum components. -/
def shearSlab : Set Space3 :=
  {k | |(|k 0 - k 1|) - 1 / 4| ≤ 0.0000063 ∧
    0.229 ≤ k 0 + k 1 ∧ k 0 + k 1 ≤ 0.271}

/-- Both closed bands together form a measurable set. -/
lemma measurableSet_shearSlab : MeasurableSet shearSlab := by
  change MeasurableSet ({k : Space3 | |(|k 0 - k 1|) - 1 / 4| ≤ 0.0000063} ∩
    ({k : Space3 | 0.229 ≤ k 0 + k 1} ∩ {k : Space3 | k 0 + k 1 ≤ 0.271}))
  exact (measurableSet_le (by fun_prop) measurable_const).inter
    ((measurableSet_le measurable_const (by fun_prop)).inter
      (measurableSet_le (by fun_prop) measurable_const))

private def spin (a : ℝ) (k : Space3) : Space3 :=
  !₂[Real.cos a * k 0 - Real.sin a * k 1,
     Real.sin a * k 0 + Real.cos a * k 1, k 2]

private lemma spin_add (a b : ℝ) (k : Space3) : spin (a + b) k = spin a (spin b k) := by
  ext i
  fin_cases i <;> simp [spin, Real.cos_add, Real.sin_add] <;> ring

private lemma spin_zero (k : Space3) : spin 0 k = k := by
  ext i
  fin_cases i <;> simp [spin]

private def planar (a : ℝ) : Space3 ≃ₗᵢ[ℝ] Space3 where
  toFun := spin a
  invFun := spin (-a)
  map_add' k l := by
    ext i
    fin_cases i <;> simp [spin] <;> ring
  map_smul' r k := by
    ext i
    fin_cases i <;> simp [spin] <;> ring
  left_inv k := by
    rw [← spin_add, neg_add_cancel, spin_zero]
  right_inv k := by
    rw [← spin_add, add_neg_cancel, spin_zero]
  norm_map' k := by
    change ‖spin a k‖ = ‖k‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, spin]
    linear_combination (k 0 ^ 2 + k 1 ^ 2) * Real.cos_sq_add_sin_sq a

private def angle (i : Fin 25000) : ℝ := 0.0000552 * (i : ℕ)

private lemma angle_bounds (i : Fin 25000) : angle i ∈ Icc (0 : ℝ) 1.38 := by
  have hi : ((i : ℕ) : ℝ) < 25000 := by exact_mod_cast i.isLt
  unfold angle
  exact ⟨by positivity, by linarith only [hi]⟩

private lemma angle_gap {i j : Fin 25000} (hij : i ≠ j) :
    0.0000276 ≤ |(angle j - angle i) / 2| := by
  have h : 1 ≤ |((j : ℕ) : ℝ) - (i : ℕ)| := by
    have hn : (j : ℤ) ≠ i := by exact_mod_cast (Fin.val_ne_of_ne hij.symm)
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hn)
  unfold angle
  rw [← mul_sub, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos (by norm_num : (0 : ℝ) < 0.0000552)]
  linarith only [h]

private lemma half_bounds (i j : Fin 25000) : |(angle j - angle i) / 2| ≤ 0.69 := by
  obtain ⟨hi₁, hi₂⟩ := angle_bounds i
  obtain ⟨hj₁, hj₂⟩ := angle_bounds j
  rw [abs_le]
  constructor <;> linarith

private lemma tangent {h : ℝ} (hh : |h| ≤ 0.69) :
    0 < Real.cos h ∧ |h| ≤ |Real.tan h| ∧ |Real.tan h| ≤ 0.91 := by
  have hc : 0.76 ≤ Real.cos h := by
    have he := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs] at he
    linarith only [he, Real.one_sub_sq_div_two_le_cos (x := h)]
  have hp : 0 < Real.cos h := by linarith only [hc]
  refine ⟨hp, ?_, ?_⟩
  · have ht := Real.le_tan (abs_nonneg h) (by linarith only [hh, Real.pi_gt_three])
    refine ht.trans ?_
    rcases le_total 0 h with ha | ha
    · rw [abs_of_nonneg ha]
      exact le_abs_self _
    · rw [abs_of_nonpos ha, Real.tan_neg]
      exact neg_le_abs _
  · rw [Real.tan_eq_sin_div_cos, abs_div, abs_of_pos hp, div_le_iff₀ hp]
    linarith only [hh, hc, Real.abs_sin_le_abs (x := h)]

-- Undo the mean angle. The two copies now differ by opposite half-angles.
private lemma compare {k l : Space3} {i j : Fin 25000}
    (he : planar (angle i) k = planar (angle j) l) :
    let h := (angle j - angle i) / 2
    (k 0 - k 1) - (l 0 - l 1) = -(Real.tan h) * ((k 0 + k 1) + (l 0 + l 1)) ∧
    (k 0 + k 1) - (l 0 + l 1) = Real.tan h * ((k 0 - k 1) + (l 0 - l 1)) := by
  let h := (angle j - angle i) / 2
  have hm : spin (-h) k = spin h l := by
    change spin (angle i) k = spin (angle j) l at he
    have ht := congrArg (spin (-(angle i + angle j) / 2)) he
    rw [← spin_add, ← spin_add, show -(angle i + angle j) / 2 + angle i = -h by unfold h; ring,
      show -(angle i + angle j) / 2 + angle j = h by unfold h; ring] at ht
    exact ht
  have hx := congrArg (fun x : Space3 => x 0) hm
  have hy := congrArg (fun x : Space3 => x 1) hm
  simp [spin] at hx hy
  have hc : 0 < Real.cos h := (tangent (half_bounds i j)).1
  dsimp only
  rw [← show h = (angle j - angle i) / 2 from rfl, Real.tan_eq_sin_div_cos]
  constructor
  · field_simp
    linarith only [hx, hy]
  · field_simp
    linarith only [hx, hy]

-- If the displacement cannot bridge the gap between the two bands,
-- both points have the same sign of the sheared coordinate.
private lemma same_band {x y : ℝ} (hx : |(|x|) - 1 / 4| ≤ 0.0000063)
    (hy : |(|y|) - 1 / 4| ≤ 0.0000063) (hd : |x - y| ≤ 0.494) :
    |x - y| ≤ 0.0000126 := by
  rw [abs_le] at hx hy hd ⊢
  rcases abs_choice x with ha | ha <;> rcases abs_choice y with hb | hb <;>
    constructor <;> linarith

private lemma separated {k l : Space3} (hk : k ∈ shearSlab) (hl : l ∈ shearSlab)
    {i j : Fin 25000} (hne : i ≠ j) (he : planar (angle i) k = planar (angle j) l) :
    False := by
  have ha := congrArg abs (compare he).1
  have hb : 0.458 ≤ (k 0 + k 1) + (l 0 + l 1) := by linarith only [hk.2.1, hl.2.1]
  have hc : (k 0 + k 1) + (l 0 + l 1) ≤ 0.542 := by linarith only [hk.2.2, hl.2.2]
  obtain ⟨_, ht, hu⟩ := tangent (half_bounds i j)
  rw [abs_mul, abs_neg, abs_of_nonneg (by linarith only [hb] :
    0 ≤ (k 0 + k 1) + (l 0 + l 1))] at ha
  have hd : |(k 0 - k 1) - (l 0 - l 1)| ≤ 0.494 := by
    rw [ha]
    exact (mul_le_mul hu hc (by linarith only [hb]) (by norm_num)).trans (by norm_num)
  have hp := same_band hk.1 hl.1 hd
  have hq := mul_le_mul ((angle_gap hne).trans ht) hb (by norm_num) (abs_nonneg _)
  linarith only [ha, hp, hq]

private lemma opposite {k l : Space3} (hk : k ∈ shearSlab) (hl : l ∈ shearSlab)
    {i j : Fin 25000} (he : planar (angle i) k = -planar (angle j) l) :
    False := by
  rw [← map_neg] at he
  have ha := congrArg abs (compare he).2
  have hb : |(k 0 - k 1) + ((-l) 0 - (-l) 1)| ≤ 0.500013 := by
    apply (abs_add_le _ _).trans
    rw [PiLp.neg_apply, PiLp.neg_apply, neg_sub_neg, abs_sub_comm (l 1) (l 0)]
    linarith only [abs_le.mp hk.1, abs_le.mp hl.1]
  rw [abs_mul] at ha
  have hc := ha.le.trans (mul_le_mul (tangent (half_bounds i j)).2.2 hb
    (abs_nonneg _) (by norm_num))
  rw [abs_le, PiLp.neg_apply, PiLp.neg_apply] at hc
  linarith only [hc.2, hk.2.1, hl.2.1]

private def position : Fin 25000 ⊕ Fin 25000 → (Space3 ≃ₗᵢ[ℝ] Space3)
  | .inl i => planar (angle i)
  | .inr i => (planar (angle i)).trans (LinearIsometryEquiv.neg ℝ)

private lemma positions_disjoint :
    Pairwise fun i j => Disjoint (position i '' shearSlab) (position j '' shearSlab) := by
  intro i j hne
  apply Set.disjoint_left.mpr
  rintro _ ⟨k, hk, rfl⟩ ⟨l, hl, he⟩
  cases i <;> cases j
  · exact separated hl hk (fun e => hne (congrArg Sum.inl e.symm)) he
  · exact opposite hk hl he.symm
  · exact opposite hl hk he
  · exact separated hl hk (fun e => hne (congrArg Sum.inr e.symm)) (neg_injective he)

/-- The two bands together admit 50,000 pairwise disjoint isometric
images. The same map acts on both bands in each copy. -/
theorem shearSlab_disjoint :
    ∃ U : Fin 50000 → (Space3 ≃ₗᵢ[ℝ] Space3),
      Pairwise fun i j => Disjoint (U i '' shearSlab) (U j '' shearSlab) := by
  let e : Fin 50000 ≃ Fin 25000 ⊕ Fin 25000 :=
    (finSumFinEquiv (m := 25000) (n := 25000)).symm
  exact ⟨fun i => position (e i), positions_disjoint.comp_of_injective e.injective⟩

end

end PhyslibColdAtoms.Scattering
