/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Condensate.ZeroInterval
import Mathlib.Data.Set.Card
import Mathlib.Topology.Order.IntermediateValue

/-!
# Counting zeros in a covered region

## Overview

A trajectory gives a zero in a moving square. Its uniqueness region can
be larger, for example a whole convex cell with the same derivative bound.
Cover the region of interest by such patches and boxes on which a signed
component cannot vanish. Each zero is then on a certified path. With a
partial cover, any missed zero lies in the unresolved part.

Patches may overlap and several paths may describe the same zero. On a
connected time interval, if each representative lies strictly inside a
moving square of uniqueness with continuous centre, agreement with another
continuous path at one time persists. One can then count distinct paths
once at a reference time. The count requires the listed zeros to stay in
the region throughout the interval.

## Key results

* `exclude_interpolated` gives a strict exclusion test for corner data.
* `Trajectory.cell_unique` extends uniqueness to a common convex cell.
* `continuous_zero` handles compact patches of arbitrary shape in space and time.
* `segment_agreement` and `swept_distinct` compare paths from endpoint data.
* `regional_zeros` and `partial_count` describe what a partial cover proves.
* `full_count` counts distinct paths under a complete cover.
* `count_classes` removes duplicates at all times. `count_representatives`
  checks duplicate positions at just one reference time.
-/

noncomputable section

namespace PhyslibColdAtoms.ZeroMotion

open Metric Set

variable {I : Set ℝ} {F : ℝ → Plane → Plane} {S : ℝ → Set Plane}
  {g : Plane → ℝ} {m η : ℝ}

/-- A signed component with a strictly positive lower bound excludes zeros.
A negative upper bound is treated by negating the component. -/
theorem exclude_component (vanishes : g 0 = 0) (strict : η < m)
    (lower : ∀ t ∈ I, ∀ x ∈ S t, m - η ≤ g (F t x)) :
    ∀ t ∈ I, ∀ x ∈ S t, F t x ≠ 0 := by
  intro t ht x hx zero
  have h := lower t ht x hx
  rw [zero, vanishes] at h
  exact (sub_pos.mpr strict).not_ge h

/-- Convex interpolation of a signed component, for instance at the eight
corners of a space-time box. The absolute error must cover both measurement
noise and the difference between the true field and the interpolant. -/
theorem exclude_interpolated {α : Type*} [Fintype α] {reading : α → ℝ}
    {weight : ℝ → Plane → α → ℝ}
    (vanishes : g 0 = 0) (strict : η < m) (margin : ∀ i, m ≤ reading i)
    (positive : ∀ t ∈ I, ∀ x ∈ S t, ∀ i, 0 ≤ weight t x i)
    (unit : ∀ t ∈ I, ∀ x ∈ S t, ∑ i, weight t x i = 1)
    (error : ∀ t ∈ I, ∀ x ∈ S t, |g (F t x) - ∑ i, weight t x i * reading i| ≤ η) :
    ∀ t ∈ I, ∀ x ∈ S t, F t x ≠ 0 := by
  apply exclude_component vanishes strict
  intro t ht x hx
  have le : m ≤ ∑ i, weight t x i * reading i := by
    calc
      m = ∑ i, weight t x i * m := by rw [← Finset.sum_mul, unit t ht x hx, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (margin i) (positive t ht x hx i)
  linarith [(abs_le.mp (error t ht x hx)).1]

/-- At equality a reading of `m` with an error of `m` is compatible
with the zero field, even for an exact convex average of the readings. -/
theorem exclusion_boundary (hm : 0 ≤ m) :
    let reading := fun _ : Fin 8 => m
    |(0 : ℝ) - ∑ i, (1/8) * reading i| ≤ m := by
  simp [Finset.sum_const, abs_of_nonneg hm]

/-- A uniform spatial derivative bound gives uniqueness throughout a
convex cell containing the path, even outside the moving square. -/
theorem Trajectory.cell_unique {c z : ℝ → Plane} {B : Plane →L[ℝ] Plane} {r q : ℝ}
    (a : Trajectory F c B r I z) (hq : q < 1)
    (conv : ∀ t ∈ I, Convex ℝ (S t)) (inside : ∀ t ∈ I, z t ∈ S t)
    (diff : ∀ t ∈ I, ∀ x ∈ S t, DifferentiableAt ℝ (F t) x)
    (defect : ∀ t ∈ I, ∀ x ∈ S t,
      ‖ContinuousLinearMap.id ℝ Plane - B.comp (fderiv ℝ (F t) x)‖ ≤ q) :
    ∀ t ∈ I, ∀ x ∈ S t, F t x = 0 → x = z t := by
  intro t ht x hx zero
  have h := zero_displacement (V := 0) (conv t ht) hx (inside t ht)
    zero (a.zero t ht) (diff t ht) (defect t ht) hq (by simp)
  exact dist_le_zero.mp (by simpa using h)

/-- If the patch in space and time is compact, uniqueness and joint
continuity suffice to make the selected zero continuous. The patch need
not be a product of a time interval with a fixed spatial set. -/
theorem continuous_zero {z : ℝ → Plane}
    (compact : IsCompact {p : ℝ × Plane | p.1 ∈ I ∧ p.2 ∈ S p.1})
    (cont : ContinuousOn (fun p : ℝ × Plane => F p.1 p.2)
      {p | p.1 ∈ I ∧ p.2 ∈ S p.1})
    (valid : ∀ t ∈ I, z t ∈ S t ∧ F t (z t) = 0)
    (unique : ∀ t ∈ I, ∀ x ∈ S t, F t x = 0 → x = z t) : ContinuousOn z I := by
  let D := {p : ℝ × Plane | p.1 ∈ I ∧ p.2 ∈ S p.1}
  let H := fun p : ℝ × Plane => F p.1 p.2
  have K : IsCompact (D ∩ H ⁻¹' {0}) := compact.of_isClosed_subset
    (cont.preimage_isClosed_of_isClosed compact.isClosed isClosed_singleton) inter_subset_left
  rw [continuousOn_iff_isClosed]
  intro U hU
  refine ⟨Prod.fst '' ((D ∩ H ⁻¹' {0}) ∩ Prod.snd ⁻¹' U),
    ((K.inter_right (hU.preimage continuous_snd)).image continuous_fst).isClosed, ?_⟩
  ext t
  constructor
  · rintro ⟨ht,ti⟩
    exact ⟨⟨(t,z t), ⟨⟨⟨ti,(valid t ti).1⟩, (valid t ti).2⟩, ht⟩, rfl⟩, ti⟩
  · rintro ⟨⟨⟨s,x⟩, ⟨⟨⟨hs,hx⟩,hf⟩, hu⟩, rfl⟩, hi⟩
    have eq : x = z s := unique s hs x hx hf
    exact ⟨show z s ∈ U by rwa [← eq], hi⟩

/-- Straight interpolation in the same spatial chart over a unit interval. -/
def segmentCentre (x y : Plane) (t : ℝ) : Plane :=
  ((1-t)*x.1 + t*y.1, (1-t)*x.2 + t*y.2)

/-- It is enough to check containment of the two end squares. A
straight moving centre stays in the fixed square shrunk by the radius. -/
theorem segment_contained {x y u : Plane} {r h : ℝ}
    (first : dist x u + r ≤ h) (last : dist y u + r ≤ h) :
    ∀ t ∈ Icc (0 : ℝ) 1, closedBall (segmentCentre x y t) r ⊆ closedBall u h := by
  intro t ht
  have hx : x ∈ closedBall u (h-r) := mem_closedBall.mpr (le_sub_iff_add_le.mpr first)
  have hy : y ∈ closedBall u (h-r) := mem_closedBall.mpr (le_sub_iff_add_le.mpr last)
  have inwards : segmentCentre x y t ∈ closedBall u (h-r) :=
    convex_closedBall u (h-r) hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  apply closedBall_subset_closedBall'
  linarith [mem_closedBall.mp inwards]

/-- A path inside a moving square belongs to the representative in the
fixed cell if the two end squares fit and the zero there is unique. -/
theorem segment_agreement {x y u : Plane} {r h : ℝ} {z w : ℝ → Plane}
    (first : dist x u + r ≤ h) (last : dist y u + r ≤ h)
    (inside : ∀ t ∈ Icc (0 : ℝ) 1, z t ∈ closedBall (segmentCentre x y t) r)
    (zero : ∀ t ∈ Icc (0 : ℝ) 1, F t (z t) = 0)
    (unique : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ closedBall u h, F t p = 0 → p = w t) :
    EqOn z w (Icc 0 1) :=
  fun t ht => unique t ht _ (segment_contained first last t ht (inside t ht)) (zero t ht)

/-- On either axis the whole moving square stays between the extremal
endpoint projections enlarged by its radius. -/
theorem swept_projection {x y p : Plane} {r t : ℝ} {axis : Plane → ℝ}
    (coord : axis = Prod.fst ∨ axis = Prod.snd) (ht : t ∈ Icc (0 : ℝ) 1)
    (hp : p ∈ closedBall (segmentCentre x y t) r) :
    axis p ∈ Icc (min (axis x) (axis y) - r) (max (axis x) (axis y) + r) := by
  have d : |axis p - axis (segmentCentre x y t)| ≤ r := by
    rw [mem_closedBall, dist_eq_norm, Prod.norm_def, max_le_iff] at hp
    rcases coord with rfl | rfl
    · exact hp.1
    · exact hp.2
  have eq : axis (segmentCentre x y t) = (1-t)*axis x + t*axis y := by
    rcases coord with rfl | rfl <;> rfl
  rw [eq, abs_le] at d
  have h₁ := sub_nonneg.mpr ht.2
  constructor
  · linarith [mul_le_mul_of_nonneg_left (min_le_left (axis x) (axis y)) h₁,
      mul_le_mul_of_nonneg_left (min_le_right (axis x) (axis y)) ht.1]
  · linarith [mul_le_mul_of_nonneg_left (le_max_left (axis x) (axis y)) h₁,
      mul_le_mul_of_nonneg_left (le_max_right (axis x) (axis y)) ht.1]

/-- Strict separation of the projected swept boxes proves distinctness
throughout the interval, even when the other coordinate ranges overlap. -/
theorem swept_distinct {x y a b : Plane} {r ρ : ℝ} {z w : ℝ → Plane} {axis : Plane → ℝ}
    (coord : axis = Prod.fst ∨ axis = Prod.snd)
    (gap : max (axis x) (axis y) + r < min (axis a) (axis b) - ρ)
    (left : ∀ t ∈ Icc (0 : ℝ) 1, z t ∈ closedBall (segmentCentre x y t) r)
    (right : ∀ t ∈ Icc (0 : ℝ) 1, w t ∈ closedBall (segmentCentre a b t) ρ) :
    ∀ t ∈ Icc (0 : ℝ) 1, z t ≠ w t := by
  intro t ht same
  have l := (swept_projection coord ht (left t ht)).2
  have h := (swept_projection coord ht (right t ht)).1
  rw [same] at l
  exact gap.not_ge (h.trans l)

variable {ι κ : Type*} {z : ι → ℝ → Plane} {R U : ℝ → Set Plane}
  {C : ι → ℝ → Set Plane} {E : κ → ℝ → Set Plane}

/-- A gap in the cover leaves only the zeros in that gap unresolved.
The listed paths and the gap may overlap. -/
theorem regional_zeros
    (valid : ∀ t ∈ I, ∀ i, z i t ∈ R t ∧ F t (z i t) = 0)
    (unique : ∀ i, ∀ t ∈ I, ∀ x ∈ C i t, F t x = 0 → x = z i t)
    (excluded : ∀ t ∈ I, ∀ b, ∀ x ∈ E b t, F t x ≠ 0)
    (cover : ∀ t ∈ I, ∀ x ∈ R t, x ∈ U t ∨ (∃ i, x ∈ C i t) ∨ (∃ b, x ∈ E b t)) :
    ∀ t ∈ I, {x ∈ R t | F t x = 0} =
      range (fun i => z i t) ∪ {x ∈ R t ∩ U t | F t x = 0} := by
  intro t ht
  ext x
  constructor
  · rintro ⟨hx, zero⟩
    rcases cover t ht x hx with gap | ⟨i,hi⟩ | ⟨b,hb⟩
    · exact Or.inr ⟨⟨hx,gap⟩,zero⟩
    · exact Or.inl ⟨i, (unique i t ht x hi zero).symm⟩
    · exact (excluded t ht b x hb zero).elim
  · rintro (⟨i,rfl⟩ | ⟨⟨hx,_⟩,zero⟩)
    · exact valid t ht i
    · exact ⟨hx,zero⟩

/-- Separate the number of distinct tracked zeros from the unknown
remainder. Where the gap touches a tracked zero, count it only once.
Extended cardinalities also allow infinitely many unresolved zeros. -/
theorem partial_count
    (partialCover : ∀ t ∈ I, {x ∈ R t | F t x = 0} =
      range (fun i => z i t) ∪ {x ∈ R t ∩ U t | F t x = 0}) :
    ∀ t ∈ I, {x ∈ R t | F t x = 0}.encard = (range (fun i => z i t)).encard +
      ({x ∈ R t ∩ U t | F t x = 0} \ range (fun i => z i t)).encard := by
  intro t ht
  rw [partialCover t ht, add_comm]
  exact (encard_sdiff_add_encard_of_subset
    (s := range (fun i => z i t)) (t := range (fun i => z i t) ∪
      {x ∈ R t ∩ U t | F t x = 0}) subset_union_left).symm.trans (by
    congr 2
    ext
    simp)

/-- With no unresolved boxes the listed positions give exactly the set
of zeros. Several indices can still denote one position. -/
theorem full_coverage
    (valid : ∀ t ∈ I, ∀ i, z i t ∈ R t ∧ F t (z i t) = 0)
    (unique : ∀ i, ∀ t ∈ I, ∀ x ∈ C i t, F t x = 0 → x = z i t)
    (excluded : ∀ t ∈ I, ∀ b, ∀ x ∈ E b t, F t x ≠ 0)
    (cover : ∀ t ∈ I, ∀ x ∈ R t, (∃ i, x ∈ C i t) ∨ (∃ b, x ∈ E b t)) :
    ∀ t ∈ I, {x ∈ R t | F t x = 0} = range (fun i => z i t) := by
  intro t ht
  simpa using regional_zeros (U := fun _ => ∅) valid unique excluded
    (fun s hs x hx => Or.inr (cover s hs x hx)) t ht

/-- The count for a finite list of paths with distinct positions. Their
uniqueness patches need not be disjoint. -/
theorem full_count [Finite ι]
    (full : ∀ t ∈ I, {x ∈ R t | F t x = 0} = range (fun i => z i t))
    (distinct : ∀ t ∈ I, Function.Injective (fun i => z i t)) :
    ∀ t ∈ I, {x ∈ R t | F t x = 0}.Finite ∧
      {x ∈ R t | F t x = 0}.ncard = Nat.card ι := by
  intro t ht
  rw [full t ht]
  exact ⟨finite_range _, ncard_range_of_injective (distinct t ht)⟩

/-- Count representative paths after identifying aliases throughout the
time set. For straight moving squares, containment and separation can be
checked using `segment_agreement` and `swept_distinct`. -/
theorem count_classes {σ : Type*} [Finite σ]
    (full : ∀ t ∈ I, {x ∈ R t | F t x = 0} = range (fun i => z i t))
    (rep : σ → ι) (hits : ∀ i, ∃ j, EqOn (z i) (z (rep j)) I)
    (distinct : ∀ t ∈ I, Function.Injective (fun j => z (rep j) t)) :
    ∀ t ∈ I, {x ∈ R t | F t x = 0}.Finite ∧
      {x ∈ R t | F t x = 0}.ncard = Nat.card σ := by
  refine full_count (z := fun j => z (rep j)) ?_ distinct
  intro t ht
  rw [full t ht]
  apply Subset.antisymm
  · rintro _ ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := hits i
    exact ⟨j,(hj ht).symm⟩
  · rintro _ ⟨j,rfl⟩
    exact ⟨rep j,rfl⟩

/-- A continuous zero path agreeing at one time with a representative
strictly inside its moving square agrees everywhere on the connected
time set. Its first contact with the boundary would contradict uniqueness. -/
theorem agree_on_interval {p w c : ℝ → Plane} {r s : ℝ}
    (connected : IsPreconnected I) (hc : ContinuousOn c I)
    (strict : ∀ t ∈ I, dist (p t) (c t) < r)
    (unique : ∀ t ∈ I, ∀ x ∈ closedBall (c t) r, F t x = 0 → x = p t)
    (hw : ContinuousOn w I) (zero : ∀ t ∈ I, F t (w t) = 0)
    (hs : s ∈ I) (meet : w s = p s) : EqOn w p I := by
  intro t ht
  apply unique t ht _ _ (zero t ht)
  apply mem_closedBall.mpr
  by_contra! outside
  have start : dist (w s) (c s) ≤ r := by rw [meet]; exact (strict s hs).le
  have cont : ContinuousOn (fun t => dist (w t) (c t)) I :=
    fun u hu => (hw u hu).dist (hc u hu)
  obtain ⟨u,hu,e⟩ := connected.intermediate_value hs ht cont ⟨start,outside.le⟩
  change dist (w u) (c u) = r at e
  rw [unique u hu _ (mem_closedBall.mpr e.le) (zero u hu)] at e
  exact (strict u hu).ne e

/-- It suffices to choose one representative of each distinct position at
a single time. Each representative must have room inside its continuous
moving square of uniqueness. Duplicate paths need only be continuous zeros. -/
theorem count_representatives {σ : Type*} [Finite σ] {s : ℝ}
    (full : ∀ t ∈ I, {x ∈ R t | F t x = 0} = range (fun i => z i t))
    (connected : IsPreconnected I) (move : ∀ i, ContinuousOn (z i) I)
    (rep : σ → ι) (hs : s ∈ I)
    (hits : ∀ i, ∃ j, z i s = z (rep j) s)
    (distinct : Function.Injective (fun j => z (rep j) s))
    {c : σ → ℝ → Plane} {r : σ → ℝ}
    (hc : ∀ j, ContinuousOn (c j) I)
    (strict : ∀ j, ∀ t ∈ I, dist (z (rep j) t) (c j t) < r j)
    (unique : ∀ j, ∀ t ∈ I, ∀ x ∈ closedBall (c j t) (r j), F t x = 0 → x = z (rep j) t) :
    ∀ t ∈ I, {x ∈ R t | F t x = 0}.Finite ∧
      {x ∈ R t | F t x = 0}.ncard = Nat.card σ := by
  have zero (i) (t) (ht : t ∈ I) : F t (z i t) = 0 := by
    have h : z i t ∈ {x ∈ R t | F t x = 0} := by rw [full t ht]; exact ⟨i,rfl⟩
    exact h.2
  apply count_classes full rep
  · intro i
    obtain ⟨j,hj⟩ := hits i
    exact ⟨j, agree_on_interval connected (hc j) (strict j) (unique j) (move i) (zero i) hs hj⟩
  · intro t ht i j h
    have eq := agree_on_interval connected (hc j) (strict j) (unique j)
      (move (rep i)) (zero (rep i)) ht h
    exact distinct (eq hs)

/-- Two vertical paths in the field (x² − 1, y − t). Give each path
two overlapping patches. The middle strip is excluded by the negative
first component, and the four patches count as just two zeros. -/
theorem duplicate_patches :
    let G := fun (t : ℝ) (x : Plane) => (x.1^2 - 1, x.2 - t)
    ∀ t : ℝ, {x | G t x = 0}.ncard = 2 := by
  intro G
  let side : Bool → ℝ := fun b => if b then 1 else -1
  let p := fun (i : Bool × Bool) (t : ℝ) => (side i.1,t)
  let patch := fun (i : Bool × Bool) (_ : ℝ) =>
    {x : Plane | 0 < side i.1 * x.1 ∧ (i.2 = true ∨ |x.1| ≤ 2)}
  let strip := fun (_ : Unit) (_ : ℝ) => {x : Plane | |x.1| ≤ 1/2}
  have valid (t : ℝ) (_ : t ∈ (univ : Set ℝ)) (i : Bool × Bool) :
      p i t ∈ (univ : Set Plane) ∧ G t (p i t) = 0 := by
    cases e : i.1 <;> simp [p,G,side,e]
  have uniq (i : Bool × Bool) (t : ℝ) (_ : t ∈ (univ : Set ℝ))
      (x : Plane) (hx : x ∈ patch i t) (hf : G t x = 0) : x = p i t := by
    have eq : x.1^2 = 1 := sub_eq_zero.mp (congrArg Prod.fst hf)
    have hy : x.2 = t := sub_eq_zero.mp (congrArg Prod.snd hf)
    have sign := hx.1
    apply Prod.ext _ hy
    change x.1 = side i.1
    cases e : i.1 <;> simp [e,side] at sign ⊢ <;> nlinarith
  have empty : ∀ t ∈ (univ : Set ℝ), ∀ _ : Unit, ∀ x ∈ strip () t, G t x ≠ 0 := by
    suffices h : ∀ t ∈ (univ : Set ℝ), ∀ x ∈ strip () t, G t x ≠ 0 from
      fun t ht _ => h t ht
    apply exclude_component (g := fun y => -y.1) (m := 3/4) (η := 0) (by simp) (by norm_num)
    intro t _ x hx
    change 3/4 - (0 : ℝ) ≤ -(x.1^2 - 1)
    have b := abs_le.mp (show |x.1| ≤ 1/2 from hx)
    nlinarith [mul_nonneg (sub_nonneg.mpr b.2) (neg_le_iff_add_nonneg.mp b.1)]
  have full : ∀ t ∈ (univ : Set ℝ), {x ∈ (univ : Set Plane) | G t x = 0} =
      range (fun i => p i t) := by
    apply full_coverage (C := patch) (E := strip) valid uniq empty
    intro t _ x _
    by_cases small : |x.1| ≤ 1/2
    · exact Or.inr ⟨(),small⟩
    left
    rcases lt_or_ge x.1 0 with h | h
    · exact ⟨(false,true),by simp [patch, side, h]⟩
    · have pos : 0 < x.1 := lt_of_le_of_ne h (by rintro he; simp [← he] at small)
      exact ⟨(true,true),by simp [patch, side, pos]⟩
  let rep : Bool → Bool × Bool := fun b => (b,false)
  have move : ∀ i, ContinuousOn (p i) univ := fun _ => continuousOn_const.prodMk continuousOn_id
  have inj : Function.Injective (fun i => p (rep i) 0) := by
    intro i j
    cases i <;> cases j <;> norm_num [p,rep,side]
  have single (j : Bool) (t : ℝ) (ht : t ∈ (univ : Set ℝ)) (x : Plane)
      (hx : x ∈ closedBall (p (rep j) t) (1/2)) (zero : G t x = 0) : x = p (rep j) t := by
    apply uniq _ _ ht _ _ zero
    have h := (norm_fst_le (x - p (rep j) t)).trans
      (show ‖x - p (rep j) t‖ ≤ 1/2 by rw [← dist_eq_norm]; exact mem_closedBall.mp hx)
    cases j <;> simp [patch,p,side,rep,abs_le] at h ⊢ <;> refine ⟨?_,?_,?_⟩ <;> linarith
  have count := count_representatives full isPreconnected_univ move rep (mem_univ 0)
    (fun i => ⟨i.1,rfl⟩) inj (c := fun j => p (rep j)) (r := fun _ => 1/2)
    (fun j => move _) (by intros; simp) single
  intro t
  simpa [Nat.card_eq_fintype_card] using (count t (mem_univ _)).2

end PhyslibColdAtoms.ZeroMotion
