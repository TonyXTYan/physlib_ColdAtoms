/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Condensate.ZeroEnclosure

/-!
# A simple zero throughout a time interval

## Overview

A square moving through a two-dimensional field may contain a unique simple
zero at each time. To bound how far that zero can travel, compare the
corrected fields at a fixed spatial point and control the spatial derivative
on a common convex cell. If the corrected field changes by at most V per
unit time and the correction iteration contracts at rate q, the path travels
at most V / (1 - q) per unit time. This estimate includes the endpoints.
The cell need not map to itself under the iteration.

All conclusions are conditional on the enclosures over the full time set.
The values of a path outside that set are arbitrary. Separate enclosures
can be joined by locating a common zero in their shared time slice.

## Key results

* `interval_path` constructs a unique continuous path in the squares, with
  constant orientation and a bound on its displacement between any two times.
* `moving_path` proves continuity with only moving squares and continuity
  at fixed offsets. `sharp_speed` attains the speed bound.
* `time_variation` derives the temporal input from a bound on a partial
  derivative on an interval.
* `Trajectory.join` tests agreement at a join by containment of a tighter
  position estimate in the other square. `Trajectory.glue` joins the
  paths with their speed and orientation guarantees.
-/

noncomputable section

namespace PhyslibColdAtoms.ZeroMotion

open Metric Set

/-- What is certified on the time set `I`. The sign of the fixed correction
matrix fixes the orientation of the spatial derivative along the path. -/
structure Trajectory (F : ℝ → Plane → Plane) (c : ℝ → Plane) (B : Plane →L[ℝ] Plane)
    (r : ℝ) (I : Set ℝ) (z : ℝ → Plane) : Prop where
  continuous : ContinuousOn z I
  inside : ∀ t ∈ I, z t ∈ closedBall (c t) r
  zero : ∀ t ∈ I, F t (z t) = 0
  unique : ∀ t ∈ I, ∀ x ∈ closedBall (c t) r, F t x = 0 → x = z t
  orientation : ∀ t ∈ I, 0 < jacobian B * jacobian (fderiv ℝ (F t) (z t))

variable {I : Set ℝ} {F : ℝ → Plane → Plane} {c z : ℝ → Plane} {B : Plane →L[ℝ] Plane}
  {r q V : ℝ} {S : Set Plane}

/-- A bound for the partial time derivative after applying the fixed
correction also controls finite differences at a fixed point. One-sided
derivatives within the interval suffice at the ends. -/
theorem time_variation {D : ℝ → Plane → Plane} (conv : Convex ℝ I)
    (der : ∀ t ∈ I, ∀ x ∈ S, HasDerivWithinAt (fun s => B (F s x)) (D t x) I t)
    (bound : ∀ t ∈ I, ∀ x ∈ S, ‖D t x‖ ≤ V) :
    ∀ s ∈ I, ∀ t ∈ I, ∀ x ∈ S, ‖B (F s x - F t x)‖ ≤ V * dist s t := by
  intro s hs t ht x hx
  rw [map_sub, dist_eq_norm]
  exact conv.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => der u hu x hx) (fun u hu => bound u hu x hx) ht hs

private theorem selection (encl : ∀ t ∈ I, Enclosure (F t) B (c t) r q) :
    ∃ z : ℝ → Plane, ∀ t ∈ I, z t ∈ closedBall (c t) r ∧ F t (z t) = 0 := by
  refine Classical.axiomOfChoice (β := fun _ : ℝ => Plane)
    (r := fun t x => t ∈ I → x ∈ closedBall (c t) r ∧ F t x = 0) ?_
  intro t
  by_cases ht : t ∈ I
  · obtain ⟨w,hw,hf,_⟩ := (encl t ht).unique_zero
    exact ⟨w, fun _ => ⟨hw,hf⟩⟩
  · exact ⟨0, fun e => (ht e).elim⟩

private theorem of_selection (encl : ∀ t ∈ I, Enclosure (F t) B (c t) r q)
    (zero : ∀ t ∈ I, z t ∈ closedBall (c t) r ∧ F t (z t) = 0)
    (cont : ContinuousOn z I) : Trajectory F c B r I z := by
  refine ⟨cont, fun t ht => (zero t ht).1, fun t ht => (zero t ht).2, ?_,
    fun t ht => (encl t ht).orientation (zero t ht).1⟩
  intro t ht x hx hf
  obtain ⟨_,_,_,uniq,_⟩ := (encl t ht).unique_zero
  exact (uniq x hx hf).trans (uniq _ (zero t ht).1 (zero t ht).2).symm

/-- On a common convex cell, compare two zeros without assuming that
either lies inside the other's moving square. -/
theorem zero_displacement {s t : ℝ} {x y : Plane}
    (conv : Convex ℝ S) (hx : x ∈ S) (hy : y ∈ S) (fx : F s x = 0) (fy : F t y = 0)
    (diff : ∀ u ∈ S, DifferentiableAt ℝ (F s) u)
    (defect : ∀ u ∈ S, ‖ContinuousLinearMap.id ℝ Plane - B.comp (fderiv ℝ (F s) u)‖ ≤ q)
    (hq : q < 1) (time : ‖B (F s y - F t y)‖ ≤ V * dist s t) :
    dist x y ≤ V / (1-q) * dist s t := by
  have hd (u) (hu : u ∈ S) :
      HasFDerivAt (improve (F s) B)
        (ContinuousLinearMap.id ℝ Plane - B.comp (fderiv ℝ (F s) u)) u :=
    (hasFDerivAt_id u).sub (B.hasFDerivAt.comp u (diff u hu).hasFDerivAt)
  have h := conv.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun u hu => (hd u hu).hasFDerivWithinAt) defect hy hx
  rw [← dist_eq_norm, ← dist_eq_norm] at h
  rw [show improve (F s) B x = x by simp [improve, fx]] at h
  have e : dist (improve (F s) B y) y ≤ V * dist s t := by
    simpa [improve, fy] using time
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (sub_pos.mpr hq)).mpr
  linarith [dist_triangle x (improve (F s) B y) y]

/-- Uniform enclosures throughout the time set and bounds across a common
cell suffice for a trajectory with a speed bound. No smoothness or speed
estimate for the trial centres themselves is required. -/
theorem interval_path (encl : ∀ t ∈ I, Enclosure (F t) B (c t) r q)
    (conv : Convex ℝ S) (cover : ∀ t ∈ I, closedBall (c t) r ⊆ S)
    (diff : ∀ t ∈ I, ∀ x ∈ S, DifferentiableAt ℝ (F t) x)
    (defect : ∀ t ∈ I, ∀ x ∈ S, ‖ContinuousLinearMap.id ℝ Plane - B.comp (fderiv ℝ (F t) x)‖ ≤ q)
    (hv : 0 ≤ V)
    (time : ∀ s ∈ I, ∀ t ∈ I, ∀ x ∈ S, ‖B (F s x - F t x)‖ ≤ V * dist s t) :
    ∃ z : ℝ → Plane, Trajectory F c B r I z ∧
      ∀ s ∈ I, ∀ t ∈ I, dist (z s) (z t) ≤ V / (1-q) * dist s t := by
  obtain ⟨w,hw⟩ := selection encl
  have cell (t) (ht : t ∈ I) := cover t ht (hw t ht).1
  have speed (s) (hs : s ∈ I) (t) (ht : t ∈ I) :
      dist (w s) (w t) ≤ V / (1-q) * dist s t :=
    zero_displacement conv (cell s hs) (cell t ht) (hw s hs).2 (hw t ht).2
      (diff s hs) (defect s hs) (encl s hs).strict (time s hs t ht _ (cell t ht))
  refine ⟨w, of_selection encl hw ?_, speed⟩
  intro t ht
  have pos := div_nonneg hv (sub_nonneg.mpr (encl t ht).strict.le)
  have lip : LipschitzOnWith ⟨V / (1-q), pos⟩ w I := LipschitzOnWith.of_dist_le_mul speed
  exact lip.continuousOn t ht

/-- The path is unique on its time set, even among arbitrary choices
of one zero in each square. -/
theorem Trajectory.eqOn (a : Trajectory F c B r I z) {w : ℝ → Plane}
    (hw : ∀ t ∈ I, w t ∈ closedBall (c t) r) (zero : ∀ t ∈ I, F t (w t) = 0) :
    EqOn w z I :=
  fun t ht => a.unique t ht _ (hw t ht) (zero t ht)

/-- A tighter residual estimate in the first square can fit inside the
second even when the first square itself does not. -/
theorem Trajectory.join (a : Trajectory F c B r I z)
    {J : Set ℝ} {w d : ℝ → Plane} {C : Plane →L[ℝ] Plane} {ρ t : ℝ}
    (b : Trajectory F d C ρ J w) (ht : t ∈ I) (ht' : t ∈ J)
    (e : Enclosure (F t) B (c t) r q)
    (fits : dist (c t) (d t) + ‖B (F t (c t))‖ / (1-q) ≤ ρ) :
    z t = w t := by
  apply b.unique t ht' _ _ (a.zero t ht)
  apply mem_closedBall.mpr
  have h := e.error (mem_closedBall_self e.radius) (a.inside t ht) (a.zero t ht)
  rw [dist_comm] at h
  linarith [dist_triangle (z t) (c t) (d t)]

open Filter Topology in
/-- With moving squares alone, one can still prove continuity. At each
fixed offset inside the square, only continuity in time of the field seen
from the centre is needed. The centres must also move continuously. -/
theorem moving_path (encl : ∀ t ∈ I, Enclosure (F t) B (c t) r q)
    (hc : ContinuousOn c I)
    (seen : ∀ u ∈ closedBall (0 : Plane) r, ContinuousOn (fun t => F t (c t + u)) I) :
    ∃ z : ℝ → Plane, Trajectory F c B r I z := by
  obtain ⟨w,hw⟩ := selection encl
  refine ⟨w, of_selection encl hw ?_⟩
  intro t ht
  let u := w t - c t
  have eq : c t + u = w t := add_sub_cancel _ _
  have hu : u ∈ closedBall (0 : Plane) r := by
    simpa [u, mem_closedBall, dist_eq_norm] using (hw t ht).1
  have hind (s : ℝ) : c s + u ∈ closedBall (c s) r := by
    simpa [mem_closedBall, dist_eq_norm] using hu
  let b (s : ℝ) := ‖B (F s (c s + u))‖ / (1-q) + dist (c s + u) (w t)
  have hb : ContinuousWithinAt b I t :=
    ((B.continuous.continuousAt.comp_continuousWithinAt
      (seen u hu t ht)).norm.div_const _).add
      (((hc t ht).add continuousWithinAt_const).dist continuousWithinAt_const)
  have val : b t = 0 := by simp [b, eq, (hw t ht).2]
  have lim : Tendsto b (𝓝[I] t) (𝓝 0) := val ▸ hb.tendsto
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ lim
  filter_upwards [self_mem_nhdsWithin] with s hs
  have err := (encl s hs).error (hind s) (hw s hs).1 (hw s hs).2
  rw [dist_comm] at err
  exact (dist_triangle _ (c s + u) _).trans (add_le_add err le_rfl)

/-- Two certified points on the same path have spatial determinants
of the same sign. -/
theorem Trajectory.same_sign (a : Trajectory F c B r I z) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    0 < jacobian (fderiv ℝ (F s) (z s)) * jacobian (fderiv ℝ (F t) (z t)) := by
  have h := mul_pos (a.orientation s hs) (a.orientation t ht)
  rw [mul_mul_mul_comm] at h
  exact pos_of_mul_pos_right h (mul_self_nonneg _)

/-- A translating affine field attains the speed bound for every allowed
rate. Its corrected time derivative has norm one. -/
theorem sharp_speed (hq : 0 ≤ q) (h : q < 1) :
    let B := ContinuousLinearMap.id ℝ Plane
    let G := fun (t : ℝ) (x : Plane) => (1-q) • x - (t,0)
    let p := fun t : ℝ => (t/(1-q), (0 : ℝ))
    (∀ t, Enclosure (G t) B (p t) 1 q) ∧
    (∀ s t x, ‖B (G s x - G t x)‖ = dist s t) ∧
    (∀ t, G t (p t) = 0) ∧
    (∀ s t, dist (p s) (p t) = 1/(1-q) * dist s t) := by
  intro B G p
  have hp := sub_pos.mpr h
  have zero (t : ℝ) : G t (p t) = 0 := by
    simp [G,p,Prod.ext_iff]
    field_simp
    ring
  refine ⟨?_, ?_, zero, ?_⟩
  · intro t
    have hd (x : Plane) : HasFDerivAt (G t) ((1-q) • B) x :=
      ((hasFDerivAt_id x).const_smul (1-q)).sub_const (t,0)
    refine ⟨zero_le_one, hq, h, by simp [B,jacobian], by simpa [zero] using hp.le,
      fun x _ => (hd x).differentiableAt, ?_⟩
    intro x _
    rw [(hd x).fderiv]
    have eq : ContinuousLinearMap.id ℝ Plane - B.comp ((1-q) • B) = q • B := by
      apply ContinuousLinearMap.ext
      intro y
      simp [B, sub_smul]
    rw [eq]
    simp [B, norm_smul, abs_of_nonneg hq]
  · intro s t x
    simp [G, B, Prod.norm_def, dist_eq_norm, abs_sub_comm s t]
  · intro s t
    simp [p, dist_eq_norm, Prod.norm_def]
    rw [← sub_div, abs_div, abs_of_pos hp]
    ring

/-- Join two trajectories with a common endpoint. Their enclosures and
correction matrices may differ. The orientation on the first interval
persists on the second and the larger of the speed bounds suffices. -/
theorem Trajectory.glue {a b d W : ℝ} {w e : ℝ → Plane} {C : Plane →L[ℝ] Plane} {ρ : ℝ}
    (left : Trajectory F c B r (Icc a b) z) (right : Trajectory F e C ρ (Icc b d) w)
    (ab : a ≤ b) (bd : b ≤ d) (meet : z b = w b)
    (first : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, dist (z s) (z t) ≤ V * dist s t)
    (second : ∀ s ∈ Icc b d, ∀ t ∈ Icc b d, dist (w s) (w t) ≤ W * dist s t) :
    ∃ p : ℝ → Plane, EqOn p z (Icc a b) ∧ EqOn p w (Icc b d) ∧ ContinuousOn p (Icc a d) ∧
      (∀ t ∈ Icc a d, F t (p t) = 0 ∧ 0 < jacobian B * jacobian (fderiv ℝ (F t) (p t))) ∧
      ∀ s ∈ Icc a d, ∀ t ∈ Icc a d, dist (p s) (p t) ≤ max V W * dist s t := by
  let p := fun t => if t ≤ b then z t else w t
  have l : EqOn p z (Icc a b) := fun _ ht => ite_eq_left ht.2
  have r' : EqOn p w (Icc b d) := by
    intro t ht
    by_cases h : t ≤ b
    · rw [le_antisymm h ht.1]
      simpa [p] using meet
    · exact ite_eq_right h
  have endL : b ∈ Icc a b := right_mem_Icc.mpr ab
  have startR : b ∈ Icc b d := left_mem_Icc.mpr bd
  have onL (s) (hs : s ∈ Icc a b) (t) (ht : t ∈ Icc a b) :
      dist (p s) (p t) ≤ max V W * dist s t := by
    rw [l hs, l ht]
    exact (first s hs t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  have onR (s) (hs : s ∈ Icc b d) (t) (ht : t ∈ Icc b d) :
      dist (p s) (p t) ≤ max V W * dist s t := by
    rw [r' hs, r' ht]
    exact (second s hs t ht).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
  have across (s) (hs : s ∈ Icc a b) (t) (ht : t ∈ Icc b d) :
      dist (p s) (p t) ≤ max V W * dist s t := by
    have h : dist s b + dist b t = dist s t := by
      rw [Real.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.2),
        abs_of_nonpos (sub_nonpos.mpr ht.1), abs_of_nonpos (sub_nonpos.mpr (hs.2.trans ht.1))]
      ring
    rw [← h, mul_add]
    exact (dist_triangle _ (p b) _).trans
      (add_le_add (onL s hs b endL) (onR b startR t ht))
  have speed (s) (hs : s ∈ Icc a d) (t) (ht : t ∈ Icc a d) :
      dist (p s) (p t) ≤ max V W * dist s t := by
    rcases le_total s b with h | h <;> rcases le_total t b with k | k
    · exact onL s ⟨hs.1,h⟩ t ⟨ht.1,k⟩
    · exact across s ⟨hs.1,h⟩ t ⟨k,ht.2⟩
    · rw [dist_comm, dist_comm s t]
      exact across t ⟨ht.1,k⟩ s ⟨h,hs.2⟩
    · exact onR s ⟨h,hs.2⟩ t ⟨k,ht.2⟩
  refine ⟨p, l, r', ?_, ?_, speed⟩
  · have lip : LipschitzOnWith (max V W).toNNReal p (Icc a d) :=
      LipschitzOnWith.of_dist_le_mul fun s hs t ht =>
        (speed s hs t ht).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg)
    exact lip.continuousOn
  intro t ht
  rcases le_total t b with h | h
  · have hL : t ∈ Icc a b := ⟨ht.1,h⟩
    rw [l hL]
    exact ⟨left.zero t hL, left.orientation t hL⟩
  · have hR : t ∈ Icc b d := ⟨h,ht.2⟩
    rw [r' hR]
    refine ⟨right.zero t hR, ?_⟩
    have orient := left.orientation b endL
    rw [meet] at orient
    have h' := mul_pos orient (right.same_sign hR startR)
    rw [mul_mul_mul_comm] at h'
    exact pos_of_mul_pos_left h' (mul_self_nonneg _)

end PhyslibColdAtoms.ZeroMotion
