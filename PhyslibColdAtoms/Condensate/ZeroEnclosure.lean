/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Condensate.ZeroContinuation
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A unique zero inside a prescribed square

## Overview

Start with a trial centre and a fixed approximate inverse of the spatial
derivative. Subtract the preconditioned field at every step. If the derivative
of this iteration has norm at most q < 1 throughout a closed square and its
first step fits within the remaining margin, the square contains exactly one
zero. The product norm is the maximum of the two coordinate magnitudes.

The derivative bound is uniform on the square. Checking only its centre or
four corners cannot supply that hypothesis. The iteration and error bounds
use real arithmetic.

## Key results

* `Enclosure.unique_zero` supplies a zero and excludes other zeros in the square.
* `Enclosure.error` bounds the distance to the zero by a residual at any trial point.
* `Enclosure.iterate_error` gives the geometric error bound after a fixed number of steps.
* `Enclosure.orientation` determines the determinant sign throughout the square.
* `Enclosure.continue_zero` starts a unique local path from the enclosed event.
-/

noncomputable section

namespace PhyslibColdAtoms.ZeroMotion
open Metric Filter Topology

/-- An iteration with a fixed approximate inverse. -/
def improve (f : Plane → Plane) (B : Plane →L[ℝ] Plane) (x : Plane) : Plane :=
  x - B (f x)

/-- All inequalities for a closed square of radius `r` about `c`. -/
structure Enclosure (f : Plane → Plane) (B : Plane →L[ℝ] Plane) (c : Plane) (r q : ℝ) : Prop where
  radius : 0 ≤ r
  rate : 0 ≤ q
  strict : q < 1
  nonsingular : jacobian B ≠ 0
  initial : ‖B (f c)‖ ≤ (1 - q) * r
  diff : ∀ x ∈ closedBall c r, DifferentiableAt ℝ f x
  defect : ∀ x ∈ closedBall c r, ‖ContinuousLinearMap.id ℝ Plane - B.comp (fderiv ℝ f x)‖ ≤ q

variable {f : Plane → Plane} {B : Plane →L[ℝ] Plane} {c x y z : Plane} {r q : ℝ}

namespace Enclosure

variable (a : Enclosure f B c r q)
include a

theorem contracts (hx : x ∈ closedBall c r) (hy : y ∈ closedBall c r) :
    dist (improve f B x) (improve f B y) ≤ q * dist x y := by
  have hd (w) (hw : w ∈ closedBall c r) :
      HasFDerivAt (improve f B) (ContinuousLinearMap.id ℝ Plane - B.comp (fderiv ℝ f w)) w :=
    (hasFDerivAt_id w).sub (B.hasFDerivAt.comp w (a.diff w hw).hasFDerivAt)
  rw [dist_eq_norm, dist_eq_norm]
  exact (convex_closedBall c r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun w hw => (hd w hw).hasFDerivWithinAt) a.defect hy hx

theorem stays : Set.MapsTo (improve f B) (closedBall c r) (closedBall c r) := by
  intro w hw
  apply mem_closedBall.mpr
  have step : dist (improve f B c) c = ‖B (f c)‖ := by
    simp [improve]
  refine (dist_triangle _ (improve f B c) _).trans ?_
  rw [step]
  have h := (a.contracts hw (mem_closedBall_self a.radius)).trans
    (mul_le_mul_of_nonneg_left (mem_closedBall.mp hw) a.rate)
  linarith [a.initial]

theorem fixed : Function.IsFixedPt (improve f B) x ↔ f x = 0 := by
  change x - B (f x) = x ↔ _
  rw [sub_eq_self]
  exact ⟨fun e => velocity_unique a.nonsingular (e.trans (map_zero B).symm),
    fun e => by rw [e, map_zero]⟩

/-- The distance bound is valid at any trial point in the same square. -/
theorem error (hx : x ∈ closedBall c r) (hz : z ∈ closedBall c r) (zero : f z = 0) :
    dist x z ≤ ‖B (f x)‖ / (1-q) := by
  have h := a.contracts hx hz
  rw [show improve f B z = z from a.fixed.mpr zero] at h
  have d := dist_triangle x (improve f B x) z
  have step : dist x (improve f B x) = ‖B (f x)‖ := by simp [improve]
  rw [step] at d
  apply (le_div_iff₀ (sub_pos.mpr a.strict)).mpr
  linarith

theorem unique_zero :
    ∃ z ∈ closedBall c r, f z = 0 ∧
      (∀ x ∈ closedBall c r, f x = 0 → x = z) ∧
      Tendsto (fun n : ℕ => (improve f B)^[n] c) atTop (𝓝 z) := by
  have lip : LipschitzOnWith ⟨q,a.rate⟩ (improve f B) (closedBall c r) :=
    LipschitzOnWith.of_dist_le_mul fun _ hx _ hy => a.contracts hx hy
  have ctr : ContractingWith ⟨q,a.rate⟩ (a.stays.restrict _ _ _) :=
    ⟨NNReal.coe_lt_coe.mp a.strict, fun x y => lip x.property y.property⟩
  obtain ⟨w,hw,fix,lim,_⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete a.stays ctr (mem_closedBall_self a.radius) (edist_ne_top _ _)
  have zero := a.fixed.mp fix
  refine ⟨w,hw,zero,?_,lim⟩
  intro u hu e
  have d := a.error hu hw zero
  rw [e,map_zero,norm_zero,zero_div] at d
  exact dist_le_zero.mp d

theorem iterate_error (hz : z ∈ closedBall c r) (zero : f z = 0) (n : ℕ) :
    dist ((improve f B)^[n] c) z ≤ q^n * (‖B (f c)‖ / (1-q)) := by
  have hc := mem_closedBall_self (x := c) a.radius
  induction n with
  | zero => simpa using a.error hc hz zero
  | succ n ih =>
    have d := a.contracts (a.stays.iterate n hc) hz
    rw [show improve f B z = z from a.fixed.mpr zero] at d
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact d.trans (mul_le_mul_of_nonneg_left ih a.rate)
end Enclosure

private theorem coords (L : Plane →L[ℝ] Plane) (u : Plane) :
    L u = u.1 • L (1,0) + u.2 • L (0,1) := by
  rw [← map_smul, ← map_smul, ← map_add]
  simp [Prod.smul_mk, Prod.mk_add_mk]

theorem jacobian_comp (P Q : Plane →L[ℝ] Plane) :
    jacobian (P.comp Q) = jacobian P * jacobian Q := by
  simp only [jacobian, ContinuousLinearMap.comp_apply]
  rw [coords P (Q (1,0)), coords P (Q (0,1))]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- In the maximum norm, testing the two diagonals gives strict row
dominance with positive diagonal entries. -/
theorem positive_near_identity {L : Plane →L[ℝ] Plane}
    (small : ‖ContinuousLinearMap.id ℝ Plane - L‖ < 1) :
    0 < jacobian L := by
  have test (u : Plane) (hu : ‖u‖ = 1) :
      |u.1 - (L u).1| < 1 ∧ |u.2 - (L u).2| < 1 := by
    have e := (ContinuousLinearMap.id ℝ Plane - L).le_opNorm u
    rw [hu, mul_one] at e
    simpa [Prod.norm_def, Real.norm_eq_abs] using e.trans_lt small
  have a := test (1,1) (by simp [Prod.norm_def])
  have b := test (1,-1) (by simp [Prod.norm_def])
  rw [coords L (1,1)] at a
  rw [coords L (1,-1)] at b
  simp only [one_smul, neg_smul, Prod.fst_add, Prod.snd_add, Prod.fst_neg,
    Prod.snd_neg, abs_lt] at a b
  have x : |(L (0,1)).1| < (L (1,0)).1 := abs_lt.mpr ⟨by linarith,by linarith⟩
  have y : |(L (1,0)).2| < (L (0,1)).2 := abs_lt.mpr ⟨by linarith,by linarith⟩
  apply sub_pos.mpr
  apply (le_abs_self _).trans_lt
  rw [abs_mul, mul_comm]
  exact (mul_le_mul_of_nonneg_right x.le (abs_nonneg _)).trans_lt
    (mul_lt_mul_of_pos_left y ((abs_nonneg _).trans_lt x))

/-- The derivative has the orientation of the approximate inverse everywhere
in the square, including at the enclosed zero. -/
theorem Enclosure.orientation (a : Enclosure f B c r q) (hx : x ∈ closedBall c r) :
    0 < jacobian B * jacobian (fderiv ℝ f x) := by
  rw [← jacobian_comp]
  exact positive_near_identity ((a.defect x hx).trans_lt a.strict)

theorem Enclosure.simple (a : Enclosure f B c r q) (hx : x ∈ closedBall c r) :
    jacobian (fderiv ℝ f x) ≠ 0 :=
  (mul_ne_zero_iff.mp (a.orientation hx).ne').2

/-- An enclosure at one time supplies the initial event for the local
motion. Joint smoothness is required near that event. -/
theorem Enclosure.continue_zero {F : ℝ × Plane → Plane} {t : ℝ}
    (a : Enclosure (fun p => F (t,p)) B c r q)
    (smooth : ∀ p ∈ closedBall c r, F (t,p) = 0 → ContDiffAt ℝ 1 F (t,p)) :
    ∃ z ∈ closedBall c r, (∀ p ∈ closedBall c r, F (t,p) = 0 ↔ p = z) ∧
      ∃ (path : ℝ → Plane) (v : Plane), path t = z ∧
        Motion F path t (fderiv ℝ F (t,z)) v ∧
        (∀ᶠ p in 𝓝 (t,z), F p = 0 ↔ path p.1 = p.2) := by
  obtain ⟨w,hw,zero,unique,_⟩ := a.unique_zero
  have hf := smooth w hw zero
  have e : HasFDerivAt (fun y : Plane => (t,y)) (ContinuousLinearMap.inr ℝ ℝ Plane) w :=
    (hasFDerivAt_const t w).prodMk (hasFDerivAt_id _)
  have hd : HasFDerivAt (fun y => F (t,y)) (spatial (fderiv ℝ F (t,w))) w :=
    (hf.differentiableAt one_ne_zero).hasFDerivAt.comp w e
  have h := a.simple hw
  rw [hd.fderiv] at h
  obtain ⟨path,v,start,m,_,graph⟩ := exists_motion_fderiv hf zero h
  exact ⟨w,hw,fun p hp => ⟨unique p hp, fun eq => eq.symm ▸ zero⟩,path,v,start,m,graph⟩

/-- Any translated identity with its zero in the square passes at rate
zero, including equality at the boundary. -/
theorem translated (hz : z ∈ closedBall c r) :
    Enclosure (fun x => x - z) (ContinuousLinearMap.id ℝ Plane) c r 0 := by
  have h : ‖c - z‖ ≤ r := by rw [← dist_eq_norm, dist_comm]; exact mem_closedBall.mp hz
  refine ⟨(norm_nonneg _).trans h, le_rfl, zero_lt_one, by simp [jacobian],
    by simpa using h, fun x _ => (differentiableAt_id.sub_const z), ?_⟩
  intro x _
  have hd : HasFDerivAt (fun p : Plane => p - z) (ContinuousLinearMap.id ℝ Plane) x :=
    (hasFDerivAt_id x).sub_const z
  simp [hd.fderiv]

/-- At rate one the zero field meets the non-strict derivative and
residual bounds but every point is a zero. -/
theorem sharp_rate :
    let I := ContinuousLinearMap.id ℝ Plane
    let g := fun _ : Plane => (0 : Plane)
    ‖I (g 0)‖ ≤ (1 - (1:ℝ)) * 1 ∧
    (∀ x : Plane, ‖I - I.comp (fderiv ℝ g x)‖ ≤ 1) ∧
    ¬∃! x ∈ closedBall (0 : Plane) 1, g x = 0 := by
  intro I g
  refine ⟨by simp [g], ?_, ?_⟩
  · intro x
    simp [g,I]
  · rintro ⟨w,_,uniq⟩
    have h := (uniq (0,0) (by simp [g])).trans (uniq (1,0) (by simp [g,mem_closedBall,Prod.norm_def])).symm
    simp at h

end PhyslibColdAtoms.ZeroMotion
