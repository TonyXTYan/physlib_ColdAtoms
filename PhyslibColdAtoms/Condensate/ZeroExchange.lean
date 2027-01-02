/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Condensate.ZeroMotion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Exchanging two simple zeros between identical observations

## Overview

In complex notation take the field z² − p² with p on the unit circle.
In one history p stays at 1. In the other it travels anticlockwise through
half a turn in unit time. In both, the two simple zeros keep the same
orientation. Both observed fields agree at times zero and one, yet the
zero that started on the right ends on opposite sides in the two histories.

The obstruction applies to any deterministic estimate using just the two
endpoint fields. A sample halfway through distinguishes these two histories.
That observation alone need not distinguish arbitrary intervening motions.

## Key results

* `two_simple` gives all zeros, their separation and their determinants.
* `histories` exhibits both complete pairs of continuous simple zero paths.
* `follow` proves uniqueness of a continuous choice from its initial label.
* `same_endpoints` and `different_midpoint` compare the two fields.
* `endpoint_error` bounds the worst error from below by one unit of length.
-/

noncomputable section

namespace PhyslibColdAtoms.ZeroMotion.Exchange
open Set

/-- The real and imaginary parts of z² − p². -/
def field (p x : Plane) : Plane :=
  (x.1*x.1 - x.2*x.2 - (p.1*p.1 - p.2*p.2), 2*(x.1*x.2) - 2*(p.1*p.2))

/-- The factorisation into the two squared distances shows exhaustiveness
even when expressed entirely in real coordinates. -/
theorem zeros (p x : Plane) : field p x = 0 ↔ x = p ∨ x = -p := by
  constructor
  · intro h
    have prod : ((x.1-p.1)^2 + (x.2-p.2)^2) * ((x.1+p.1)^2 + (x.2+p.2)^2) = 0 := by
      calc
        _ = (field p x).1^2 + (field p x).2^2 := by unfold field; ring
        _ = 0 := by simp [h]
    rcases mul_eq_zero.mp prod with e | e
    · left
      ext <;> nlinarith [sq_nonneg (x.1-p.1), sq_nonneg (x.2-p.2)]
    · right
      ext <;> simp only [Prod.fst_neg, Prod.snd_neg] <;>
        nlinarith [sq_nonneg (x.1+p.1), sq_nonneg (x.2+p.2)]
  · rintro (rfl | rfl) <;> simp [field]

/-- The determinant is four times the squared radius. -/
theorem determinant (p x : Plane) :
    jacobian (fderiv ℝ (field p) x) = 4 * (x.1^2 + x.2^2) := by
  have dx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := x)
  have dy := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := x)
  have hd := (((dx.mul dx).sub (dy.mul dy)).sub_const (p.1*p.1-p.2*p.2)).prodMk
    (((dx.mul dy).const_mul 2).sub_const (2*(p.1*p.2)))
  change HasFDerivAt (field p) _ x at hd
  rw [hd.fderiv]
  simp [jacobian]
  ring

/-- The two roots are distinct and both have positive determinant four
whenever p lies on the unit circle. -/
theorem two_simple {p : Plane} (unit : p.1^2 + p.2^2 = 1) :
    p ≠ -p ∧ (∀ x, field p x = 0 ↔ x = p ∨ x = -p) ∧
    ∀ x, field p x = 0 → jacobian (fderiv ℝ (field p) x) = 4 := by
  refine ⟨?_, zeros p, ?_⟩
  · intro e
    have a : p.1 = -p.1 := congrArg Prod.fst e
    have b : p.2 = -p.2 := congrArg Prod.snd e
    rw [show p.1 = 0 by linarith, show p.2 = 0 by linarith] at unit
    norm_num at unit
  · intro x hx
    rw [determinant]
    rcases (zeros p x).mp hx with rfl | rfl <;> simp [unit]

/-- A continuous choice cannot switch from p to −p without the scalar
product passing through zero. At either root that product is ±1. -/
theorem follow {p z : ℝ → Plane} (hp : ContinuousOn p (Icc 0 1))
    (unit : ∀ t ∈ Icc (0 : ℝ) 1, (p t).1^2 + (p t).2^2 = 1)
    (hz : ContinuousOn z (Icc 0 1)) (zero : ∀ t ∈ Icc (0 : ℝ) 1, field (p t) (z t) = 0)
    (start : z 0 = p 0) : EqOn z p (Icc 0 1) := by
  let d := fun t => (p t).1 * (z t).1 + (p t).2 * (z t).2
  have cont : ContinuousOn d (Icc 0 1) := (hp.fst.mul hz.fst).add (hp.snd.mul hz.snd)
  have same (t) (ht : t ∈ Icc (0 : ℝ) 1) (h : z t = p t) : d t = 1 := by
    simpa [d, h, sq] using unit t ht
  have other (t) (ht : t ∈ Icc (0 : ℝ) 1) (h : z t = -p t) : d t = -1 := by
    simp only [d, h, Prod.fst_neg, Prod.snd_neg]
    nlinarith [unit t ht]
  intro t ht
  rcases (zeros _ _).mp (zero t ht) with e | e
  · exact e
  have sub : Icc (0 : ℝ) t ⊆ Icc 0 1 := Icc_subset_Icc_right ht.2
  have h0 : 0 ∈ Icc (d t) (d 0) := by
    rw [other t ht e, same 0 (left_mem_Icc.mpr zero_le_one) start]
    norm_num
  obtain ⟨u,hu,eq⟩ := intermediate_value_Icc' ht.1 (cont.mono sub) h0
  rcases (zeros _ _).mp (zero u (sub hu)) with h | h
  · linarith [same u (sub hu) h]
  · linarith [other u (sub hu) h]

/-- The fixed positive-axis point. -/
def right : Plane := (1,0)

/-- A half turn in unit time. The other root is its negative. -/
def turnPath (t : ℝ) : Plane := (Real.cos (Real.pi*t), Real.sin (Real.pi*t))

theorem continuous_turn : Continuous turnPath := by unfold turnPath; fun_prop

theorem turn_unit (t : ℝ) : (turnPath t).1^2 + (turnPath t).2^2 = 1 :=
  Real.cos_sq_add_sin_sq _

/-- Each of the two histories has exactly the two displayed continuous
branches. Both branches are simple at every time. -/
theorem histories :
    ∀ p ∈ ({(fun _ : ℝ => right), turnPath} : Set (ℝ → Plane)),
      Continuous p ∧ Continuous (fun t => -p t) ∧
      ∀ t, p t ≠ -p t ∧ (∀ x, field (p t) x = 0 ↔ x = p t ∨ x = -p t) ∧
        ∀ x, field (p t) x = 0 → jacobian (fderiv ℝ (field (p t)) x) = 4 := by
  intro p hp
  have spec : Continuous p ∧ ∀ t, (p t).1^2 + (p t).2^2 = 1 := by
    simp only [mem_insert_iff, mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · exact ⟨continuous_const, by simp [right]⟩
    · exact ⟨continuous_turn, turn_unit⟩
  exact ⟨spec.1, spec.1.neg, fun t => two_simple (spec.2 t)⟩

theorem turn_ends : turnPath 0 = right ∧ turnPath 1 = -right := by
  simp [turnPath, right]

/-- The whole fields agree at both endpoints, including away from the roots. -/
theorem same_endpoints : field (turnPath 0) = field right ∧ field (turnPath 1) = field right := by
  rw [turn_ends.1, turn_ends.2]
  exact ⟨rfl, by funext x; simp [field]⟩

/-- The very centre of the domain already separates the histories at the midpoint. -/
theorem different_midpoint : field (turnPath (1/2)) 0 ≠ field right 0 := by
  norm_num [turnPath, right, field, Prod.ext_iff, mul_one_div]

/-- On the turning field a continuous zero starting on the right ends
on the left. On the stationary field it must stay on the right. -/
theorem pairing {z w : ℝ → Plane}
    (hz : ContinuousOn z (Icc 0 1)) (hw : ContinuousOn w (Icc 0 1))
    (fz : ∀ t ∈ Icc (0 : ℝ) 1, field (turnPath t) (z t) = 0)
    (fw : ∀ t ∈ Icc (0 : ℝ) 1, field right (w t) = 0)
    (z0 : z 0 = right) (w0 : w 0 = right) : z 1 = -right ∧ w 1 = right := by
  have h := follow continuous_turn.continuousOn (fun t _ => turn_unit t) hz fz
    (z0.trans turn_ends.1.symm)
  have h' := follow (p := fun _ => right) continuousOn_const (by intros; simp [right]) hw fw w0
  exact ⟨(h (right_mem_Icc.mpr zero_le_one)).trans turn_ends.2, h' (right_mem_Icc.mpr zero_le_one)⟩

/-- Every estimate of the endpoint of the zero starting on the right
using the two observed fields alone errs by at least one in one history.
Distances use the maximum norm. -/
theorem endpoint_error (estimate : (Plane → Plane) → (Plane → Plane) → Plane) :
    1 ≤ dist (estimate (field right) (field right)) right ∨
    1 ≤ dist (estimate (field (turnPath 0)) (field (turnPath 1))) (turnPath 1) := by
  rw [same_endpoints.1, same_endpoints.2, turn_ends.2]
  let x := estimate (field right) (field right)
  have sep : dist right (-right) = 2 := by
    norm_num [right,dist_eq_norm,Prod.norm_def]
  have h := dist_triangle right x (-right)
  rw [sep, dist_comm right x] at h
  change 1 ≤ dist x right ∨ 1 ≤ dist x (-right)
  by_contra! e
  linarith

end PhyslibColdAtoms.ZeroMotion.Exchange
