/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Condensate.ZeroMotion
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Interpolating two measured field components

## Overview

Interpolate the real and imaginary parts of a field from the eight corners
of a space-time box. The coordinates and the second derivative bounds are
in physical units. Bounds for the pure second derivatives suffice because
the interpolation is carried out along one coordinate at a time. No
independence of the measurement errors is needed.

## Key results

* `Span.error` gives the error along one coordinate. The coefficient
  of the second derivative bound is one eighth of the squared width.
* `Box.error` adds the three allowances and counts the noise just once.
* `Grid.error` uses the same bound for any point covered by the measurements.
-/

noncomputable section
namespace PhyslibColdAtoms.Simulation.FieldSampling

open Set ZeroMotion

/-- One interpolation interval and the requested fraction along it.
Zero width is allowed, for example at a measured time. -/
structure Span where
  left : ℝ
  right : ℝ
  ordered : left ≤ right
  weight : ℝ
  inside : weight ∈ Icc (0:ℝ) 1

namespace Span

def point (a : Span) : ℝ := (1-a.weight) * a.left + a.weight * a.right

def edge (a : Span) (i : Bool) : ℝ := if i then a.right else a.left

def blend (a : Span) (u : Bool → Plane) : Plane :=
  (1-a.weight) • u false + a.weight • u true

/-- An ordinary second derivative bound along a line, including its endpoints. -/
def Smooth (a : Span) (f : ℝ → ℝ) (M : ℝ) : Prop :=
  ∀ x ∈ Icc a.left a.right, ContDiffAt ℝ 2 f x ∧ |iteratedDeriv 2 f x| ≤ M

/-- Both coordinates must satisfy the line bound. -/
def Regular (a : Span) (f : ℝ → Plane) (M : ℝ) : Prop :=
  a.Smooth (fun x => (f x).1) M ∧ a.Smooth (fun x => (f x).2) M

variable {a : Span} {f : ℝ → ℝ} {M η : ℝ}

theorem point_mem (a : Span) : a.point ∈ Icc a.left a.right := by
  unfold point
  constructor
  · linarith only [mul_nonneg a.inside.1 (sub_nonneg.mpr a.ordered)]
  · linarith only [mul_nonneg (sub_nonneg.mpr a.inside.2) (sub_nonneg.mpr a.ordered)]

private theorem tangent (smooth : a.Smooth f M) (y : ℝ) (hy : y ∈ Icc a.left a.right) :
    |f y - (f a.point + (y-a.point) * deriv f a.point)| ≤ M * (y-a.point)^2 / 2 := by
  by_cases eq : a.point = y
  · simp [eq]
  have sub := uIcc_subset_Icc a.point_mem hy
  have hc : ContDiffOn ℝ 2 f (uIcc a.point y) :=
    fun u hu => (smooth u (sub hu)).1.contDiffWithinAt
  have hd := ((smooth _ a.point_mem).1.differentiableAt (by norm_num)).derivWithin
    (uniqueDiffOn_uIcc eq _ left_mem_uIcc)
  obtain ⟨w, hw, h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1)
    (f := f) eq (by norm_num; exact hc)
  norm_num [Nat.factorial, smul_eq_mul, hd] at h
  rw [h, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2), abs_mul,
    abs_of_nonneg (sq_nonneg (y - a.point))]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (smooth w (sub (uIoo_subset_uIcc_self hw))).2 (sq_nonneg _)) (by norm_num)

private theorem component (smooth : a.Smooth f M) {u v : ℝ}
    (hu : |u - f a.left| ≤ η) (hv : |v - f a.right| ≤ η) :
    |(1-a.weight)*u + a.weight*v - f a.point| ≤ η + M*(a.right-a.left)^2/8 := by
  let e (y z : ℝ) := z - (f a.point + (y-a.point)*deriv f a.point)
  have left : |e a.left u| ≤ η + M*(a.left-a.point)^2/2 :=
    (abs_sub_le _ (f a.left) _).trans
      (add_le_add hu (tangent smooth _ (left_mem_Icc.mpr a.ordered)))
  have right : |e a.right v| ≤ η + M*(a.right-a.point)^2/2 :=
    (abs_sub_le _ (f a.right) _).trans
      (add_le_add hv (tangent smooth _ (right_mem_Icc.mpr a.ordered)))
  have nonneg := sub_nonneg.mpr a.inside.2
  rw [show (1-a.weight)*u + a.weight*v - f a.point =
      (1-a.weight)*e a.left u + a.weight*e a.right v by unfold e point; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg nonneg, abs_of_nonneg a.inside.1]
  refine (add_le_add (mul_le_mul_of_nonneg_left left nonneg)
    (mul_le_mul_of_nonneg_left right a.inside.1)).trans ?_
  have hM := (abs_nonneg _).trans (smooth _ a.point_mem).2
  unfold point
  linarith only [mul_nonneg (mul_nonneg hM (sq_nonneg (a.right-a.left)))
    (sq_nonneg (2*a.weight-1))]

theorem error {g : ℝ → Plane} {u : Bool → Plane} (h : a.Regular g M)
    (read : ∀ i, dist (u i) (g (a.edge i)) ≤ η) :
    dist (a.blend u) (g a.point) ≤ η + M*(a.right-a.left)^2/8 := by
  have l := read false
  have r := read true
  simp only [edge, Bool.false_eq_true, ite_false, ite_true, Prod.dist_eq, Real.dist_eq,
    max_le_iff] at l r
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
  exact ⟨component h.1 l.1 r.1, component h.2 l.2 r.2⟩

end Span

/-- Maximum spacings, pure second derivative bounds and per-reading
error in maximum norm. All three widths can be zero. -/
structure Limits where
  hx : ℝ
  hy : ℝ
  ht : ℝ
  mx : ℝ
  my : ℝ
  mt : ℝ
  noise : ℝ
  mx_nonneg : 0 ≤ mx
  my_nonneg : 0 ≤ my
  mt_nonneg : 0 ≤ mt
  noise_nonneg : 0 ≤ noise

def Limits.allowance (l : Limits) : ℝ :=
  l.noise + l.mx*l.hx^2/8 + l.my*l.hy^2/8 + l.mt*l.ht^2/8

theorem Limits.allowance_nonneg (l : Limits) : 0 ≤ l.allowance := by
  have := l.mx_nonneg
  have := l.my_nonneg
  have := l.mt_nonneg
  have := l.noise_nonneg
  unfold allowance
  positivity

/-- Each coordinate has its own fractional position between the two faces. -/
structure Box where
  x : Span
  y : Span
  t : Span

abbrev Field := ℝ → Plane → Plane

namespace Box

/-- The same reading is used whenever two boxes refer to the same vertex. -/
def interpolate (b : Box) (read : Field) : Plane :=
  b.t.blend fun i => b.y.blend fun j => b.x.blend fun k =>
    read (b.t.edge i) (b.x.edge k, b.y.edge j)

/-- Regularity only along the seven lines used by the interpolant. The
first four lie on edges, the next two on faces, the last inside the box. -/
structure Valid (b : Box) (l : Limits) (f read : Field) : Prop where
  dx : b.x.right - b.x.left ≤ l.hx
  dy : b.y.right - b.y.left ≤ l.hy
  dt : b.t.right - b.t.left ≤ l.ht
  alongX : ∀ i j, b.x.Regular (fun x => f (b.t.edge i) (x, b.y.edge j)) l.mx
  alongY : ∀ i, b.y.Regular (fun y => f (b.t.edge i) (b.x.point, y)) l.my
  alongT : b.t.Regular (fun t => f t (b.x.point, b.y.point)) l.mt
  noise : ∀ i j k, dist (read (b.t.edge i) (b.x.edge k, b.y.edge j))
    (f (b.t.edge i) (b.x.edge k, b.y.edge j)) ≤ l.noise

private theorem bounded {M d : ℝ} (a : Span) (hM : 0 ≤ M) (hd : a.right - a.left ≤ d) :
    M * (a.right - a.left)^2 / 8 ≤ M*d^2/8 := by
  have := sub_nonneg.mpr a.ordered
  gcongr

theorem error {b : Box} {l : Limits} {f read : Field} (h : b.Valid l f read) :
    dist (b.interpolate read) (f b.t.point (b.x.point, b.y.point)) ≤ l.allowance := by
  let row := fun i j => b.x.blend (fun k =>
    read (b.t.edge i) (b.x.edge k, b.y.edge j))
  have hr (i j) : dist (row i j) (f (b.t.edge i) (b.x.point, b.y.edge j)) ≤
      l.noise + l.mx*l.hx^2/8 := by
    exact (Span.error (u := fun k => read (b.t.edge i) (b.x.edge k, b.y.edge j))
      (h.alongX i j) (h.noise i j)).trans (add_le_add le_rfl (bounded b.x l.mx_nonneg h.dx))
  have hs (i) : dist (b.y.blend (row i)) (f (b.t.edge i) (b.x.point, b.y.point)) ≤
      l.noise + l.mx*l.hx^2/8 + l.my*l.hy^2/8 := by
    exact (Span.error (u := row i) (h.alongY i) (hr i)).trans
      (add_le_add le_rfl (bounded b.y l.my_nonneg h.dy))
  exact (Span.error (u := fun i => b.y.blend (row i)) h.alongT hs).trans
    (add_le_add le_rfl (bounded b.t l.mt_nonneg h.dt))

end Box

/-- A source of readings and a box selection rule. The rule can vary
with the evaluation point. Validity is required only where used. -/
structure Grid where
  read : Field
  box : ℝ → Plane → Box

namespace Grid

def field (g : Grid) (t : ℝ) (x : Plane) : Plane := (g.box t x).interpolate g.read

def Covers (g : Grid) (l : Limits) (f : Field) (t : ℝ) (x : Plane) : Prop :=
  let b := g.box t x
  b.t.point = t ∧ (b.x.point, b.y.point) = x ∧ b.Valid l f g.read

theorem error {g : Grid} {l : Limits} {f : Field} {t : ℝ} {x : Plane}
    (h : g.Covers l f t x) : dist (g.field t x) (f t x) ≤ l.allowance := by
  obtain ⟨ht, hx, v⟩ := h
  simpa only [field, ht, hx] using Box.error v

end Grid

/-- A quadratic reaches the one-eighth constant, even with two
identical component errors at both ends of a unit interval. -/
theorem sharp (η : ℝ) (he : 0 ≤ η) :
    let a : Span := ⟨0, 1, zero_le_one, 1/2, by norm_num⟩
    let f := fun x : ℝ => x^2
    a.Smooth f 2 ∧
    |(1-a.weight)*(f a.left + η) + a.weight*(f a.right + η) - f a.point| =
      η + 2*(a.right-a.left)^2/8 := by
  intro a f
  constructor
  · intro x _
    refine ⟨by unfold f; fun_prop, ?_⟩
    norm_num [f, iteratedDeriv_pow, Nat.descFactorial]
  · rw [abs_of_nonneg]
    · norm_num [a, f, Span.point]
      ring
    · norm_num [a, f, Span.point]
      linarith

end PhyslibColdAtoms.Simulation.FieldSampling
