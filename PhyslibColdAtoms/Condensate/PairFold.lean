/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Condensate.ZeroMotion
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Set.Card

/-!
# A pair of zeros at contact

## Overview

In the complex field with components `(x² - a(t), y)`, the sign of the level
`a(t)` determines the complete zero set. When positive, it gives two simple
zeros of opposite orientation separated by twice its square root. The two
meet at the origin when the level reaches zero. The determinant of the spatial
derivative vanishes there. A negative level leaves no zeros.

Taking `a(t) = k t` with `k > 0` gives a model of pair creation. Reversing
time gives disappearance. These are explicit fields. The calculation does
not classify arbitrary contacts or assert that a condensate follows this law.

## Key results

* `creation`, `time_reverse` and `disappearance` give exact counts.
* `opposite`, `separation` and `contact` give the spatial derivatives
  and geometry of the pair. `branch_velocity` differentiates its right branch.
* `close_miss` and `hidden_contacts` show why even complete field values at
  two times cannot in general establish the fate of the zeros in between.
-/

noncomputable section

namespace PhyslibColdAtoms.PairFold

open ZeroMotion

/-- A prescribed level as a function of time controls the contact. -/
def field (a : ℝ → ℝ) (z : ℝ × Plane) : Plane := (z.2.1 ^ 2 - a z.1, z.2.2)

/-- All spatial zeros at the specified time. -/
def zeros (a : ℝ → ℝ) (t : ℝ) : Set Plane := {p | field a (t, p) = 0}

/-- The signed determinant of the derivative in the two spatial coordinates. -/
def orientationDet (a : ℝ → ℝ) (t : ℝ) (p : Plane) : ℝ :=
  jacobian (fderiv ℝ (fun q => field a (t, q)) p)

variable {a : ℝ → ℝ} {t k δ : ℝ}

private theorem mem_zeros {p : Plane} :
    p ∈ zeros a t ↔ p.1 ^ 2 = a t ∧ p.2 = 0 := by
  simp [zeros, field, Prod.ext_iff, sub_eq_zero]

/-- Below contact the zero set is empty. -/
theorem no_zeros (h : a t < 0) : zeros a t = ∅ := by
  ext p
  rw [mem_zeros]
  exact iff_of_false (fun e => h.not_ge (e.1 ▸ sq_nonneg _)) (by simp)

/-- At contact the origin is the only zero. -/
theorem single_zero (h : a t = 0) : zeros a t = {0} := by
  ext p
  rw [mem_zeros, h]
  simp [Prod.ext_iff]

/-- The two zeros at positive level lie on the horizontal axis. -/
theorem two_zeros (h : 0 < a t) :
    zeros a t = {(Real.sqrt (a t), 0), (-Real.sqrt (a t), 0)} := by
  ext p
  rw [mem_zeros, ← Real.sq_sqrt h.le, sq_eq_sq_iff_eq_or_eq_neg]
  simp [Prod.ext_iff, or_and_right]

/-- The count includes the degenerate zero just once. -/
theorem count (a : ℝ → ℝ) (t : ℝ) :
    (zeros a t).ncard = if a t < 0 then 0 else if a t = 0 then 1 else 2 := by
  rcases lt_trichotomy (a t) 0 with hn | hz | hp
  · simp [hn, no_zeros hn]
  · simp [hz, single_zero hz]
  · rw [two_zeros hp, Set.ncard_pair, ite_eq_right hp.not_gt, ite_eq_right hp.ne']
    intro he
    have e := congrArg Prod.fst he
    exact (neg_lt_self (Real.sqrt_pos_of_pos hp)).ne e.symm

/-- At a positive rate the linear level has no zeros before time zero, a
single zero at that time and two afterwards. -/
theorem creation (hk : 0 < k) (t : ℝ) :
    (zeros (fun u => k * u) t).ncard = if t < 0 then 0 else if t = 0 then 1 else 2 := by
  rw [count]
  have hn : k * t < 0 ↔ t < 0 := by
    simpa using (mul_lt_mul_iff_right₀ hk (b := t) (c := (0 : ℝ)))
  simp [hn, hk.ne']

/-- Reversing time reverses the sign of the rate everywhere in the field. -/
theorem time_reverse (k t : ℝ) (p : Plane) :
    field (fun u => -k * u) (t, p) = field (fun u => k * u) (-t, p) := by
  simp [field]

/-- A pair disappears when the linear level decreases through zero. -/
theorem disappearance (hk : 0 < k) (t : ℝ) :
    (zeros (fun u => -k * u) t).ncard = if 0 < t then 0 else if t = 0 then 1 else 2 := by
  have eq : zeros (fun u => -k * u) t = zeros (fun u => k * u) (-t) :=
    Set.ext fun p => by simp only [zeros, Set.mem_ofPred_eq, time_reverse]
  rw [eq, creation hk]
  simp

/-- The spatial derivative of the actual field has determinant twice the
horizontal coordinate, even for a level with no time derivative. -/
theorem determinant (a : ℝ → ℝ) (t : ℝ) (p : Plane) : orientationDet a t p = 2 * p.1 := by
  have hx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)
  have hy := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p)
  have hd := (((hx.mul hx).sub (hasFDerivAt_const (a t) p)).prodMk hy).fderiv
  unfold orientationDet
  rw [show (fun q => field a (t, q)) = (fun q => (q.1 * q.1 - a t, q.2)) by
    funext q; simp [field, sq]]
  rw [show fderiv ℝ (fun q : Plane => (q.1 * q.1 - a t, q.2)) p = _ from hd]
  simp [jacobian]
  ring

/-- Both zeros are simple at a positive level. Their orientations are opposite. -/
theorem opposite (h : 0 < a t) :
    0 < orientationDet a t (Real.sqrt (a t), 0) ∧
      orientationDet a t (-Real.sqrt (a t), 0) < 0 := by
  rw [determinant, determinant]
  exact ⟨mul_pos (by norm_num) (Real.sqrt_pos_of_pos h),
    mul_neg_of_pos_of_neg (by norm_num) (neg_neg_of_pos (Real.sqrt_pos_of_pos h))⟩

/-- The sole zero at contact fails the invertibility test for a simple zero. -/
theorem contact (h : a t = 0) : zeros a t = {0} ∧ orientationDet a t 0 = 0 :=
  ⟨single_zero h, by simp [determinant]⟩

/-- Euclidean separation along the horizontal axis for a linearly growing level. -/
theorem separation (hk : 0 < k) (ht : 0 < t) :
    ∃ p q : Plane, zeros (fun u => k * u) t = {p, q} ∧
      Real.sqrt ((p.1 - q.1)^2 + (p.2 - q.2)^2) = 2 * Real.sqrt (k * t) := by
  refine ⟨_, _, two_zeros (a := fun u => k * u) (mul_pos hk ht), ?_⟩
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, sub_neg_eq_add, ← two_mul]
  exact Real.sqrt_sq (by positivity)

/-- Instantaneous velocity of the positive branch away from contact. -/
theorem branch_velocity (hk : 0 < k) (ht : 0 < t) :
    HasDerivAt (fun u => (Real.sqrt (k * u), (0 : ℝ)))
      (k / (2 * Real.sqrt (k * t)), 0) t := by
  have h : HasDerivAt (fun u => k * u) k t := by
    simpa using (hasDerivAt_id' t).const_mul k
  exact (h.sqrt (mul_pos hk ht).ne').prodMk (hasDerivAt_const t 0)

/-- At observation times `-1` and `1` the zeros of this field are at
`x = ±1`. This level keeps the pair separate by at least `2√δ`. -/
def missLevel (δ t : ℝ) := δ + (1 - δ) * t^2

/-- These two contacts enclose an interval with no zeros. -/
def hiddenLevel (t : ℝ) := 2 * t^2 - 1

/-- The closest approach of this pair occurs at time zero. The two
orientations remain distinct however small the positive parameter. -/
theorem close_miss (hδ : 0 < δ) (h1 : δ < 1) :
    (∀ t, δ ≤ missLevel δ t ∧ (zeros (missLevel δ) t).ncard = 2) ∧
    zeros (missLevel δ) 0 = {(Real.sqrt δ, 0), (-Real.sqrt δ, 0)} := by
  constructor
  · intro t
    have h : δ ≤ missLevel δ t := le_add_of_nonneg_right
      (mul_nonneg (sub_nonneg.mpr h1.le) (sq_nonneg _))
    have hp := hδ.trans_le h
    exact ⟨h, by rw [count, ite_eq_right hp.not_gt, ite_eq_right hp.ne']⟩
  · have hz : missLevel δ 0 = δ := by simp [missLevel]
    rw [two_zeros (a := missLevel δ) (t := 0) (hz.symm ▸ hδ), hz]

/-- The entire fields coincide at both observation times. One pair stays
apart for `0 < δ < 1` by `close_miss`. The other meets twice in the gap
and is absent in the middle. -/
theorem hidden_contacts (δ : ℝ) :
    (∀ p, field hiddenLevel (-1, p) = field (missLevel δ) (-1, p)) ∧
    (∀ p, field hiddenLevel (1, p) = field (missLevel δ) (1, p)) ∧
    zeros hiddenLevel 0 = ∅ ∧
    ∃ u : ℝ, 0 < u ∧ u < 1 ∧ zeros hiddenLevel (-u) = {0} ∧ zeros hiddenLevel u = {0} ∧
      (∀ t, |t| < u → zeros hiddenLevel t = ∅) ∧
      (∀ t, u < |t| → (zeros hiddenLevel t).ncard = 2) := by
  let u := Real.sqrt (1/2)
  have hp : 0 < u := Real.sqrt_pos_of_pos (by norm_num)
  have hu : u ^ 2 = 1/2 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, no_zeros (by norm_num [hiddenLevel]), u, hp, ?_, single_zero ?_,
    single_zero ?_, ?_, ?_⟩
  · intro p; norm_num [field, hiddenLevel, missLevel]
  · intro p; norm_num [field, hiddenLevel, missLevel]
  · nlinarith
  · simp [hiddenLevel, hu]
  · unfold hiddenLevel; rw [hu]; norm_num
  · intro t ht
    apply no_zeros
    unfold hiddenLevel
    nlinarith [sq_abs t, pow_lt_pow_left₀ ht (abs_nonneg t) (by norm_num : 2 ≠ (0 : ℕ))]
  · intro t ht
    have hh : 0 < hiddenLevel t := by
      unfold hiddenLevel
      nlinarith [sq_abs t, pow_lt_pow_left₀ ht hp.le (by norm_num : 2 ≠ (0 : ℕ))]
    rw [count, ite_eq_right hh.not_gt, ite_eq_right hh.ne']

end PhyslibColdAtoms.PairFold
