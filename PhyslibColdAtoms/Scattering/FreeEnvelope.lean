/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import PhyslibColdAtoms.Scattering.FreeWaves

/-!
# How large a free wave can be

## Overview

Every free radial wave with angular momentum `l` is `g = A ŝ_l + B ĉ_l`. Far away it is a sine with
the size `√(A² + B²)`. Here its value at a finite `x = kr` is bounded by that size, for every `l` at
once and without any property of Bessel functions beyond their equation.

The tool is the sum `g'² + (1 - l(l+1)/x²) g²`, which grows with `x` and tends to `A² + B²`. Outside
the turning point `x² = l(l+1)` it bounds `g`. Inside, a wave that grows there cannot be larger than
at the turning point, and it is smaller by a power of `x²/l(l+1)`.

## Key results

* `energy_le` : `g'² + (1 - λ/x²) g² ≤ A² + B²` with `λ = l(l+1)`.
* `sq_le_turning` : `g² ≤ 4√λ (A² + B²)` for `x² ≥ λ`, and for `x² ≤ λ` if `g` grows there.
* `sq_le_envelope` : **`g² ≤ 320 x⁴/λ^{3/2} (A² + B²)`** for all `x ≥ 1` under the same condition.
  The sum over all `l ≥ 1` with the weights `2l + 1` is finite.
* `sq_le_near` : `g² ≤ (25/4) x^{2l+2}/((2l+1)!!)² (A² + B²)` for `x ≤ 1` if `x g' ≥ g > 0`.
-/

namespace PhyslibColdAtoms.Scattering

open Set Filter
open scoped Topology Nat

/-- The free wave `A ŝ_l + B ĉ_l`. -/
noncomputable def freeMix (l : ℕ) (A B x : ℝ) : ℝ := A * freeS l x + B * freeC l x

/-- Its slope. -/
noncomputable def freeMix' (l : ℕ) (A B x : ℝ) : ℝ := A * freeS' l x + B * freeC' l x

variable {l : ℕ} {A B x y : ℝ}

lemma hasDerivAt_freeMix (hx : x ≠ 0) : HasDerivAt (freeMix l A B) (freeMix' l A B x) x :=
  ((hasDerivAt_freeS l hx).const_mul A).add ((hasDerivAt_freeC l hx).const_mul B)

lemma hasDerivAt_freeMix' (hx : x ≠ 0) :
    HasDerivAt (freeMix' l A B) ((l * (l + 1) / x ^ 2 - 1) * freeMix l A B x) x :=
  (((hasDerivAt_freeS' l hx).const_mul A).add ((hasDerivAt_freeC' l hx).const_mul B)).congr_deriv
    (by rw [freeMix]; ring)

lemma freeMix_neg : freeMix l (-A) (-B) x = -freeMix l A B x := by rw [freeMix, freeMix]; ring

lemma freeMix'_neg : freeMix' l (-A) (-B) x = -freeMix' l A B x := by rw [freeMix', freeMix']; ring

/-! ## A. The sum that only grows -/

/-- `g'² + (1 - λ/x²) g²`. -/
noncomputable def freeEnergy (l : ℕ) (A B x : ℝ) : ℝ :=
  freeMix' l A B x ^ 2 + (1 - l * (l + 1) / x ^ 2) * freeMix l A B x ^ 2

lemma hasDerivAt_freeEnergy (hx : x ≠ 0) :
    HasDerivAt (freeEnergy l A B) (2 * (l * (l + 1)) / x ^ 3 * freeMix l A B x ^ 2) x := by
  have h1 := (hasDerivAt_freeMix' (l := l) (A := A) (B := B) hx).pow 2
  have h2 := (hasDerivAt_freeMix (l := l) (A := A) (B := B) hx).pow 2
  have h3 : HasDerivAt (fun x : ℝ => 1 - (l : ℝ) * (l + 1) / x ^ 2) (2 * (l * (l + 1)) / x ^ 3) x := by
    refine (((hasDerivAt_const x ((l : ℝ) * (l + 1))).div (hasDerivAt_pow 2 x)
      (pow_ne_zero 2 hx)).const_sub 1).congr_deriv ?_
    field_simp
    push_cast
    ring
  refine (h1.add (h3.mul h2)).congr_deriv ?_
  simp only [Pi.pow_apply]
  field_simp
  push_cast
  ring

lemma monotoneOn_freeEnergy : MonotoneOn (freeEnergy l A B) (Ioi 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun x hx => (hasDerivAt_freeEnergy (ne_of_gt hx)).continuousAt.continuousWithinAt)
    (fun x hx => (hasDerivAt_freeEnergy
      (ne_of_gt (interior_subset hx))).differentiableAt.differentiableWithinAt) fun x hx => ?_
  have hx : 0 < x := interior_subset hx
  rw [(hasDerivAt_freeEnergy hx.ne').deriv]
  positivity

lemma tendsto_freeEnergy : Tendsto (freeEnergy l A B) atTop (𝓝 (A ^ 2 + B ^ 2)) := by
  obtain ⟨⟨s1, s2⟩, c1, c2⟩ := tendsto_free l
  set θ : ℝ → ℝ := fun x => x - l * (Real.pi / 2) with hθ
  set a : ℝ → ℝ := fun x => A * Real.sin (θ x) + B * Real.cos (θ x) with ha
  set b : ℝ → ℝ := fun x => A * Real.cos (θ x) - B * Real.sin (θ x) with hb
  have da : Tendsto (fun x => freeMix l A B x - a x) atTop (𝓝 0) := by
    have := (s1.const_mul A).add (c1.const_mul B)
    simp only [mul_zero, add_zero] at this
    refine this.congr fun x => ?_
    simp only [freeMix, ha, hθ]; ring
  have db : Tendsto (fun x => freeMix' l A B x - b x) atTop (𝓝 0) := by
    have := (s2.const_mul A).add (c2.const_mul B)
    simp only [mul_zero, add_zero] at this
    refine this.congr fun x => ?_
    simp only [freeMix', hb, hθ]; ring
  have ba : ∀ x, |a x| ≤ |A| + |B| := fun x => by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
      (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
  have bb : ∀ x, |b x| ≤ |A| + |B| := fun x => by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
      (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
  -- something small times something bounded is small
  have sm : ∀ {f g : ℝ → ℝ}, Tendsto f atTop (𝓝 0) → (∀ x, |g x| ≤ |A| + |B|) →
      Tendsto (fun x => f x * g x) atTop (𝓝 0) := fun {f g} hf hg => by
    refine squeeze_zero_norm (a := fun x => |f x| * (|A| + |B|)) (fun x => ?_) ?_
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hg x) (abs_nonneg _)
    · simpa using hf.abs.mul_const (|A| + |B|)
  have hinv : Tendsto (fun x : ℝ => (l : ℝ) * (l + 1) / x ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  have g2 : Tendsto (fun x => freeMix l A B x ^ 2 - a x ^ 2) atTop (𝓝 0) := by
    have := (da.pow 2).add ((sm da ba).const_mul 2)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at this
    refine this.congr fun x => ?_
    ring
  have g3 : Tendsto (fun x => freeMix' l A B x ^ 2 - b x ^ 2) atTop (𝓝 0) := by
    have := (db.pow 2).add ((sm db bb).const_mul 2)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at this
    refine this.congr fun x => ?_
    ring
  have g4 : Tendsto (fun x => (l : ℝ) * (l + 1) / x ^ 2 * freeMix l A B x ^ 2) atTop (𝓝 0) := by
    have := (hinv.mul g2).add ((sm (sm hinv ba) ba))
    simp only [mul_zero, add_zero] at this
    refine this.congr fun x => ?_
    ring
  have h := ((g2.add g3).sub g4).add_const (A ^ 2 + B ^ 2)
  simp only [add_zero, sub_zero, zero_add] at h
  refine h.congr fun x => ?_
  have e : a x ^ 2 + b x ^ 2 = A ^ 2 + B ^ 2 := by
    simp only [ha, hb]
    linear_combination (A ^ 2 + B ^ 2) * Real.sin_sq_add_cos_sq (θ x)
  rw [freeEnergy, ← e]
  ring

/-- **`g'² + (1 - λ/x²) g² ≤ A² + B²`** at every `x > 0`. -/
theorem energy_le (hx : 0 < x) :
    freeMix' l A B x ^ 2 + (1 - l * (l + 1) / x ^ 2) * freeMix l A B x ^ 2 ≤ A ^ 2 + B ^ 2 := by
  refine ge_of_tendsto (tendsto_freeEnergy (l := l) (A := A) (B := B)) ?_
  filter_upwards [eventually_ge_atTop x] with y hy
  exact monotoneOn_freeEnergy hx (hx.trans_le hy) hy

/-! ## B. Beyond the turning point -/

/-- Beyond the turning point the slope is bounded. -/
lemma abs_slope_le (hx : 0 < x) (h : l * (l + 1) ≤ x ^ 2) :
    |freeMix' l A B x| ≤ Real.sqrt (A ^ 2 + B ^ 2) := by
  refine Real.abs_le_sqrt ?_
  have h1 := energy_le (l := l) (A := A) (B := B) hx
  have h2 : 0 ≤ 1 - (l : ℝ) * (l + 1) / x ^ 2 := by
    rw [sub_nonneg, div_le_one (by positivity)]; exact h
  nlinarith [mul_nonneg h2 (sq_nonneg (freeMix l A B x))]

/-- At a distance of one beyond the turning point, and further out. -/
lemma sq_le_beyond {s : ℝ} (hs : 0 ≤ s) (hl : s ^ 2 = l * (l + 1)) (hx : s + 1 ≤ x) :
    freeMix l A B x ^ 2 ≤ (s + 2) / 2 * (A ^ 2 + B ^ 2) := by
  have hx0 : 0 < x := by linarith
  have h1 := energy_le (l := l) (A := A) (B := B) hx0
  rw [← hl] at h1
  have h2 : 2 ≤ (s + 2) * (1 - s ^ 2 / x ^ 2) := by
    have h3 : s ^ 2 / x ^ 2 ≤ s ^ 2 / (s + 1) ^ 2 := by gcongr
    have h4 : 2 ≤ (s + 2) * (1 - s ^ 2 / (s + 1) ^ 2) := by
      have e : (s + 2) * (1 - s ^ 2 / (s + 1) ^ 2) = (s + 2) * (2 * s + 1) / (s + 1) ^ 2 := by
        field_simp
        ring
      rw [e, le_div_iff₀ (by positivity)]
      nlinarith
    nlinarith
  have h5 := sq_nonneg (freeMix' l A B x)
  have h6 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (freeMix l A B x))
  have h7 : 0 ≤ s + 2 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h1 h7, mul_nonneg h7 h5]

/-- From the turning point on, `g² ≤ (s + 4)(A² + B²)` with `s² = λ`. -/
lemma sq_le_from_turning {s : ℝ} (hs : 0 < s) (hl : s ^ 2 = l * (l + 1)) (hx : s ≤ x) :
    freeMix l A B x ^ 2 ≤ (s + 4) * (A ^ 2 + B ^ 2) := by
  have hN : 0 ≤ A ^ 2 + B ^ 2 := by positivity
  rcases le_total (s + 1) x with h | h
  · refine (sq_le_beyond hs.le hl h).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) hN
  · set N := Real.sqrt (A ^ 2 + B ^ 2) with hNdef
    have hN2 : N ^ 2 = A ^ 2 + B ^ 2 := Real.sq_sqrt hN
    have h1 : ‖freeMix l A B (s + 1) - freeMix l A B x‖ ≤ N * (s + 1 - x) := by
      refine norm_image_sub_le_of_norm_deriv_le_segment' (f' := freeMix' l A B) (fun y hy => ?_)
        (fun y hy => ?_) (s + 1) (right_mem_Icc.2 h)
      · exact (hasDerivAt_freeMix (hs.trans_le (hx.trans hy.1)).ne').hasDerivWithinAt
      · have hy0 : s ≤ y := hx.trans hy.1
        refine abs_slope_le (hs.trans_le hy0) ?_
        rw [← hl]; gcongr
    have h2 := sq_le_beyond (A := A) (B := B) hs.le hl le_rfl
    set g := freeMix l A B x
    set g1 := freeMix l A B (s + 1)
    have hN0 : 0 ≤ N := Real.sqrt_nonneg _
    have h3 : (g1 - g) ^ 2 ≤ N ^ 2 := by
      rw [← sq_abs (g1 - g)]
      refine pow_le_pow_left₀ (abs_nonneg _) (h1.trans ?_) 2
      exact mul_le_of_le_one_right hN0 (by linarith)
    rw [← hN2] at h2 ⊢
    nlinarith [sq_nonneg (g1 + (g1 - g))]

/-! ## C. Before the turning point -/

/-- A wave with `g'' = w g`, `w ≥ κ² ≥ 0`, that starts with `g, g' ≥ 0` stays above
`g(x) cosh(κ(y - x))`. -/
lemma cosh_mul_le {g g' w : ℝ → ℝ} {κ a b : ℝ}
    (h1 : ∀ y ∈ Icc a b, HasDerivAt g (g' y) y) (h2 : ∀ y ∈ Icc a b, HasDerivAt g' (w y * g y) y)
    (hw : ∀ y ∈ Icc a b, κ ^ 2 ≤ w y) (g0 : 0 < g a) (g0' : 0 ≤ g' a) :
    ∀ y ∈ Icc a b, g a * Real.cosh (κ * (y - a)) ≤ g y := by
  have hc : ∀ y : ℝ, HasDerivAt (fun y => Real.cosh (κ * (y - a)))
      (κ * Real.sinh (κ * (y - a))) y := fun y => by
    refine ((((hasDerivAt_id y).sub_const a).const_mul κ).cosh).congr_deriv ?_
    simp only [id]; ring
  have hs : ∀ y : ℝ, HasDerivAt (fun y => Real.sinh (κ * (y - a)))
      (κ * Real.cosh (κ * (y - a))) y := fun y => by
    refine ((((hasDerivAt_id y).sub_const a).const_mul κ).sinh).congr_deriv ?_
    simp only [id]; ring
  -- the wave stays positive
  have hpos : ∀ y ∈ Icc a b, 0 < g y := by
    by_contra hcon
    push Not at hcon
    obtain ⟨r, hr, h0⟩ := hcon
    have hcont : ContinuousOn g (Icc a r) := fun z hz =>
      (h1 z ⟨hz.1, hz.2.trans hr.2⟩).continuousAt.continuousWithinAt
    have hK : IsCompact (Icc a r ∩ g ⁻¹' Iic 0) := isCompact_Icc.of_isClosed_subset
      (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
    obtain ⟨z, ⟨hz, hz0⟩, hmin⟩ := hK.exists_isLeast ⟨r, right_mem_Icc.2 hr.1, h0⟩
    have hz0 : g z ≤ 0 := hz0
    have hzb : z ≤ b := hz.2.trans hr.2
    have hin : ∀ y ∈ Ico a z, 0 < g y := fun y hy => by
      by_contra hneg
      exact absurd (hmin ⟨⟨hy.1, hy.2.le.trans hz.2⟩, not_lt.1 hneg⟩) (not_le.2 hy.2)
    have m1 : MonotoneOn g' (Icc a z) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc a z)
        (fun y hy => (h2 y ⟨hy.1, hy.2.trans hzb⟩).continuousAt.continuousWithinAt)
        (fun y hy => (h2 y ⟨(interior_subset hy).1,
          (interior_subset hy).2.trans hzb⟩).differentiableAt.differentiableWithinAt) fun y hy => ?_
      rw [interior_Icc] at hy
      have hy' : y ∈ Icc a b := ⟨hy.1.le, hy.2.le.trans hzb⟩
      rw [(h2 y hy').deriv]
      exact mul_nonneg ((sq_nonneg κ).trans (hw y hy')) (hin y ⟨hy.1.le, hy.2⟩).le
    have m2 : MonotoneOn g (Icc a z) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc a z)
        (fun y hy => (h1 y ⟨hy.1, hy.2.trans hzb⟩).continuousAt.continuousWithinAt)
        (fun y hy => (h1 y ⟨(interior_subset hy).1,
          (interior_subset hy).2.trans hzb⟩).differentiableAt.differentiableWithinAt) fun y hy => ?_
      have hy := interior_subset hy
      rw [(h1 y ⟨hy.1, hy.2.trans hzb⟩).deriv]
      exact g0'.trans (m1 (left_mem_Icc.2 hz.1) hy hy.1)
    linarith [m2 (left_mem_Icc.2 hz.1) (right_mem_Icc.2 hz.1) hz.1]
  -- `g' cosh - κ g sinh` grows from `g'(a) ≥ 0`
  have m1 : MonotoneOn (fun y => g' y * Real.cosh (κ * (y - a)) -
      g y * (κ * Real.sinh (κ * (y - a)))) (Icc a b) := by
    have hd : ∀ y ∈ Icc a b, HasDerivAt (fun y => g' y * Real.cosh (κ * (y - a)) -
        g y * (κ * Real.sinh (κ * (y - a))))
        ((w y - κ ^ 2) * g y * Real.cosh (κ * (y - a))) y := fun y hy =>
      (((h2 y hy).mul (hc y)).sub ((h1 y hy).mul ((hs y).const_mul κ))).congr_deriv (by ring)
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt)
      fun y hy => ?_
    have hy := interior_subset hy
    rw [(hd y hy).deriv]
    exact mul_nonneg (mul_nonneg (sub_nonneg.2 (hw y hy)) (hpos y hy).le) (Real.cosh_pos _).le
  have m2 : MonotoneOn (fun y => g y / Real.cosh (κ * (y - a))) (Icc a b) := by
    have hd : ∀ y ∈ Icc a b, HasDerivAt (fun y => g y / Real.cosh (κ * (y - a)))
        ((g' y * Real.cosh (κ * (y - a)) - g y * (κ * Real.sinh (κ * (y - a)))) /
          Real.cosh (κ * (y - a)) ^ 2) y := fun y hy =>
      (h1 y hy).div (hc y) (Real.cosh_pos _).ne'
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt)
      fun y hy => ?_
    have hy := interior_subset hy
    rw [(hd y hy).deriv]
    have h3 := m1 (left_mem_Icc.2 (hy.1.trans hy.2)) hy hy.1
    simp only [sub_self, mul_zero, Real.cosh_zero, Real.sinh_zero, mul_one, sub_zero] at h3
    exact div_nonneg (g0'.trans h3) (sq_nonneg _)
  intro y hy
  have h3 := m2 (left_mem_Icc.2 (hy.1.trans hy.2)) hy hy.1
  simp only [sub_self, mul_zero, Real.cosh_zero, div_one] at h3
  exact (le_div_iff₀ (Real.cosh_pos _)).1 h3

/-- A wave that grows before the turning point is not larger than later, up to the turning
point. -/
lemma sq_mul_cosh_le {s κ : ℝ} (hl : s ^ 2 = l * (l + 1)) (hx : 0 < x) (hxy : x ≤ y)
    (hw : κ ^ 2 ≤ s ^ 2 / y ^ 2 - 1) (hg : 0 ≤ freeMix l A B x * freeMix' l A B x) :
    (freeMix l A B x * Real.cosh (κ * (y - x))) ^ 2 ≤ freeMix l A B y ^ 2 := by
  -- it is enough to look at a positive wave
  have key : ∀ A B : ℝ, 0 < freeMix l A B x → 0 ≤ freeMix' l A B x →
      (freeMix l A B x * Real.cosh (κ * (y - x))) ^ 2 ≤ freeMix l A B y ^ 2 := by
    intro A B h0 h1
    have h := cosh_mul_le (g := freeMix l A B) (g' := freeMix' l A B)
      (w := fun y => l * (l + 1) / y ^ 2 - 1) (a := x) (b := y)
      (fun z hz => hasDerivAt_freeMix (hx.trans_le hz.1).ne')
      (fun z hz => hasDerivAt_freeMix' (hx.trans_le hz.1).ne') (fun z hz => hw.trans ?_) h0 h1 y
      (right_mem_Icc.2 hxy)
    · exact pow_le_pow_left₀ (mul_nonneg h0.le (Real.cosh_pos _).le) h 2
    · have hz0 : 0 < z := hx.trans_le hz.1
      rw [← hl]
      have : s ^ 2 / y ^ 2 ≤ s ^ 2 / z ^ 2 := by
        have := hz.2
        gcongr
      linarith
  rcases lt_trichotomy (freeMix l A B x) 0 with h | h | h
  · have h1 := key (-A) (-B) (by rw [freeMix_neg]; linarith)
      (by rw [freeMix'_neg]; nlinarith)
    rw [freeMix_neg, freeMix_neg, neg_mul, neg_sq, neg_sq] at h1
    exact h1
  · rw [h, zero_mul, zero_pow two_ne_zero]; positivity
  · exact key A B h (by nlinarith)

/-- **`g² ≤ 4√λ (A² + B²)`** beyond the turning point, and before it where the wave grows. -/
theorem sq_le_turning {s : ℝ} (hl0 : 1 ≤ l) (hs : 0 < s) (hl : s ^ 2 = l * (l + 1)) (hx : 0 < x)
    (hg : s ≤ x ∨ 0 ≤ freeMix l A B x * freeMix' l A B x) :
    freeMix l A B x ^ 2 ≤ 4 * s * (A ^ 2 + B ^ 2) := by
  have hN : 0 ≤ A ^ 2 + B ^ 2 := by positivity
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl0
  have hs4 : s + 4 ≤ 4 * s := by nlinarith
  have h1 : ∀ z, s ≤ z → freeMix l A B z ^ 2 ≤ 4 * s * (A ^ 2 + B ^ 2) := fun z hz =>
    (sq_le_from_turning hs hl hz).trans (mul_le_mul_of_nonneg_right hs4 hN)
  rcases le_total s x with h | h
  · exact h1 x h
  · rcases hg with hg | hg
    · exact h1 x hg
    · have h2 := sq_mul_cosh_le (κ := 0) (y := s) hl hx h
        (by rw [div_self (by positivity)]; norm_num) hg
      rw [zero_mul, Real.cosh_zero, mul_one] at h2
      exact h2.trans (h1 s le_rfl)

/-- `cosh z ≥ (9/10) z²`. -/
lemma nine_tenths_sq_le_cosh (z : ℝ) : 9 / 10 * z ^ 2 ≤ Real.cosh z := by
  have h := sum_le_hasSum (Finset.range 3) (fun n _ => div_nonneg (by rw [pow_mul]; positivity)
    (Nat.cast_nonneg _)) (Real.hasSum_cosh z)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num [Nat.factorial] at h
  nlinarith [sq_nonneg (z ^ 2 - 24 / 5)]

/-- **One bound for all angular momenta**: `g² ≤ 320 x⁴/λ^{3/2} (A² + B²)` for `x ≥ 1`, beyond the
turning point or where the wave grows. -/
theorem sq_le_envelope {s : ℝ} (hl0 : 1 ≤ l) (hs : 0 < s) (hl : s ^ 2 = l * (l + 1)) (hx : 1 ≤ x)
    (hg : s ≤ x ∨ 0 ≤ freeMix l A B x * freeMix' l A B x) :
    freeMix l A B x ^ 2 ≤ 320 * x ^ 4 / s ^ 3 * (A ^ 2 + B ^ 2) := by
  have hx0 : 0 < x := by linarith
  have hN : 0 ≤ A ^ 2 + B ^ 2 := by positivity
  rcases le_total (s ^ 2) (8 * x ^ 2) with h | h
  · refine (sq_le_turning hl0 hs hl hx0 hg).trans (mul_le_mul_of_nonneg_right ?_ hN)
    rw [le_div_iff₀ (by positivity)]
    have := pow_le_pow_left₀ (sq_nonneg s) h 2
    nlinarith
  · have hsx : 2 * x ≤ s := by nlinarith
    have hg' : 0 ≤ freeMix l A B x * freeMix' l A B x := hg.resolve_left (by linarith)
    -- from `x` to `2x` the wave grows by `cosh (s/√8)`
    set κ := s / (Real.sqrt 8 * x) with hκ
    have h8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
    have h80 : 0 < Real.sqrt 8 := Real.sqrt_pos.2 (by norm_num)
    have hκ2 : κ ^ 2 = s ^ 2 / (8 * x ^ 2) := by rw [hκ, div_pow, mul_pow, h8]
    have h1 := sq_mul_cosh_le (A := A) (B := B) (y := 2 * x) hl (κ := κ) hx0
      (by linarith) (by
        rw [hκ2]
        have h2 : 1 ≤ s ^ 2 / (8 * x ^ 2) := by rw [le_div_iff₀ (by positivity)]; linarith
        have h3 : s ^ 2 / (2 * x) ^ 2 = 2 * (s ^ 2 / (8 * x ^ 2)) := by field_simp; ring
        rw [h3]; linarith) hg'
    have h2 : freeMix l A B (2 * x) ^ 2 ≤ 4 * s * (A ^ 2 + B ^ 2) := by
      -- the wave grows all the way to the turning point
      have h4 : 0 ≤ freeMix l A B (2 * x) * freeMix' l A B (2 * x) := by
        have hd : ∀ z ∈ Icc x (2 * x), HasDerivAt (fun z => freeMix l A B z * freeMix' l A B z)
            (freeMix' l A B z ^ 2 + (l * (l + 1) / z ^ 2 - 1) * freeMix l A B z ^ 2) z :=
          fun z hz => ((hasDerivAt_freeMix (hx0.trans_le hz.1).ne').mul
            (hasDerivAt_freeMix' (hx0.trans_le hz.1).ne')).congr_deriv (by ring)
        have hm : MonotoneOn (fun z => freeMix l A B z * freeMix' l A B z) (Icc x (2 * x)) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
            (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
            (fun z hz => (hd z (interior_subset hz)).differentiableAt.differentiableWithinAt)
            fun z hz => ?_
          have hz := interior_subset hz
          have hz0 : 0 < z := hx0.trans_le hz.1
          rw [(hd z hz).deriv]
          have : 0 ≤ (l : ℝ) * (l + 1) / z ^ 2 - 1 := by
            rw [sub_nonneg, le_div_iff₀ (by positivity), ← hl, one_mul]
            exact pow_le_pow_left₀ hz0.le (hz.2.trans hsx) 2
          positivity
        exact hg'.trans (hm (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
          (by linarith))
      exact sq_le_turning hl0 hs hl (by linarith) (Or.inr h4)
    rw [show κ * (2 * x - x) = s / Real.sqrt 8 by rw [hκ]; field_simp; ring] at h1
    have h3 := nine_tenths_sq_le_cosh (s / Real.sqrt 8)
    rw [div_pow, h8] at h3
    set c := Real.cosh (s / Real.sqrt 8)
    have h4 : 81 / 6400 * s ^ 4 ≤ c ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h3 2
      refine le_trans (le_of_eq ?_) this
      ring
    have h5 : freeMix l A B x ^ 2 * (81 / 6400 * s ^ 4) ≤ 4 * s * (A ^ 2 + B ^ 2) := by
      refine le_trans ?_ (h1.trans h2)
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
    have h6 : freeMix l A B x ^ 2 ≤ 320 / s ^ 3 * (A ^ 2 + B ^ 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have h7 : freeMix l A B x ^ 2 * (81 / 6400 * s ^ 3) ≤ 4 * (A ^ 2 + B ^ 2) := by
        refine le_of_mul_le_mul_right ?_ hs
        calc _ = freeMix l A B x ^ 2 * (81 / 6400 * s ^ 4) := by ring
          _ ≤ _ := h5
          _ = _ := by ring
      nlinarith
    refine h6.trans (mul_le_mul_of_nonneg_right ?_ hN)
    have : 1 ≤ x ^ 4 := one_le_pow₀ hx
    gcongr
    linarith

/-! ## D. Close to the axis -/

/-- **For `x ≤ 1`** a wave with `x g' ≥ g > 0` (or `g = 0`) is nearly all `ŝ_l`, so
`g² ≤ (25/4) x^{2l+2}/((2l+1)!!)² (A² + B²)`; here for `l + 1` in place of `l`. -/
theorem sq_le_near (l : ℕ) (hx : 0 < x) (hx1 : x ≤ 1)
    (hg : freeMix (l + 1) A B x ^ 2 ≤
      freeMix (l + 1) A B x * (x * freeMix' (l + 1) A B x)) :
    freeMix (l + 1) A B x ^ 2 ≤
      25 / 4 * x ^ (2 * l + 4) / ((2 * l + 3)‼ : ℕ) ^ 2 * (A ^ 2 + B ^ 2) := by
  have hN : 0 ≤ A ^ 2 + B ^ 2 := by positivity
  have hf1 : (0 : ℝ) < ((2 * l + 1)‼ : ℕ) := by exact_mod_cast Nat.doubleFactorial_pos _
  have hf3 : (0 : ℝ) < ((2 * l + 3)‼ : ℕ) := by exact_mod_cast Nat.doubleFactorial_pos _
  have hw := freeS_mul_freeC'_sub (l + 1) hx.ne'
  -- the part of `ĉ` is small
  have hB : |B| ≤ x ^ (2 * l + 3) / (((2 * l + 3)‼ : ℕ) * ((2 * l + 1)‼ : ℕ)) * |A| := by
    by_cases h0 : freeMix (l + 1) A B x ≠ 0 ∨ x * freeMix' (l + 1) A B x ≠ 0
    · have h1 := (free_match_le hx hx1 l hg h0).2
      have e1 : freeMix (l + 1) A B x * (x * freeS' (l + 1) x) -
          x * freeMix' (l + 1) A B x * freeS (l + 1) x = x * B := by
        rw [freeMix, freeMix']; linear_combination (-(x * B)) * hw
      have e2 : x * freeMix' (l + 1) A B x * freeC (l + 1) x -
          freeMix (l + 1) A B x * (x * freeC' (l + 1) x) = x * A := by
        rw [freeMix, freeMix']; linear_combination (-(x * A)) * hw
      rw [e1, e2, abs_mul, abs_mul, abs_of_pos hx, mul_left_comm] at h1
      exact le_of_mul_le_mul_left h1 hx
    · push Not at h0
      have h2 : freeMix' (l + 1) A B x = 0 := (mul_eq_zero.1 h0.2).resolve_left hx.ne'
      have e1 : B = 0 := by
        have : freeMix (l + 1) A B x * freeS' (l + 1) x -
            freeMix' (l + 1) A B x * freeS (l + 1) x = B := by
          rw [freeMix, freeMix']; linear_combination (-B) * hw
        rw [← this, h0.1, h2]; ring
      rw [e1, abs_zero]; positivity
  have hS0 := freeS_nonneg hx hx1 (l + 1)
  have hS := freeS_le hx hx1 (l + 1)
  rw [show 2 * (l + 1) + 1 = 2 * l + 3 by ring] at hS
  obtain ⟨hC0, hC1, -, -⟩ := besC_bounds l x ⟨hx.le, hx1⟩
  have hC : |freeC (l + 1) x| ≤ 3 / 2 * ((2 * l + 1)‼ : ℕ) / x ^ (l + 1) := by
    rw [freeC, abs_div, abs_of_pos (pow_pos hx _), abs_of_nonneg (hf1.le.trans hC0)]
    gcongr
  have h1 : |freeMix (l + 1) A B x| ≤ 5 / 2 * (x ^ (l + 2) / ((2 * l + 3)‼ : ℕ)) * |A| := by
    rw [freeMix]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hS0]
    have h2 := mul_le_mul_of_nonneg_left hS (abs_nonneg A)
    have h3 := mul_le_mul hB hC (abs_nonneg _) (by positivity)
    have e : x ^ (2 * l + 3) / (((2 * l + 3)‼ : ℕ) * ((2 * l + 1)‼ : ℕ)) * |A| *
        (3 / 2 * ((2 * l + 1)‼ : ℕ) / x ^ (l + 1)) =
        3 / 2 * (x ^ (l + 2) / ((2 * l + 3)‼ : ℕ)) * |A| := by
      rw [show 2 * l + 3 = l + 1 + (l + 2) by ring, pow_add x (l + 1) (l + 2)]
      field_simp
    rw [e] at h3
    linarith
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs, mul_pow, sq_abs] at h2
  refine h2.trans ?_
  have h3 : (5 / 2 * (x ^ (l + 2) / ((2 * l + 3)‼ : ℕ))) ^ 2 =
      25 / 4 * x ^ (2 * l + 4) / ((2 * l + 3)‼ : ℕ) ^ 2 := by
    rw [show 2 * l + 4 = (l + 2) * 2 by ring, pow_mul]
    field_simp
    ring
  rw [h3]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith [sq_nonneg B]

end PhyslibColdAtoms.Scattering
