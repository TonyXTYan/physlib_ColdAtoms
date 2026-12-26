/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.SettlingRate

/-!
# Functions with two bounded slopes

## Overview

A function of the wave number changes over some length. If `b` bounds it at one point and `bL`, `bL²` bound its two slopes
there, the same holds for sums, products and inverses of such functions, with other numbers `b` and the same `L`.

## Key results

* `SlopesLe` : the bounds `b`, `bL` and `bL²`.
* `SlopesLe.bilin`, `SlopesLe.add`, `SlopesLe.inv` : products, sums and inverses.
-/

namespace PhyslibColdAtoms.Scattering

open Set Filter
open scoped Topology

variable {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {k₀ b c L : ℝ}

/-- **Two bounded slopes at a point**: `b`, `bL` and `bL²` bound the function and its two slopes. -/
structure SlopesLe (f : ℝ → F) (k₀ b L : ℝ) : Prop where
  smooth : ContDiffAt ℝ 2 f k₀
  size : ‖f k₀‖ ≤ b
  slope : ‖deriv f k₀‖ ≤ b * L
  slope₂ : ‖deriv (deriv f) k₀‖ ≤ b * L ^ 2

lemma eventually_hasDerivAt {f : ℝ → F} (hf : ContDiffAt ℝ 2 f k₀) :
    (∀ᶠ k in 𝓝 k₀, HasDerivAt f (deriv f k) k) ∧ HasDerivAt (deriv f) (deriv (deriv f) k₀) k₀ := by
  refine ⟨(hf.eventually (by simp)).mono fun k hk => (hk.differentiableAt (by simp)).hasDerivAt, ?_⟩
  have h1 : ContDiffAt ℝ 1 (fun k => fderiv ℝ f k 1) k₀ := (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have h2 : deriv f = fun k => fderiv ℝ f k 1 := funext fun k => fderiv_apply_one_eq_deriv.symm
  rw [← h2] at h1
  exact (h1.differentiableAt (by simp)).hasDerivAt

/-- The two slopes from any formula for them. -/
lemma deriv_eq_of_eventually {f g : ℝ → F} {h : F} (h1 : ∀ᶠ k in 𝓝 k₀, HasDerivAt f (g k) k) (h2 : HasDerivAt g h k₀) :
    deriv f k₀ = g k₀ ∧ deriv (deriv f) k₀ = h := by
  have e : deriv f =ᶠ[𝓝 k₀] g := h1.mono fun k hk => hk.deriv
  exact ⟨e.eq_of_nhds, by rw [e.deriv_eq, h2.deriv]⟩

namespace SlopesLe

variable {f f' : ℝ → F} {g : ℝ → G}

lemma nonneg (hf : SlopesLe f k₀ b L) : 0 ≤ b := (norm_nonneg _).trans hf.size

lemma congr (hf : SlopesLe f k₀ b L) (h : f' =ᶠ[𝓝 k₀] f) : SlopesLe f' k₀ b L where
  smooth := hf.smooth.congr_of_eventuallyEq h
  size := by rw [h.eq_of_nhds]; exact hf.size
  slope := by rw [h.deriv_eq]; exact hf.slope
  slope₂ := by rw [h.deriv.deriv_eq]; exact hf.slope₂

lemma mono (hf : SlopesLe f k₀ b L) (hL : 0 ≤ L) {b' : ℝ} (h : b ≤ b') : SlopesLe f k₀ b' L where
  smooth := hf.smooth
  size := hf.size.trans h
  slope := hf.slope.trans (by gcongr)
  slope₂ := hf.slope₂.trans (by gcongr)

lemma mono_scale (hf : SlopesLe f k₀ b L) (hL : 0 ≤ L) {L' : ℝ} (h : L ≤ L') : SlopesLe f k₀ b L' where
  smooth := hf.smooth
  size := hf.size
  slope := hf.slope.trans (mul_le_mul_of_nonneg_left h hf.nonneg)
  slope₂ := hf.slope₂.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL h 2) hf.nonneg)

lemma const (x : F) (k₀ : ℝ) (hL : 0 ≤ L) : SlopesLe (fun _ => x) k₀ ‖x‖ L where
  smooth := contDiffAt_const
  size := le_rfl
  slope := by rw [deriv_const, norm_zero]; positivity
  slope₂ := by simp only [deriv_const', norm_zero]; positivity

/-- From a formula for the slopes. -/
lemma of_hasDerivAt {h : ℝ → F} {h' : F} (hf : ContDiffAt ℝ 2 f k₀) (h1 : ∀ᶠ k in 𝓝 k₀, HasDerivAt f (h k) k) (h2 : HasDerivAt h h' k₀)
    (b0 : ‖f k₀‖ ≤ b) (b1 : ‖h k₀‖ ≤ b * L) (b2 : ‖h'‖ ≤ b * L ^ 2) : SlopesLe f k₀ b L := by
  obtain ⟨e1, e2⟩ := deriv_eq_of_eventually h1 h2
  exact ⟨hf, b0, by rwa [e1], by rwa [e2]⟩

lemma add (hf : SlopesLe f k₀ b L) (hg : SlopesLe f' k₀ c L) : SlopesLe (fun k => f k + f' k) k₀ (b + c) L := by
  obtain ⟨f1, f2⟩ := eventually_hasDerivAt hf.smooth
  obtain ⟨g1, g2⟩ := eventually_hasDerivAt hg.smooth
  refine of_hasDerivAt (hf.smooth.add hg.smooth) ((f1.and g1).mono fun k hk => hk.1.add hk.2) (f2.add g2)
    ((norm_add_le _ _).trans (add_le_add hf.size hg.size)) ?_ ?_
  · rw [add_mul]; exact (norm_add_le _ _).trans (add_le_add hf.slope hg.slope)
  · rw [add_mul]; exact (norm_add_le _ _).trans (add_le_add hf.slope₂ hg.slope₂)

/-- Bounds for `B(f, g)` and its slopes, for a bilinear map. -/
lemma bilin_formula (B : F →L[ℝ] G →L[ℝ] H) (hf : ContDiffAt ℝ 2 f k₀) (hg : ContDiffAt ℝ 2 g k₀) :
    deriv (fun k => B (f k) (g k)) k₀ = B (deriv f k₀) (g k₀) + B (f k₀) (deriv g k₀) ∧
    deriv (deriv fun k => B (f k) (g k)) k₀ = B (deriv (deriv f) k₀) (g k₀) + B (deriv f k₀) (deriv g k₀) +
      (B (deriv f k₀) (deriv g k₀) + B (f k₀) (deriv (deriv g) k₀)) := by
  obtain ⟨f1, f2⟩ := eventually_hasDerivAt hf
  obtain ⟨g1, g2⟩ := eventually_hasDerivAt hg
  have pr : ∀ {u : ℝ → F} {v : ℝ → G} {u' : F} {v' : G} {k : ℝ}, HasDerivAt u u' k → HasDerivAt v v' k →
      HasDerivAt (fun k => B (u k) (v k)) (B u' (v k) + B (u k) v') k := fun hu hv =>
    (B.hasFDerivAt.comp_hasDerivAt _ hu).clm_apply hv
  exact deriv_eq_of_eventually ((f1.and g1).mono fun k hk => pr hk.1 hk.2) ((pr f2 g1.self_of_nhds).add (pr f1.self_of_nhds g2))

lemma contDiffAt_bilin (B : F →L[ℝ] G →L[ℝ] H) (hf : ContDiffAt ℝ 2 f k₀) (hg : ContDiffAt ℝ 2 g k₀) :
    ContDiffAt ℝ 2 (fun k => B (f k) (g k)) k₀ := (B.contDiff.contDiffAt.comp k₀ hf).clm_apply hg

/-- **Products.** -/
lemma bilin (B : F →L[ℝ] G →L[ℝ] H) (hB : ∀ x y, ‖B x y‖ ≤ ‖x‖ * ‖y‖) (hL : 0 ≤ L) (hf : SlopesLe f k₀ b L) (hg : SlopesLe g k₀ c L) :
    SlopesLe (fun k => B (f k) (g k)) k₀ (4 * (b * c)) L := by
  obtain ⟨e1, e2⟩ := bilin_formula B hf.smooth hg.smooth
  have hb := hf.nonneg
  have hc := hg.nonneg
  have t : ∀ {x : F} {y : G} {p q : ℝ}, ‖x‖ ≤ p → ‖y‖ ≤ q → ‖B x y‖ ≤ p * q := fun {x y p q} h1 h2 =>
    (hB x y).trans (mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1))
  have hbc : 0 ≤ b * c := mul_nonneg hb hc
  refine ⟨contDiffAt_bilin B hf.smooth hg.smooth, (t hf.size hg.size).trans (by linarith), ?_, ?_⟩
  · rw [e1]
    refine (norm_add_le _ _).trans ((add_le_add (t hf.slope hg.size) (t hf.size hg.slope)).trans ?_)
    nlinarith [mul_nonneg hbc hL]
  · rw [e2]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add (t hf.slope₂ hg.size) (t hf.slope hg.slope)))
      ((norm_add_le _ _).trans (add_le_add (t hf.slope hg.slope) (t hf.size hg.slope₂)))).trans (le_of_eq ?_))
    ring

lemma smul {f : ℝ → ℝ} (hL : 0 ≤ L) (hf : SlopesLe f k₀ b L) (hg : SlopesLe g k₀ c L) :
    SlopesLe (fun k => f k • g k) k₀ (4 * (b * c)) L :=
  bilin (ContinuousLinearMap.lsmul ℝ ℝ) (fun x y => (norm_smul_le x y)) hL hf hg

lemma mul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {f g : ℝ → A} (hL : 0 ≤ L) (hf : SlopesLe f k₀ b L)
    (hg : SlopesLe g k₀ c L) : SlopesLe (fun k => f k * g k) k₀ (4 * (b * c)) L :=
  bilin (ContinuousLinearMap.mul ℝ A) (fun x y => norm_mul_le x y) hL hf hg

/-- Through a linear map. -/
lemma clm (T : F →L[ℝ] G) {C : ℝ} (hC : 0 ≤ C) (hT : ∀ x, ‖T x‖ ≤ C * ‖x‖) (hf : SlopesLe f k₀ b L) :
    SlopesLe (fun k => T (f k)) k₀ (C * b) L := by
  obtain ⟨f1, f2⟩ := eventually_hasDerivAt hf.smooth
  refine of_hasDerivAt (T.contDiff.contDiffAt.comp k₀ hf.smooth) (f1.mono fun k hk => T.hasFDerivAt.comp_hasDerivAt k hk)
    (T.hasFDerivAt.comp_hasDerivAt k₀ f2) ((hT _).trans (by gcongr; exact hf.size)) ?_ ?_
  · rw [mul_assoc]; exact (hT _).trans (by gcongr; exact hf.slope)
  · rw [mul_assoc]; exact (hT _).trans (by gcongr; exact hf.slope₂)

/-- **Inverses.** -/
lemma inv {f : ℝ → ℂ} (hL : 0 ≤ L) (hf : SlopesLe f k₀ b L) (h2 : 1 / 2 ≤ ‖f k₀‖) :
    SlopesLe (fun k => (f k)⁻¹) k₀ (2 + 4 * b + 16 * b ^ 2) L := by
  have hb := hf.nonneg
  have h0 : f k₀ ≠ 0 := norm_pos_iff.1 (by linarith)
  obtain ⟨f1, f2⟩ := eventually_hasDerivAt hf.smooth
  have hne : ∀ᶠ k in 𝓝 k₀, f k ≠ 0 := hf.smooth.continuousAt.eventually_ne h0
  have i0 : ‖(f k₀)⁻¹‖ ≤ 2 := by
    rw [norm_inv]; exact (inv_anti₀ (by norm_num) h2).trans (by norm_num)
  have d1 : ∀ᶠ k in 𝓝 k₀, HasDerivAt (fun k => (f k)⁻¹) (-(deriv f k * ((f k)⁻¹ * (f k)⁻¹))) k := by
    filter_upwards [f1, hne] with k h1 h2
    convert h1.inv h2 using 1
    field_simp
  have d2 := (f2.mul (d1.self_of_nhds.mul d1.self_of_nhds)).neg
  have hsm : ContDiffAt ℝ 2 (fun k => (f k)⁻¹) k₀ := hf.smooth.inv h0
  have q0 : ‖(f k₀)⁻¹ * (f k₀)⁻¹‖ ≤ 4 := by
    rw [norm_mul]; nlinarith [norm_nonneg (f k₀)⁻¹]
  have q1 : ‖-(deriv f k₀ * ((f k₀)⁻¹ * (f k₀)⁻¹))‖ ≤ 4 * (b * L) := by
    rw [norm_neg, norm_mul]
    calc _ ≤ b * L * 4 := mul_le_mul hf.slope q0 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  refine of_hasDerivAt hsm d1 d2 (i0.trans (by nlinarith)) (q1.trans ?_) ?_
  · nlinarith [mul_nonneg hb hL, mul_nonneg (sq_nonneg b) hL]
  · rw [norm_neg]
    refine (norm_add_le _ _).trans ?_
    have h3 : ‖deriv (deriv f) k₀ * ((f k₀)⁻¹ * (f k₀)⁻¹)‖ ≤ b * L ^ 2 * 4 := by
      rw [norm_mul]; exact mul_le_mul hf.slope₂ q0 (norm_nonneg _) (by positivity)
    have h4 : ‖-(deriv f k₀ * ((f k₀)⁻¹ * (f k₀)⁻¹)) * (f k₀)⁻¹ + (f k₀)⁻¹ * -(deriv f k₀ * ((f k₀)⁻¹ * (f k₀)⁻¹))‖ ≤ 16 * (b * L) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      nlinarith [mul_le_mul q1 i0 (norm_nonneg _) (by positivity)]
    have h5 : ‖deriv f k₀ * (-(deriv f k₀ * ((f k₀)⁻¹ * (f k₀)⁻¹)) * (f k₀)⁻¹ + (f k₀)⁻¹ * -(deriv f k₀ * ((f k₀)⁻¹ * (f k₀)⁻¹)))‖ ≤
        b * L * (16 * (b * L)) := by
      rw [norm_mul]; exact mul_le_mul hf.slope h4 (norm_nonneg _) (by positivity)
    refine (add_le_add h3 h5).trans ?_
    nlinarith [sq_nonneg L]

end SlopesLe

/-- Two slopes that are continuous make a function smooth of second order. -/
lemma contDiffAt_two {f g h : ℝ → F} {s : Set ℝ} (hs : IsOpen s) (hk : k₀ ∈ s) (h1 : ∀ k ∈ s, HasDerivAt f (g k) k)
    (h2 : ∀ k ∈ s, HasDerivAt g (h k) k) (h3 : ContinuousOn h s) : ContDiffAt ℝ 2 f k₀ := by
  have e1 : ∀ (u v : ℝ → F) (n : ℕ), (∀ k ∈ s, HasDerivAt u (v k) k) → ContDiffOn ℝ n v s → ContDiffOn ℝ (n + 1) u s :=
    fun u v n huv hv => by
      have h4 : ContDiffOn ℝ n (deriv u) s := hv.congr fun k hk => (huv k hk).deriv
      refine (contDiffOn_succ_iff_deriv_of_isOpen (𝕜 := ℝ) (n := n) hs).2 ⟨?_, ?_, h4⟩
      · exact fun k hk => (huv k hk).differentiableAt.differentiableWithinAt
      · simp
  have h4 : ContDiffOn ℝ (0 : ℕ) h s := by rw [Nat.cast_zero, contDiffOn_zero]; exact h3
  have h5 : ContDiffOn ℝ (1 : ℕ) g s := by simpa using e1 g h 0 h2 h4
  have h6 := e1 f g 1 h1 h5
  exact (by simpa [one_add_one_eq_two] using h6 : ContDiffOn ℝ 2 f s).contDiffAt (hs.mem_nhds hk)

/-- A function with a bounded second slope is close to its tangent. -/
lemma norm_sub_tangent_le {f g h : ℝ → F} {s : Set ℝ} (hs : Convex ℝ s) (h1 : ∀ k ∈ s, HasDerivAt f (g k) k)
    (h2 : ∀ k ∈ s, HasDerivAt g (h k) k) {C : ℝ} (hC : ∀ k ∈ s, ‖h k‖ ≤ C) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    ‖f y - f x - (y - x) • g x‖ ≤ C * (y - x) ^ 2 := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC x hx)
  have hsub : uIcc x y ⊆ s := by rw [← segment_eq_uIcc]; exact hs.segment_subset hx hy
  have h3 : ∀ k ∈ uIcc x y, ‖g k - g x‖ ≤ C * |y - x| := fun k hk =>
    (hs.norm_image_sub_le_of_norm_hasDerivWithin_le (fun k hk => (h2 k hk).hasDerivWithinAt) hC hx (hsub hk)).trans
      (by rw [Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hk) hC0)
  have h4 := (convex_uIcc x y).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun k => f k - (k - x) • g x) (f' := fun k => g k - g x)
    (fun k hk => by
      have h5 := (h1 k (hsub hk)).sub (((hasDerivAt_id' k).sub_const x).smul_const (g x))
      rw [one_smul] at h5
      exact h5.hasDerivWithinAt) h3 left_mem_uIcc right_mem_uIcc
  rw [sub_self, zero_smul, sub_zero, Real.norm_eq_abs] at h4
  rw [show f y - f x - (y - x) • g x = f y - (y - x) • g x - f x by abel]
  refine h4.trans (le_of_eq ?_)
  rw [mul_assoc, abs_mul_abs_self, sq]

end PhyslibColdAtoms.Scattering
