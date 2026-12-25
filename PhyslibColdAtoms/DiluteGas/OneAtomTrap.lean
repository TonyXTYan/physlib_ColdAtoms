/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.DiluteGas.OneAtom
import PhyslibColdAtoms.DiluteGas.TrapLower

/-!
# How far one atom is from the condensate state

## Overview

`φ` is a positive normalised state and `g` the wave of one atom. The part of `g` that is not in the state `φ` is
`∫|g|² - |∫φg|²`. This file bounds it by the size of `g` and `φ` outside of a large cube, and by the slope of `g/φ` in
the cube, weighted with `φ²`. The slope has to be small only outside of a hole of small volume.

## Key results

* `missing_le` : the missing part is at most the distance from any multiple of `φ`.
* `one_atom_le` : **the bound for one atom.**
* `one_atom_stretched_le` : the same in a trap of any size `L`, with the state `φ(x/L)`.
-/

namespace PhyslibColdAtoms.DiluteGas

open MeasureTheory Finset Function Filter
open ManyAtoms (Pos gradSq partialD)
open scoped Topology ENNReal

/-! ## A. Near a given state -/

lemma integrable_norm_sq {g : Pos 3 → ℂ} (hg : Continuous g) (hc : HasCompactSupport g) :
    Integrable fun x => ‖g x‖ ^ 2 :=
  Continuous.integrable_of_hasCompactSupport (f := fun x => ‖g x‖ ^ 2) (hg.norm.pow 2)
    (hc.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp))

/-- The distance of a wave from a multiple of the state `φ`. -/
lemma distance_eq {φ : Pos 3 → ℝ} (hφ : Continuous φ) (hn2 : Integrable fun x => φ x ^ 2)
    (hn : ∫ x, φ x ^ 2 = 1) {g : Pos 3 → ℂ} (hg : Continuous g) (hc : HasCompactSupport g) (c : ℂ) :
    ∫ x, ‖g x - φ x • c‖ ^ 2 =
      (∫ x, ‖g x‖ ^ 2) - 2 * (inner ℝ (∫ x, φ x • g x) c : ℝ) + ‖c‖ ^ 2 := by
  set A := ∫ x, φ x • g x with hA
  have i0 : Integrable fun x => φ x • g x :=
    (hφ.smul hg).integrable_of_hasCompactSupport (hc.smul_left (f := φ))
  have i1 : Integrable fun x => ‖g x‖ ^ 2 :=
    integrable_norm_sq hg hc
  have i2 : Integrable fun x => (inner ℝ (φ x • g x) c : ℝ) := i0.inner_const c
  have i3 : Integrable fun x => ‖g x‖ ^ 2 - 2 * (inner ℝ (φ x • g x) c : ℝ) := i1.sub (i2.const_mul 2)
  have i4 : Integrable fun x => ‖c‖ ^ 2 * φ x ^ 2 := hn2.const_mul _
  have e1 : ∀ x, ‖g x - φ x • c‖ ^ 2 = ‖g x‖ ^ 2 - 2 * (inner ℝ (φ x • g x) c : ℝ) + ‖c‖ ^ 2 * φ x ^ 2 := fun x => by
    rw [norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_right, real_inner_smul_left]
    ring
  have e2 : ∫ x, (inner ℝ (φ x • g x) c : ℝ) = inner ℝ A c := by
    rw [real_inner_comm, ← integral_inner i0 c]
    exact integral_congr_ae (ae_of_all _ fun x => real_inner_comm _ _)
  simp only [e1]
  rw [integral_add i3 i4, integral_sub i1 (i2.const_mul 2), integral_const_mul, integral_const_mul, e2, hn]
  rw [mul_one]

/-- What is missing of a wave from the state `φ` is at most its distance from any multiple of `φ`. -/
lemma missing_le {φ : Pos 3 → ℝ} (hφ : Continuous φ) (hn2 : Integrable fun x => φ x ^ 2)
    (hn : ∫ x, φ x ^ 2 = 1) {g : Pos 3 → ℂ} (hg : Continuous g) (hc : HasCompactSupport g) (c : ℂ) :
    (∫ x, ‖g x‖ ^ 2) - ‖∫ x, φ x • g x‖ ^ 2 ≤ ∫ x, ‖g x - φ x • c‖ ^ 2 := by
  rw [distance_eq hφ hn2 hn hg hc]
  have h1 := norm_sub_sq_real (∫ x, φ x • g x) c
  have h2 := sq_nonneg ‖(∫ x, φ x • g x) - c‖
  linarith

/-- The part of a wave in the state `φ` is at most the whole wave. -/
lemma part_le {φ : Pos 3 → ℝ} (hφ : Continuous φ) (hn2 : Integrable fun x => φ x ^ 2)
    (hn : ∫ x, φ x ^ 2 = 1) {g : Pos 3 → ℂ} (hg : Continuous g) (hc : HasCompactSupport g) :
    ‖∫ x, φ x • g x‖ ^ 2 ≤ ∫ x, ‖g x‖ ^ 2 := by
  have h1 := distance_eq hφ hn2 hn hg hc (∫ x, φ x • g x)
  have h2 : 0 ≤ ∫ x, ‖g x - φ x • ∫ y, φ y • g y‖ ^ 2 := integral_nonneg fun x => sq_nonneg _
  rw [h1, real_inner_self_eq_norm_sq] at h2
  linarith

/-- The distance of a wave `g` from `cφ`, from its size outside of a set `K` and its distance inside. -/
lemma distance_le {φ : Pos 3 → ℝ} (hφ : Continuous φ) (hn2 : Integrable fun x => φ x ^ 2) (hn : ∫ x, φ x ^ 2 = 1)
    {K : Set (Pos 3)} (hKm : MeasurableSet K) {τ J : ℝ} (hτ : ∫ x in Kᶜ, φ x ^ 2 ≤ τ) (hτ2 : τ ≤ 1 / 2)
    {g : Pos 3 → ℂ} (hg : Continuous g) (hc : HasCompactSupport g) {c : ℂ}
    (d1 : ∫ x in K, ‖g x - φ x • c‖ ^ 2 ≤ J) :
    ∫ x, ‖g x - φ x • c‖ ^ 2 ≤ 2 * (∫ x in Kᶜ, ‖g x‖ ^ 2) + 8 * τ * (∫ x, ‖g x‖ ^ 2) + 5 * J := by
  have ig := integrable_norm_sq hg hc
  have cd : Continuous fun x => ‖g x - φ x • c‖ ^ 2 :=
    (hg.sub (hφ.smul continuous_const)).norm.pow 2
  have hle : ∀ x, ‖g x - φ x • c‖ ^ 2 ≤ 2 * ‖g x‖ ^ 2 + 2 * ‖c‖ ^ 2 * φ x ^ 2 := fun x => by
    have k1 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (g x) (φ x • c)) 2
    have k2 := add_sq_le (a := ‖g x‖) (b := ‖φ x • c‖)
    have k3 : ‖φ x • c‖ ^ 2 = ‖c‖ ^ 2 * φ x ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_comm]
    rw [k3] at k2
    linarith
  have ib : Integrable fun x => 2 * ‖g x‖ ^ 2 + 2 * ‖c‖ ^ 2 * φ x ^ 2 := (ig.const_mul 2).add (hn2.const_mul _)
  have id : Integrable fun x => ‖g x - φ x • c‖ ^ 2 := ib.mono' cd.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle x)
  have d2 : ∫ x in Kᶜ, ‖g x - φ x • c‖ ^ 2 ≤ 2 * (∫ x in Kᶜ, ‖g x‖ ^ 2) + 2 * ‖c‖ ^ 2 * τ := by
    refine (integral_mono id.integrableOn ib.integrableOn hle).trans ?_
    have j1 : IntegrableOn (fun x => 2 * ‖g x‖ ^ 2) Kᶜ := (ig.const_mul 2).integrableOn
    have j2 : IntegrableOn (fun x => 2 * ‖c‖ ^ 2 * φ x ^ 2) Kᶜ := (hn2.const_mul _).integrableOn
    rw [integral_add j1 j2, integral_const_mul, integral_const_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hτ (by positivity)) _
  -- the size of `c`
  have d3 : ‖c‖ ^ 2 ≤ 4 * (∫ x, ‖g x‖ ^ 2) + 4 * J := by
    have k1 : (1 : ℝ) / 2 ≤ ∫ x in K, φ x ^ 2 := by
      have := integral_add_compl hKm hn2
      rw [hn] at this
      linarith
    have k2 : ‖c‖ ^ 2 * (∫ x in K, φ x ^ 2) ≤ 2 * (∫ x in K, ‖g x‖ ^ 2) + 2 * ∫ x in K, ‖g x - φ x • c‖ ^ 2 := by
      have j1 : IntegrableOn (fun x => 2 * ‖g x‖ ^ 2) K := (ig.const_mul 2).integrableOn
      have j2 : IntegrableOn (fun x => 2 * ‖g x - φ x • c‖ ^ 2) K := (id.const_mul 2).integrableOn
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_add j1 j2]
      refine integral_mono (hn2.integrableOn.const_mul _) (j1.add j2) fun x => ?_
      have k3 : ‖φ x • c‖ ^ 2 = ‖c‖ ^ 2 * φ x ^ 2 := by
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_comm]
      have k4 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (g x) (g x - φ x • c)) 2
      rw [sub_sub_cancel, k3] at k4
      have k5 := add_sq_le (a := ‖g x‖) (b := ‖g x - φ x • c‖)
      linarith
    have k3 : ∫ x in K, ‖g x‖ ^ 2 ≤ ∫ x, ‖g x‖ ^ 2 := setIntegral_le_integral ig (ae_of_all _ fun x => sq_nonneg _)
    have k4 := mul_le_mul_of_nonneg_left k1 (sq_nonneg ‖c‖)
    linarith
  have d4 := integral_add_compl hKm id
  have hτ0 : 0 ≤ τ := (integral_nonneg fun x => sq_nonneg _).trans hτ
  have hJ0 : 0 ≤ J := (integral_nonneg fun x => sq_nonneg _).trans d1
  have d5 := mul_le_mul_of_nonneg_right d3 hτ0
  have d6 := mul_le_mul_of_nonneg_left hτ2 hJ0
  linarith

/-- A wave `f` in the cube, with the weight `φ²`. -/
lemma hole_in_trap {φ : Pos 3 → ℝ} (hφ : Continuous φ) {h v B b : ℝ} (hh : 0 < h) {M : ℕ} (hM : 0 < M)
    {s₀ : Pos 3} (hb : 0 < b) (hB0 : 0 ≤ B) (hbK : ∀ x, x + s₀ ∈ cube (M * h) → b ≤ φ x ^ 2)
    {s : Pos 3 → ℝ} (hs : Measurable s) (h0 : ∀ x, 0 ≤ s x) (h1 : ∀ x, s x ≤ 1)
    (hv : ∫ x in {x | x + s₀ ∈ cube (M * h)}, s x ≤ v)
    {f : Pos 3 → ℂ} (hfd : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    ∃ c : ℂ, B * (∫ x in {x | x + s₀ ∈ cube (M * h)}, ‖f x - c‖ ^ 2) ≤ B / b *
      (6 * (M * h) ^ 5 / h ^ 3 * (∫ x, (1 - s x) * (φ x ^ 2 * gradSq f x)) +
        (6 * (M * h) ^ 2 / h ^ 3 * v + h ^ 2 / 2) * ∫ x, φ x ^ 2 * gradSq f x) := by
  set K : Set (Pos 3) := {x | x + s₀ ∈ cube (M * h)} with hK
  have hKm : MeasurableSet K := (measurable_add_const s₀) measurableSet_cube
  have cG : Continuous (gradSq f) :=
    continuous_finsetSum _ fun a _ => ((hfd.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm.pow 2
  have hGc : HasCompactSupport (gradSq f) :=
    (hfc.fderiv ℝ).comp_left (g := fun T : Pos 3 →L[ℝ] ℂ => ∑ a, ‖T (Pi.single a 1)‖ ^ 2) (by simp)
  have hG0 : ∀ x, 0 ≤ gradSq f x := fun x => sum_nonneg fun _ _ => sq_nonneg _
  have iG : Integrable fun x => φ x ^ 2 * gradSq f x :=
    Continuous.integrable_of_hasCompactSupport ((hφ.pow 2).mul cG) (hGc.mul_left (f := fun x => φ x ^ 2))
  have iGs : Integrable fun x => (1 - s x) * (φ x ^ 2 * gradSq f x) :=
    iG.bdd_mul (c := 1) (hs.const_sub 1).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (sub_nonneg.2 (h1 x))]; linarith [h0 x])
  have hv0 : 0 ≤ v := (integral_nonneg h0).trans hv
  -- the cube with its corner at the origin
  obtain ⟨c, hc1⟩ := cube_hole_le hh hM (s := fun x => s (x - s₀)) (v := v) (hs.comp (measurable_sub_const s₀))
    (fun x => h0 _) (fun x => h1 _) (by rw [setIntegral_shift s₀ _ s]; exact hv)
    (f := fun x => f (x + -s₀)) (hfd.comp (contDiff_id.add contDiff_const))
  simp only [gradSq_comp_add] at hc1
  simp only [← sub_eq_add_neg] at hc1
  rw [setIntegral_shift s₀ _ fun x => ‖f x - c‖ ^ 2, setIntegral_shift s₀ _ fun x => (1 - s x) * gradSq f x,
    setIntegral_shift s₀ _ (gradSq f)] at hc1
  change (∫ x in K, ‖f x - c‖ ^ 2) ≤ _ * (∫ x in K, (1 - s x) * gradSq f x) + _ * ∫ x in K, gradSq f x at hc1
  set I := ∫ x in K, ‖f x - c‖ ^ 2 with hI
  set P := ∫ x, (1 - s x) * (φ x ^ 2 * gradSq f x) with hP
  set Q := ∫ x, φ x ^ 2 * gradSq f x with hQ
  have hKcomp : IsCompact K := (Homeomorph.addRight s₀).isCompact_preimage.2 isCompact_cube
  have hP1 : ∫ x in K, (1 - s x) * gradSq f x ≤ b⁻¹ * P := by
    have i1 : IntegrableOn (fun x => (1 - s x) * gradSq f x) K :=
      (cG.continuousOn.integrableOn_compact hKcomp).bdd_mul (c := 1) (hs.const_sub 1).aestronglyMeasurable
        (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (sub_nonneg.2 (h1 x))]; linarith [h0 x])
    rw [le_inv_mul_iff₀ hb, ← integral_const_mul]
    refine (setIntegral_mono_on (i1.const_mul b) iGs.integrableOn hKm fun x hx => ?_).trans
      (setIntegral_le_integral iGs (ae_of_all _ fun x => mul_nonneg (sub_nonneg.2 (h1 x))
        (mul_nonneg (sq_nonneg _) (hG0 x))))
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hbK x hx) (hG0 x)) (sub_nonneg.2 (h1 x))
  have hQ1 : ∫ x in K, gradSq f x ≤ b⁻¹ * Q := by
    rw [le_inv_mul_iff₀ hb, ← integral_const_mul]
    refine (setIntegral_mono_on ((cG.continuousOn.integrableOn_compact hKcomp).const_mul b) iG.integrableOn hKm
      fun x hx => ?_).trans
      (setIntegral_le_integral iG (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (hG0 x)))
    exact mul_le_mul_of_nonneg_right (hbK x hx) (hG0 x)
  refine ⟨c, ?_⟩
  have k1 := hc1.trans (add_le_add (mul_le_mul_of_nonneg_left hP1 (by positivity))
    (mul_le_mul_of_nonneg_left hQ1 (by positivity)))
  refine (mul_le_mul_of_nonneg_left k1 hB0).trans_eq ?_
  field_simp

/-- **One atom in a trap.** What is missing of its wave `g` from the state `φ` is small if the wave and `φ` are
small outside of a cube, and if in the cube the slope of `g/φ` is small outside of a hole `s` of small volume. -/
theorem one_atom_le {φ : Pos 3 → ℝ} (hφ : ContDiff ℝ 1 φ) (hpos : ∀ x, 0 < φ x)
    (hn2 : Integrable fun x => φ x ^ 2) (hn : ∫ x, φ x ^ 2 = 1) {h v B b τ : ℝ} (hh : 0 < h) {M : ℕ} (hM : 0 < M)
    {s₀ : Pos 3} (hb : 0 < b) (hB : ∀ x, φ x ^ 2 ≤ B) (hbK : ∀ x, x + s₀ ∈ cube (M * h) → b ≤ φ x ^ 2)
    (hτ : ∫ x in {x | x + s₀ ∉ cube (M * h)}, φ x ^ 2 ≤ τ) (hτ2 : τ ≤ 1 / 2)
    {s : Pos 3 → ℝ} (hs : Measurable s) (h0 : ∀ x, 0 ≤ s x) (h1 : ∀ x, s x ≤ 1)
    (hv : ∫ x in {x | x + s₀ ∈ cube (M * h)}, s x ≤ v)
    {g : Pos 3 → ℂ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    (∫ x, ‖g x‖ ^ 2) - ‖∫ x, φ x • g x‖ ^ 2 ≤ 2 * (∫ x in {x | x + s₀ ∉ cube (M * h)}, ‖g x‖ ^ 2) +
      8 * τ * (∫ x, ‖g x‖ ^ 2) + 5 * (B / b) *
        (6 * (M * h) ^ 5 / h ^ 3 * (∫ x, (1 - s x) * (φ x ^ 2 * gradSq (fun y => (φ y)⁻¹ • g y) x)) +
          (6 * (M * h) ^ 2 / h ^ 3 * v + h ^ 2 / 2) * ∫ x, φ x ^ 2 * gradSq (fun y => (φ y)⁻¹ • g y) x) := by
  set f : Pos 3 → ℂ := fun y => (φ y)⁻¹ • g y with hf
  have hfd : ContDiff ℝ 1 f := (hφ.inv fun x => (hpos x).ne').smul hg
  have hfc : HasCompactSupport f := hc.smul_left (f := fun y => (φ y)⁻¹)
  have hgf : ∀ x, g x = φ x • f x := fun x => by rw [hf]; simp only; rw [smul_smul, mul_inv_cancel₀ (hpos x).ne', one_smul]
  set K : Set (Pos 3) := {x | x + s₀ ∈ cube (M * h)} with hK
  have hKm : MeasurableSet K := (measurable_add_const s₀) measurableSet_cube
  have hKc : {x | x + s₀ ∉ cube (M * h)} = Kᶜ := rfl
  rw [hKc] at hτ ⊢
  obtain ⟨c, hc1⟩ := hole_in_trap hφ.continuous hh hM hb ((sq_nonneg _).trans (hB 0)) hbK hs h0 h1 hv hfd hfc
  have hKcomp : IsCompact K := (Homeomorph.addRight s₀).isCompact_preimage.2 isCompact_cube
  have cd : Continuous fun x => ‖g x - φ x • c‖ ^ 2 :=
    (hg.continuous.sub (hφ.continuous.smul continuous_const)).norm.pow 2
  have cf : Continuous fun x => B * ‖f x - c‖ ^ 2 := ((hfd.continuous.sub continuous_const).norm.pow 2).const_mul B
  refine (missing_le hφ.continuous hn2 hn hg.continuous hc c).trans
    ((distance_le hφ.continuous hn2 hn hKm hτ hτ2 hg.continuous hc (c := c) (le_trans ?_ hc1)).trans_eq (by ring))
  rw [← integral_const_mul]
  refine setIntegral_mono_on (cd.continuousOn.integrableOn_compact hKcomp)
    (cf.continuousOn.integrableOn_compact hKcomp) hKm fun x _ => ?_
  rw [hgf, ← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  exact mul_le_mul_of_nonneg_right (hB x) (sq_nonneg _)

/-! ## B. A trap of any size -/

lemma gradSq_comp_scale {f : Pos 3 → ℂ} (hf : Differentiable ℝ f) (L : ℝ) (x : Pos 3) :
    gradSq (fun y => f (L • y)) x = L ^ 2 * gradSq f (L • x) := by
  simp only [gradSq]
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  have h1 : HasFDerivAt (fun y : Pos 3 => f (L • y)) ((fderiv ℝ f (L • x)).comp (L • ContinuousLinearMap.id ℝ (Pos 3))) x :=
    (hf (L • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul L)
  rw [partialD, h1.fderiv, ContinuousLinearMap.comp_apply, _root_.smul_apply, ContinuousLinearMap.id_apply, map_smul,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, partialD]

lemma setIntegral_stretch {L : ℝ} (hL : 0 < L) {P : Set (Pos 3)} (hP : MeasurableSet P) (G : Pos 3 → ℝ) :
    ∫ x in {x | L⁻¹ • x ∈ P}, G (L⁻¹ • x) = L ^ 3 * ∫ x in P, G x := by
  have hP2 : MeasurableSet {x : Pos 3 | L⁻¹ • x ∈ P} := (measurable_const_smul L⁻¹) hP
  rw [← integral_indicator hP, ← integral_indicator hP2, ← integral_stretch _ hL]
  exact integral_congr_ae (ae_of_all _ fun x => rfl)

/-- **One atom in a trap of the size `L`**, with the state `φ(x/L)`. -/
theorem one_atom_stretched_le {φ : Pos 3 → ℝ} (hφ : ContDiff ℝ 1 φ) (hpos : ∀ x, 0 < φ x)
    (hn2 : Integrable fun x => φ x ^ 2) (hn : ∫ x, φ x ^ 2 = 1) {h v B b τ : ℝ} (hh : 0 < h) {M : ℕ} (hM : 0 < M)
    {s₀ : Pos 3} (hb : 0 < b) (hB : ∀ x, φ x ^ 2 ≤ B) (hbK : ∀ x, x + s₀ ∈ cube (M * h) → b ≤ φ x ^ 2)
    (hτ : ∫ x in {x | x + s₀ ∉ cube (M * h)}, φ x ^ 2 ≤ τ) (hτ2 : τ ≤ 1 / 2) {L : ℝ} (hL : 0 < L)
    {s : Pos 3 → ℝ} (hs : Measurable s) (h0 : ∀ x, 0 ≤ s x) (h1 : ∀ x, s x ≤ 1)
    (hv : ∫ x in {x | L⁻¹ • x + s₀ ∈ cube (M * h)}, s x ≤ L ^ 3 * v)
    {g : Pos 3 → ℂ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    (∫ x, ‖g x‖ ^ 2) - (L ^ 3)⁻¹ * ‖∫ x, φ (L⁻¹ • x) • g x‖ ^ 2 ≤
      2 * (∫ x in {x | L⁻¹ • x + s₀ ∉ cube (M * h)}, ‖g x‖ ^ 2) + 8 * τ * (∫ x, ‖g x‖ ^ 2) + 5 * (B / b) * (L ^ 2 *
        (6 * (M * h) ^ 5 / h ^ 3 *
          (∫ x, (1 - s x) * (φ (L⁻¹ • x) ^ 2 * gradSq (fun y => (φ (L⁻¹ • y))⁻¹ • g y) x)) +
          (6 * (M * h) ^ 2 / h ^ 3 * v + h ^ 2 / 2) *
            ∫ x, φ (L⁻¹ • x) ^ 2 * gradSq (fun y => (φ (L⁻¹ • y))⁻¹ • g y) x)) := by
  have hL3 : 0 < L ^ 3 := by positivity
  have e0 : ∀ x : Pos 3, L • L⁻¹ • x = x := fun x => by rw [smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
  have e0' : ∀ x : Pos 3, L⁻¹ • L • x = x := fun x => by rw [smul_smul, inv_mul_cancel₀ hL.ne', one_smul]
  set F : Pos 3 → ℂ := fun y => (φ (L⁻¹ • y))⁻¹ • g y with hF
  have hFd : Differentiable ℝ F := (((hφ.comp (contDiff_const_smul L⁻¹)).inv fun x => (hpos _).ne').smul hg).differentiable
    one_ne_zero
  have eF : ∀ x, gradSq (fun y => (φ y)⁻¹ • g (L • y)) x = L ^ 2 * gradSq F (L • x) := fun x => by
    rw [← gradSq_comp_scale hFd]
    simp only [hF, e0']
  have hK1 : MeasurableSet {x : Pos 3 | x + s₀ ∈ cube (M * h)} := (measurable_add_const s₀) measurableSet_cube
  have a1 := setIntegral_stretch hL hK1 fun x => s (L • x)
  have a2 := setIntegral_stretch hL hK1.compl fun x => ‖g (L • x)‖ ^ 2
  have a3 := integral_stretch (fun x => ‖g (L • x)‖ ^ 2) hL
  have a4 := integral_stretch (fun x => (1 - s (L • x)) * (φ x ^ 2 * (L ^ 2 * gradSq F (L • x)))) hL
  have a5 := integral_stretch (fun x => φ x ^ 2 * (L ^ 2 * gradSq F (L • x))) hL
  have a6 : ∫ x, φ (L⁻¹ • x) • g x = (L ^ 3 : ℝ) • ∫ x, φ x • g (L • x) := by
    have := Measure.integral_comp_smul (volume : Measure (Pos 3)) (fun x => φ x • g (L • x)) L⁻¹
    simp only [e0, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
    rw [this, abs_of_nonneg (by positivity), inv_pow, inv_inv]
  simp only [e0] at a1 a2 a3 a4 a5
  have b4 : ∫ x, (1 - s x) * (φ (L⁻¹ • x) ^ 2 * (L ^ 2 * gradSq F x)) =
      L ^ 2 * ∫ x, (1 - s x) * (φ (L⁻¹ • x) ^ 2 * gradSq F x) := by
    rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun x => by ring)
  have b5 : ∫ x, φ (L⁻¹ • x) ^ 2 * (L ^ 2 * gradSq F x) = L ^ 2 * ∫ x, φ (L⁻¹ • x) ^ 2 * gradSq F x := by
    rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun x => by ring)
  have key := one_atom_le hφ hpos hn2 hn hh hM (s₀ := s₀) (v := v) hb hB hbK hτ hτ2
    (s := fun x => s (L • x)) (hs.comp (measurable_const_smul L)) (fun x => h0 _) (fun x => h1 _)
    (le_of_mul_le_mul_left (a1.symm.le.trans hv) hL3)
    (g := fun x => g (L • x)) (hg.comp (contDiff_const_smul L)) (hc.comp_smul hL.ne')
  simp only [eF] at key
  have k1 := mul_le_mul_of_nonneg_left key hL3.le
  rw [b4] at a4
  rw [b5] at a5
  rw [a6, norm_smul, mul_pow, Real.norm_of_nonneg hL3.le]
  change (∫ x in {x | L⁻¹ • x + s₀ ∉ cube (M * h)}, ‖g x‖ ^ 2) = _ at a2
  change _ ≤ L ^ 3 * (2 * (∫ x in {x : Pos 3 | x + s₀ ∈ cube (M * h)}ᶜ, ‖g (L • x)‖ ^ 2) + _ + _) at k1
  rw [a2, a3]
  have e6 : ∀ A : ℝ, (L ^ 3)⁻¹ * ((L ^ 3) ^ 2 * A) = L ^ 3 * A := fun A => by field_simp
  rw [e6]
  refine (le_of_eq (by ring)).trans (k1.trans (le_of_eq ?_))
  linear_combination (-5 * (B / b) * (6 * (M * h) ^ 5 / h ^ 3)) * a4 -
    (5 * (B / b) * (6 * (M * h) ^ 2 / h ^ 3 * v + h ^ 2 / 2)) * a5

end PhyslibColdAtoms.DiluteGas
