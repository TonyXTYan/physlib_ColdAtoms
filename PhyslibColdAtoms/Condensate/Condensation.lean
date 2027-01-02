/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Condensate.MeanField
import PhyslibColdAtoms.Trap.Completeness

/-!
# Weakly interacting atoms are in one state

## Overview

`MeanField` says that the lowest energy of `N` bosons with the interaction `w/(N - 1)` is, to leading
order, that of a condensate. This file says something about the atoms themselves: in every state of
`N` atoms with nearly the lowest energy, nearly all atoms are in one and the same state `φ`.

The share of the atoms in `φ` is `⟨φ|γ|φ⟩`, with `γ` the one-atom density matrix of the `N`-atom wave
function, normalised to `tr γ = 1`. In terms of the wave function it is `∫ |⟨φ, Ψ(·, Y)⟩|² dY`, with `Y`
the positions of the other atoms (`share`).

The interaction `w` is of positive type here. Attraction is not covered.

## What is needed about one atom

Each atom moves in the mean field of the others, with the energy `⟨ψ|T + V + w * |φ|²|ψ⟩`
(`fieldEnergy`). If every state orthogonal to `φ` costs at least `Δ > 0` more than `φ` (`HasGap`), then
atoms outside `φ` cost energy that the `N` atoms do not have.

* `one_sub_share_le` bounds the share outside `φ` by `(τ + η + w(0)/(2(N - 1)))/Δ`. Here `τ`
  bounds excess energy per atom and `η` is the error in the gap. This gives a bounded number
  outside if `Δ` stays bounded below by a positive constant and `τ + η = O(1/N)`.

A gap for one atom without interaction gives an approximate gap:

* `exists_hasGap` : if the first excited level of `T + V` is at least `q > w(0)` above the lowest and
  `w ≥ 0`, then there are states `φ` with a gap `(q - w(0))/2`, up to any given `η > 0`. That the
  Hartree energy has a minimiser is not needed: `φ` is a state close enough to the infimum.
* `exists_condensate` : so for every `ε > 0` there is one state `φ`, the same for all `N`, that holds a
  share of at least `1 - ε` of the atoms once `N` is large and the energy close to the lowest.
  Here `φ` can depend on `ε`. This result alone gives neither a bounded depleted number nor an
  exact product state.

`TrapGap` proves the gap of `T + V` for a harmonic trap.
-/

namespace PhyslibColdAtoms.ManyAtoms

open MeasureTheory Filter Topology Finset Constants

variable {d n : ℕ}

/-! ## A. Overlaps -/

/-- The amplitude `⟨φ, ψ⟩`. -/
noncomputable def overlap (φ ψ : Pos d → ℂ) : ℂ := ∫ x, (starRingEnd ℂ) (φ x) * ψ x

section Overlap

variable {V : Pos d → ℝ} {φ f g : Pos d → ℂ}

theorem IsWave.memLp (h : IsWave V f) : MemLp f 2 volume :=
  (memLp_two_iff_integrable_sq_norm h.diff.continuous.aestronglyMeasurable).2 h.density

theorem IsWave.memLp_conj (h : IsWave V f) : MemLp (fun x => (starRingEnd ℂ) (f x)) 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm
    (Complex.continuous_conj.comp h.diff.continuous).aestronglyMeasurable).2 ?_
  simpa only [Function.comp, RCLike.norm_conj] using h.density

theorem integrable_overlap (hφ : IsWave V φ) (hf : IsWave V f) :
    Integrable fun x => (starRingEnd ℂ) (φ x) * f x := hφ.memLp_conj.integrable_mul hf.memLp

theorem norm_overlap_sq_le (hφ : IsWave V φ) (hf : IsWave V f) :
    ‖overlap φ f‖ ^ 2 ≤ (∫ x, ‖φ x‖ ^ 2) * ∫ x, ‖f x‖ ^ 2 := by
  have h := norm_integral_mul_sq_le hφ.memLp_conj hf.memLp
  simp only [RCLike.norm_conj] at h
  exact h

theorem overlap_const_mul (φ f : Pos d → ℂ) (c : ℂ) :
    overlap φ (fun x => c * f x) = c * overlap φ f := by
  simp only [overlap, mul_left_comm _ c, integral_const_mul]

theorem overlap_add (hφ : IsWave V φ) (hf : IsWave V f) (hg : IsWave V g) (a b : ℂ) :
    overlap φ (fun x => a * f x + b * g x) = a * overlap φ f + b * overlap φ g := by
  simp only [overlap, mul_add, mul_left_comm _ a, mul_left_comm _ b]
  rw [integral_add ((integrable_overlap hφ hf).const_mul a) ((integrable_overlap hφ hg).const_mul b),
    integral_const_mul, integral_const_mul]

theorem overlap_conj (φ f : Pos d → ℂ) : (starRingEnd ℂ) (overlap φ f) = overlap f φ := by
  rw [overlap, ← integral_conj]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp [mul_comm])

theorem overlap_self (φ : Pos d → ℂ) : overlap φ φ = ((∫ x, ‖φ x‖ ^ 2 : ℝ) : ℂ) := by
  rw [overlap, ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-! ## B. Superpositions of two waves -/

theorem partialD_comb (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (a b : ℂ) (i : Fin d)
    (x : Pos d) : partialD i (fun x => a * f x + b * g x) x =
      a * partialD i f x + b * partialD i g x := by
  have h : HasFDerivAt (fun x => a * f x + b * g x) (a • fderiv ℝ f x + b • fderiv ℝ g x) x :=
    ((hf x).hasFDerivAt.const_mul a).add ((hg x).hasFDerivAt.const_mul b)
  rw [partialD, h.fderiv]
  simp [partialD]

theorem norm_comb_sq_le (a b s t : ℂ) :
    ‖a * s + b * t‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 * ‖s‖ ^ 2 + 2 * ‖b‖ ^ 2 * ‖t‖ ^ 2 := by
  have h1 := norm_add_le (a * s) (b * t)
  rw [norm_mul, norm_mul] at h1
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖a‖ * ‖s‖ - ‖b‖ * ‖t‖)]

/-- Superpositions of waves are waves. -/
theorem IsWave.comb (hf : IsWave V f) (hg : IsWave V g) (a b : ℂ) :
    IsWave V fun x => a * f x + b * g x where
  diff := (hf.diff.const_mul a).add (hg.diff.const_mul b)
  density := by
    refine ((hf.density.const_mul (2 * ‖a‖ ^ 2)).add (hg.density.const_mul (2 * ‖b‖ ^ 2))).mono'
      (((hf.diff.const_mul a).add (hg.diff.const_mul b)).continuous.norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact norm_comb_sq_le a b _ _
  kinetic := by
    refine ((hf.kinetic.const_mul (2 * ‖a‖ ^ 2)).add (hg.kinetic.const_mul (2 * ‖b‖ ^ 2))).mono'
      (Measurable.aestronglyMeasurable (Finset.measurable_sum _ fun i _ =>
        (measurable_fderiv_apply_const ℝ _ _).norm.pow_const 2)) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (gradSq_nonneg _ _)]
    simp only [gradSq, partialD_comb hf.diff hg.diff, Pi.add_apply, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun i _ => norm_comb_sq_le a b _ _
  potential := by
    -- `V |af + bg|²` as a bounded multiple of `V (|f|² + |g|²)`
    have hc := hf.diff.continuous
    have hc' := hg.diff.continuous
    have e : ∀ x, V x * ‖a * f x + b * g x‖ ^ 2 = (V x * ‖f x‖ ^ 2 + V x * ‖g x‖ ^ 2) *
        (‖a * f x + b * g x‖ ^ 2 / (‖f x‖ ^ 2 + ‖g x‖ ^ 2)) := fun x => by
      by_cases h : ‖f x‖ ^ 2 + ‖g x‖ ^ 2 = 0
      · have h1 : f x = 0 := by
          have := sq_nonneg ‖g x‖
          have := sq_nonneg ‖f x‖
          exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
        have h2 : g x = 0 := by
          have := sq_nonneg ‖f x‖
          have := sq_nonneg ‖g x‖
          exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
        simp [h1, h2]
      · field_simp
    simp only [e]
    have m1 : Measurable fun x => ‖a * f x + b * g x‖ ^ 2 := Continuous.measurable (by fun_prop)
    have m2 : Measurable fun x => ‖f x‖ ^ 2 + ‖g x‖ ^ 2 := Continuous.measurable (by fun_prop)
    refine (hf.potential.add hg.potential).mul_bdd (c := 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2)
      (m1.div m2).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    refine div_le_of_le_mul₀ (by positivity) (by positivity) ((norm_comb_sq_le a b _ _).trans ?_)
    nlinarith [mul_nonneg (sq_nonneg ‖a‖) (sq_nonneg ‖g x‖),
      mul_nonneg (sq_nonneg ‖b‖) (sq_nonneg ‖f x‖)]

theorem norm_unitary (a b s t : ℂ) : ‖a * s + b * t‖ ^ 2 +
    ‖-(starRingEnd ℂ) b * s + (starRingEnd ℂ) a * t‖ ^ 2 =
      (‖a‖ ^ 2 + ‖b‖ ^ 2) * (‖s‖ ^ 2 + ‖t‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.conj_re,
    Complex.conj_im]
  ring

/-- `|f|²` summed over a pair of waves does not change if the pair is rotated. -/
theorem integral_norm_unitary (hf : IsWave V f) (hg : IsWave V g) (a b : ℂ) :
    (∫ x, ‖a * f x + b * g x‖ ^ 2) +
      ∫ x, ‖-(starRingEnd ℂ) b * f x + (starRingEnd ℂ) a * g x‖ ^ 2 =
      (‖a‖ ^ 2 + ‖b‖ ^ 2) * ((∫ x, ‖f x‖ ^ 2) + ∫ x, ‖g x‖ ^ 2) := by
  rw [← integral_add (hf.comb hg _ _).density (hf.comb hg _ _).density,
    ← integral_add hf.density hg.density, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => norm_unitary a b _ _)

end Overlap

/-! ## C. One atom in the mean field -/

/-- Energy of `ψ` in the field `w * |φ|²` of a condensate in the state `φ`. -/
noncomputable def fieldEnergy (m : ℝ) (V w : Pos d → ℝ) (φ ψ : Pos d → ℂ) : ℝ :=
  oneBody m V ψ + pairing w φ ψ

/-- In the field of `φ`, every state costs at least `Δ` for each part of it outside `φ`, up to `η`. -/
def HasGap (m : ℝ) (V w : Pos d → ℝ) (φ : Pos d → ℂ) (Δ η : ℝ) : Prop :=
  ∀ ψ, IsOneState V w ψ →
    fieldEnergy m V w φ φ + Δ * (1 - ‖overlap φ ψ‖ ^ 2) - η ≤ fieldEnergy m V w φ ψ

section Field

variable {V w : Pos d → ℝ} {φ f g : Pos d → ℂ} {m : ℝ}

theorem fieldEnergy_const_mul (hf : Differentiable ℝ f) (c : ℂ) :
    fieldEnergy m V w φ (fun x => c * f x) = ‖c‖ ^ 2 * fieldEnergy m V w φ f := by
  have h := pairing_const_mul w φ f 1 c
  simp only [one_mul, norm_one, one_pow] at h
  rw [fieldEnergy, oneBody_const_mul hf, h, fieldEnergy]
  ring

/-- The field energy summed over a pair of waves does not change if the pair is rotated. -/
theorem fieldEnergy_unitary (hwm : Measurable w) {C : ℝ} (hC : ∀ x, |w x| ≤ C) (hφ : IsWave V φ)
    (hf : IsWave V f) (hg : IsWave V g) (a b : ℂ) :
    fieldEnergy m V w φ (fun x => a * f x + b * g x) +
      fieldEnergy m V w φ (fun x => -(starRingEnd ℂ) b * f x + (starRingEnd ℂ) a * g x) =
      (‖a‖ ^ 2 + ‖b‖ ^ 2) * (fieldEnergy m V w φ f + fieldEnergy m V w φ g) := by
  have h1 := hf.comb hg a b
  have h2 := hf.comb hg (-(starRingEnd ℂ) b) ((starRingEnd ℂ) a)
  have k : (∫ x, gradSq (fun x => a * f x + b * g x) x) +
      ∫ x, gradSq (fun x => -(starRingEnd ℂ) b * f x + (starRingEnd ℂ) a * g x) x =
      (‖a‖ ^ 2 + ‖b‖ ^ 2) * ((∫ x, gradSq f x) + ∫ x, gradSq g x) := by
    rw [← integral_add h1.kinetic h2.kinetic, ← integral_add hf.kinetic hg.kinetic,
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [gradSq, partialD_comb hf.diff hg.diff, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun i _ => norm_unitary a b _ _
  have v : (∫ x, V x * ‖a * f x + b * g x‖ ^ 2) +
      ∫ x, V x * ‖-(starRingEnd ℂ) b * f x + (starRingEnd ℂ) a * g x‖ ^ 2 =
      (‖a‖ ^ 2 + ‖b‖ ^ 2) * ((∫ x, V x * ‖f x‖ ^ 2) + ∫ x, V x * ‖g x‖ ^ 2) := by
    rw [← integral_add h1.potential h2.potential, ← integral_add hf.potential hg.potential,
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [← mul_add, norm_unitary]
    ring
  have p : pairing w φ (fun x => a * f x + b * g x) +
      pairing w φ (fun x => -(starRingEnd ℂ) b * f x + (starRingEnd ℂ) a * g x) =
      (‖a‖ ^ 2 + ‖b‖ ^ 2) * (pairing w φ f + pairing w φ g) := by
    simp only [pairing]
    rw [← integral_add (integrable_pairing hwm hC hφ.density h1.density)
        (integrable_pairing hwm hC hφ.density h2.density),
      ← integral_add (integrable_pairing hwm hC hφ.density hf.density)
        (integrable_pairing hwm hC hφ.density hg.density), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [← mul_add, norm_unitary]
    ring
  simp only [fieldEnergy, oneBody]
  linear_combination (ℏ ^ 2 / (2 * m)) * k + v + p

theorem pairing_nonneg (hw0 : ∀ x, 0 ≤ w x) (φ f : Pos d → ℂ) : 0 ≤ pairing w φ f :=
  integral_nonneg fun z => mul_nonneg (hw0 _) (by positivity)

/-- The gap for a wave with any number of atoms. -/
theorem HasGap.wave (hwm : Measurable w) {C : ℝ} (hC : ∀ x, |w x| ≤ C) (hm : 0 < m)
    (hV : ∀ x, 0 ≤ V x) {Δ η : ℝ} (hφ : IsWave V φ) (h : HasGap m V w φ Δ η) (hf : IsWave V f) :
    (fieldEnergy m V w φ φ + Δ - η) * (∫ x, ‖f x‖ ^ 2) - Δ * ‖overlap φ f‖ ^ 2 ≤
      fieldEnergy m V w φ f := by
  set S := ∫ x, ‖f x‖ ^ 2 with hS
  have hS0 : 0 ≤ S := integral_nonneg fun x => sq_nonneg _
  rcases hS0.eq_or_lt with h0 | h0
  · have h1 := norm_overlap_sq_le hφ hf
    have h2 := abs_pairing_le hC hφ.density hf.density
    rw [← hS, ← h0, mul_zero] at h1 h2
    rw [mul_zero, abs_nonpos_iff] at h2
    rw [← h0, le_antisymm h1 (sq_nonneg _), mul_zero, mul_zero, sub_zero, fieldEnergy, h2, add_zero]
    exact oneBody_nonneg hm hV f
  · have hc : ‖(((√S)⁻¹ : ℝ) : ℂ)‖ ^ 2 = S⁻¹ := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hS0]
    have h2 := h _ ((hf.const_mul (((√S)⁻¹ : ℝ) : ℂ)).isOneState hwm hC (by
      simp only [norm_const_mul_sq, integral_const_mul, hc]
      exact inv_mul_cancel₀ h0.ne'))
    rw [fieldEnergy_const_mul hf.diff, overlap_const_mul, norm_mul, mul_pow, hc,
      le_inv_mul_iff₀ h0] at h2
    refine le_trans (le_of_eq ?_) h2
    field_simp
    ring

end Field

/-! ## D. The share of the atoms in one state -/

/-- The share of the atoms that are in the state `φ`: `⟨φ|γ|φ⟩` for the one-atom density matrix
`γ(x, x') = ∫ Φ(x, Y) Φ*(x', Y) dY`. Since `Φ` is symmetric it does not matter which atom is singled
out. -/
noncomputable def share (φ : Pos d → ℂ) (Φ : (Fin (n + 1) → Pos d) → ℂ) : ℝ :=
  ∫ Y, ‖overlap φ (slice Φ Y)‖ ^ 2

/-- All atoms of a product state are in that state. -/
theorem share_product {φ : Pos d → ℂ} (h1 : ∫ x, ‖φ x‖ ^ 2 = 1) :
    share φ (product (n + 1) φ) = 1 := by
  have e : ∀ Y : Fin n → Pos d, slice (product (n + 1) φ) Y = fun x => product n φ Y * φ x :=
    fun Y => by
      ext x
      simp only [slice, product, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_comm]
  simp only [share, e, overlap_const_mul, overlap_self, h1, Complex.ofReal_one, mul_one,
    norm_product_sq]
  rw [integral_fintype_prod_volume_eq_prod (fun _ : Fin n => fun x => ‖φ x‖ ^ 2)]
  simp [h1]

section Share

variable {V w : Pos d → ℝ} {φ : Pos d → ℂ} {Φ : (Fin (n + 1) → Pos d) → ℂ}

theorem integrable_share (hφ : IsWave V φ) (h1 : ∫ x, ‖φ x‖ ^ 2 = 1) (h : IsGas V Φ) :
    Integrable fun Y => ‖overlap φ (slice Φ Y)‖ ^ 2 := by
  have hm : Measurable fun z : (Fin n → Pos d) × Pos d =>
      (starRingEnd ℂ) (φ z.2) * slice Φ z.1 z.2 :=
    ((Complex.continuous_conj.comp hφ.diff.continuous).measurable.comp measurable_snd).mul
      (measurable_slice h)
  have hm2 : Measurable fun Y => overlap φ (slice Φ Y) :=
    (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  refine (integral_cons h.density).1.mono' (hm2.norm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_isWave_slice h] with Y hY
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h2 := norm_overlap_sq_le hφ hY
  rwa [h1, one_mul] at h2

theorem share_nonneg (φ : Pos d → ℂ) (Φ : (Fin (n + 1) → Pos d) → ℂ) : 0 ≤ share φ Φ :=
  integral_nonneg fun _ => sq_nonneg _

theorem share_le_one (hφ : IsWave V φ) (h1 : ∫ x, ‖φ x‖ ^ 2 = 1) (h : IsGas V Φ)
    (h2 : ∫ X, ‖Φ X‖ ^ 2 = 1) : share φ Φ ≤ 1 := by
  rw [← h2, ← (integral_cons h.density).2]
  refine integral_mono_ae (integrable_share hφ h1 h) (integral_cons h.density).1 ?_
  filter_upwards [ae_isWave_slice h] with Y hY
  have h2 := norm_overlap_sq_le hφ hY
  rwa [h1, one_mul] at h2

/-- **Atoms outside `φ` cost energy.** The energy per atom of `N = n + 1` atoms is at least that of the
condensate in `φ`, plus `Δ` for each atom outside, up to `η + w(0)/(2(N - 1))`. -/
theorem energy_ge_share (hw : IsPositiveType w) (hwm : Measurable w) {m : ℝ} (hm : 0 < m)
    (hV : ∀ x, 0 ≤ V x) (hφ : IsOneState V w φ) {Δ η : ℝ} (hg : HasGap m V w φ Δ η)
    (h : IsGas V Φ) (h1 : ∫ X, ‖Φ X‖ ^ 2 = 1) {j : Fin (n + 1)} (hj : 0 ≠ j) :
    oneBody m V φ + 1 / 2 * pairEnergy w φ + Δ * (1 - share φ Φ) - η - w 0 / (2 * n) ≤
      oneBodyAt m V 0 Φ + 1 / 2 * ∫ X, w (X 0 - X j) * ‖Φ X‖ ^ 2 := by
  have hn : 1 ≤ n := by have := j.2; have := Fin.val_ne_of_ne hj; simp at this; omega
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hφm : Measurable φ := hφ.diff.continuous.measurable
  have hL := isProbabilityMeasure_law h1
  have hR := isProbabilityMeasure_law hφ.norm
  -- the field of the condensate
  set U : Pos d → ℝ := fun x => ∫ y, w (x - y) ∂(law φ) with hU
  have hUm : Measurable U :=
    ((hwm.comp measurable_sub).stronglyMeasurable.integral_prod_right' (ν := law φ)).measurable
  have hUb : ∀ x, |U x| ≤ w 0 := fun x => by
    have h : ‖∫ y, w (x - y) ∂(law φ)‖ ≤ ∫ _, w 0 ∂(law φ) := norm_integral_le_of_norm_le
      (integrable_const (w 0)) (Eventually.of_forall fun y => hw.abs_le (x - y))
    simpa using h
  have hpair : ∀ f : Pos d → ℂ, Integrable (fun x => ‖f x‖ ^ 2) →
      pairing w φ f = ∫ x, U x * ‖f x‖ ^ 2 := fun f hf => by
    rw [pairing, Measure.volume_eq_prod,
      integral_prod_symm _ (integrable_pairing hwm hw.abs_le hφ.integrable hf)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hU]
    rw [integral_law hφm, ← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun y => by
      simp only [hw.symm x y]; ring)
  -- atoms against the cloud
  have h2 := atoms_ge hw hwm (L := law Φ) (Q := (law Φ).map fun X => X 0) (R := law φ)
    (fun a F hF => by
      rw [integral_marginal h.measurable 0 hF, integral_law h.measurable]
      exact integral_atom h F a 0) n
  rw [integral_pairs hw hwm h h1 hj, integral_marginal h.measurable 0 hUm] at h2
  have hD : ∫ z, w (z.1 - z.2) ∂((law φ).prod (law φ)) = pairEnergy w φ := by
    have i1 : Integrable (fun z : Pos d × Pos d => w (z.1 - z.2)) ((law φ).prod (law φ)) :=
      integrable_of_bdd (hwm.comp measurable_sub) fun z => hw.abs_le _
    rw [integral_prod _ i1, integral_law hφm, ← pairing_self, hpair φ hφ.integrable]
  rw [hD] at h2
  have hD0 : 0 ≤ pairEnergy w φ := by
    rw [← hD]; exact hw.integral_nonneg_self hwm (law φ)
  -- the atoms one by one
  have hBi : Integrable fun X : Fin (n + 1) → Pos d => U (X 0) * ‖Φ X‖ ^ 2 :=
    integrable_mul_density h.density (hUm.comp (measurable_pi_apply 0)) fun X => hUb _
  obtain ⟨b1, b2⟩ := integral_cons hBi
  obtain ⟨o1, o2⟩ := integral_oneBody_slice h m
  obtain ⟨p1, p2⟩ := integral_cons h.density
  have s1 := integrable_share hφ.isWave hφ.norm h
  have h3 := integral_mono_ae ((p1.const_mul (fieldEnergy m V w φ φ + Δ - η)).sub (s1.const_mul Δ))
    (o1.add b1) (by
      filter_upwards [ae_isWave_slice h] with Y hY
      have h4 := hg.wave hwm hw.abs_le hm hV hφ.isWave hY
      have e4 : fieldEnergy m V w φ (slice Φ Y) =
          oneBody m V (slice Φ Y) + ∫ x, U x * ‖slice Φ Y x‖ ^ 2 := by
        rw [fieldEnergy, hpair _ hY.density]
      rw [e4] at h4
      exact h4)
  simp only [Pi.add_apply, Pi.sub_apply] at h3
  rw [integral_sub (p1.const_mul _) (s1.const_mul Δ), integral_add o1 b1, integral_const_mul,
    integral_const_mul, p2, h1, o2, b2] at h3
  change (fieldEnergy m V w φ φ + Δ - η) * 1 - Δ * share φ Φ ≤ _ at h3
  rw [fieldEnergy, pairing_self] at h3
  set B := ∫ X, U (X 0) * ‖Φ X‖ ^ 2
  set W := ∫ X, w (X 0 - X j) * ‖Φ X‖ ^ 2
  set D := pairEnergy w φ
  push_cast at h2
  have h5 : B - 1 / 2 * D - w 0 / (2 * n) ≤ 1 / 2 * W := by
    have h6 : 0 ≤ (w 0 + n * W - 2 * n * B + n * D) * (n + 1) := by nlinarith
    have h7 := nonneg_of_mul_nonneg_left h6 (by linarith)
    have h8 : w 0 / (2 * n) * (2 * n) = w 0 := div_mul_cancel₀ _ (by positivity)
    nlinarith
  linarith

/-- **Nearly all atoms are in `φ`**, for every state of `N = n + 1` atoms with an energy per atom at
most `τ` above the lowest: the share outside is at most `(τ + η + w(0)/(2(N - 1)))/Δ`. -/
theorem one_sub_share_le (hw : IsPositiveType w) (hwm : Measurable w) {m : ℝ} (hm : 0 < m)
    (hV : ∀ x, 0 ≤ V x) (hφ : IsOneState V w φ) {Δ η : ℝ} (hΔ : 0 < Δ) (hg : HasGap m V w φ Δ η)
    (hn : 0 < n) (h : IsState V (fun x => w x / ((n + 1 : ℕ) - 1)) Φ) {τ : ℝ}
    (hE : manyEnergy m V (fun x => w x / ((n + 1 : ℕ) - 1)) Φ / (n + 1 : ℕ) ≤
      groundEnergy (n + 1) m V (fun x => w x / ((n + 1 : ℕ) - 1)) / (n + 1 : ℕ) + τ) :
    1 - share φ Φ ≤ (τ + η + w 0 / (2 * n)) / Δ := by
  have hij : (0 : Fin (n + 1)) ≠ Fin.last n := by
    intro h2; have := congrArg Fin.val h2; simp at this; omega
  have hN : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h1 := energy_ge_share hw hwm hm hV hφ hg h.isGas h.norm hij
  have h2 := (groundEnergy_bounds_positive hw hwm hm hV hn ⟨φ, hφ⟩).2
  have h3 := isHartreeBound_hartreeEnergy hwm hw.abs_le hm hV φ hφ
  rw [manyEnergy_eq (w := w) h.isGas m hij (by omega), mul_div_cancel_left₀ _ hN] at hE
  rw [le_div_iff₀ hΔ]
  linarith

end Share

/-! ## E. The gap from the levels of one atom -/

section Gap

variable {V w : Pos d → ℝ} (hw : IsPositiveType w) (hwm : Measurable w) {m : ℝ} (hm : 0 < m)
  (hV : ∀ x, 0 ≤ V x)

include hw hwm hm hV

/-- **A state close to the lowest Hartree energy is close to the ground state of its own field.** -/
theorem exists_field_minimiser (hne : ∃ ψ, IsOneState V w ψ) {η : ℝ} (hη : 0 < η) :
    ∃ φ, IsOneState V w φ ∧
      ∀ ψ, IsOneState V w ψ → fieldEnergy m V w φ φ ≤ fieldEnergy m V w φ ψ + η := by
  have hw0 := hw.zero_nonneg
  -- a small admixture `t`, and a state within `tη/2` of the infimum
  obtain ⟨t, ht0, ht1, ht⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ 2 * t * w 0 ≤ η / 2 := by
    refine ⟨min 1 (η / (4 * (w 0 + 1))), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
    have h1 : min 1 (η / (4 * (w 0 + 1))) ≤ η / (4 * (w 0 + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : 0 ≤ min 1 (η / (4 * (w 0 + 1))) := le_min zero_le_one (by positivity)
    nlinarith
  obtain ⟨ψ₀, h₀⟩ := hne
  obtain ⟨_, ⟨φ, hφ, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt
    (s := {E | ∃ ψ, IsOneState V w ψ ∧ oneBody m V ψ + 1 / 2 * pairEnergy w ψ = E})
    ⟨_, ψ₀, h₀, rfl⟩ (lt_add_of_pos_right (hartreeEnergy m V w) (by positivity : 0 < t * η / 2))
  refine ⟨φ, hφ, fun ψ hψ => ?_⟩
  have he := isHartreeBound_hartreeEnergy hwm hw.abs_le hm hV
  have hc1 : ‖((√(1 - t) : ℝ) : ℂ)‖ ^ 2 = 1 - t := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by linarith)]
  have hc2 : ‖((√t : ℝ) : ℂ)‖ ^ 2 = t := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt ht0.le]
  have h1 := mixture_ge hwm hw.abs_le hm he
    (f := ![fun x => ((√(1 - t) : ℝ) : ℂ) * φ x, fun x => ((√t : ℝ) : ℂ) * ψ x]) (by
      intro k
      fin_cases k
      · exact hφ.isWave.const_mul _
      · exact hψ.isWave.const_mul _)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, norm_const_mul_sq,
    integral_const_mul, hc1, hc2, hφ.norm, hψ.norm, oneBody_const_mul hφ.diff,
    oneBody_const_mul hψ.diff, pairing_const_mul] at h1
  have hsymm : pairing w ψ φ = pairing w φ ψ := by
    rw [pairing, pairing, Measure.volume_eq_prod, ← integral_prod_swap]
    exact integral_congr_ae (Eventually.of_forall fun z => by
      simp only [Prod.fst_swap, Prod.snd_swap, hw.symm z.2 z.1]; ring)
  have b1 := abs_pairing_le hw.abs_le hφ.integrable hφ.integrable
  have b2 := abs_pairing_le hw.abs_le hψ.integrable hψ.integrable
  have b3 := abs_pairing_le hw.abs_le hφ.integrable hψ.integrable
  simp only [hφ.norm, hψ.norm, mul_one, abs_le] at b1 b2 b3
  rw [hsymm] at h1
  rw [← pairing_self] at hlt
  rw [fieldEnergy, fieldEnergy]
  set A := pairing w φ φ
  set B := pairing w φ ψ
  set C := pairing w ψ ψ
  set a := oneBody m V φ
  set b := oneBody m V ψ
  have h2 : t * (a + A) ≤ t * (b + B + η) := by
    have h3 : t ^ 2 * (A - 2 * B + C) ≤ t ^ 2 * (4 * w 0) :=
      mul_le_mul_of_nonneg_left (by linarith [b1.2, b2.2, b3.1]) (sq_nonneg t)
    have h4 : t * (2 * t * w 0) ≤ t * (η / 2) := mul_le_mul_of_nonneg_left ht ht0.le
    nlinarith
  exact le_of_mul_le_mul_left h2 ht0

variable (hw0 : ∀ x, 0 ≤ w x) {g : Pos d → ℂ} (hg : IsOneState V w g) {q : ℝ} (hq : w 0 < q)
  (hgap : ∀ f, IsWave V f →
    oneBody m V g * (∫ x, ‖f x‖ ^ 2) + q * ((∫ x, ‖f x‖ ^ 2) - ‖overlap g f‖ ^ 2) ≤ oneBody m V f)

include hw0 hg hgap

/-- **A gap for one atom gives a gap in the mean field.** Let `g` be the ground state of `T + V`, with
every other level at least `q` higher. Then there are states `φ` with a gap `(q - w(0))/2`, up to any
`η > 0`. This says something if `q > w(0)`. -/
theorem exists_hasGap {η : ℝ} (hη : 0 < η) :
    ∃ φ, IsOneState V w φ ∧ HasGap m V w φ ((q - w 0) / 2) η := by
  obtain ⟨φ, hφ, hmin⟩ := exists_field_minimiser hw hwm hm hV ⟨g, hg⟩ (η := η / 3) (by positivity)
  refine ⟨φ, hφ, fun ψ hψ => ?_⟩
  set δ := η / 3 with hδ
  set E := oneBody m V g
  set μ := fieldEnergy m V w φ φ with hμ
  have hE0 : 0 ≤ E := oneBody_nonneg hm hV g
  -- no state is below `μ - δ`
  have hlow : ∀ f, IsWave V f → (μ - δ) * (∫ x, ‖f x‖ ^ 2) ≤ fieldEnergy m V w φ f := fun f hf => by
    have h1 : HasGap m V w φ 0 δ := fun ψ hψ => by linarith [hmin ψ hψ]
    have h2 := h1.wave hwm hw.abs_le hm hV hφ.isWave hf
    simpa using h2
  have hμg : μ ≤ E + w 0 + δ := by
    have h1 := hmin g hg
    have h2 := abs_pairing_le hw.abs_le hφ.integrable hg.integrable
    rw [hφ.norm, hg.norm, mul_one, mul_one] at h2
    rw [fieldEnergy] at h1
    linarith [(abs_le.1 h2).2]
  have hone : ∀ f, oneBody m V f ≤ fieldEnergy m V w φ f := fun f =>
    le_add_of_nonneg_right (pairing_nonneg hw0 φ f)
  -- a state orthogonal to `φ` is at least `q - δ` above `g`
  have horth : ∀ χ, IsWave V χ → ∫ x, ‖χ x‖ ^ 2 = 1 → overlap φ χ = 0 →
      E + q - δ ≤ fieldEnergy m V w φ χ := fun χ hχ h1 h2 => by
    set a := overlap g χ
    set b := -overlap g φ
    by_cases hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 0
    · have h3 := hgap χ hχ
      have h4 : ‖a‖ ^ 2 = 0 := by linarith [sq_nonneg ‖a‖, sq_nonneg ‖b‖]
      rw [h1, h4] at h3
      linarith [hone χ]
    · have hN : 0 < ‖a‖ ^ 2 + ‖b‖ ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hab)
      have hnorm : ∀ s t : ℂ, ∫ x, ‖s * φ x + t * χ x‖ ^ 2 = ‖s‖ ^ 2 + ‖t‖ ^ 2 := fun s t => by
        have h3 := overlap_add (hφ.isWave.comb hχ s t) hφ.isWave hχ s t
        have h4 : overlap (fun x => s * φ x + t * χ x) φ = (starRingEnd ℂ) s := by
          rw [← overlap_conj, overlap_add hφ.isWave hφ.isWave hχ, h2, overlap_self, hφ.norm]
          simp
        have h5 : overlap (fun x => s * φ x + t * χ x) χ = (starRingEnd ℂ) t := by
          rw [← overlap_conj, overlap_add hχ hφ.isWave hχ, ← overlap_conj φ χ, h2, overlap_self, h1]
          simp
        rw [h4, h5, Complex.mul_conj, Complex.mul_conj, overlap_self, Complex.normSq_eq_norm_sq,
          Complex.normSq_eq_norm_sq] at h3
        exact_mod_cast h3
      have h3 := fieldEnergy_unitary (m := m) hwm hw.abs_le hφ.isWave hφ.isWave hχ a b
      have h4 := hgap _ (hφ.isWave.comb hχ a b)
      have h5 : overlap g (fun x => a * φ x + b * χ x) = 0 := by
        rw [overlap_add hg.isWave hφ.isWave hχ]
        simp only [a, b]
        ring
      have h6 := hlow _ (hφ.isWave.comb hχ (-(starRingEnd ℂ) b) ((starRingEnd ℂ) a))
      rw [hnorm, norm_neg, RCLike.norm_conj, RCLike.norm_conj] at h6
      rw [h5, hnorm, norm_zero] at h4
      have h7 := hone fun x => a * φ x + b * χ x
      have h8 : (‖a‖ ^ 2 + ‖b‖ ^ 2) * (E + q - δ) ≤ (‖a‖ ^ 2 + ‖b‖ ^ 2) * fieldEnergy m V w φ χ := by
        nlinarith
      exact le_of_mul_le_mul_left h8 hN
  -- split `ψ` into its part along `φ` and the rest
  set a := overlap φ ψ with ha
  set r : Pos d → ℂ := fun x => 1 * ψ x + -a * φ x with hr
  have hrw : IsWave V r := hψ.isWave.comb hφ.isWave 1 (-a)
  have hr0 : overlap φ r = 0 := by
    rw [hr, overlap_add hφ.isWave hψ.isWave hφ.isWave, overlap_self, hφ.norm]
    simp [ha]
  have hrn : ∫ x, ‖r x‖ ^ 2 = 1 - ‖a‖ ^ 2 := by
    have h1 : overlap r r = overlap r ψ := by
      have h2 := overlap_add hrw hψ.isWave hφ.isWave 1 (-a)
      rw [← overlap_conj φ r, hr0, map_zero, mul_zero, add_zero, one_mul] at h2
      exact h2
    have h3 : overlap r ψ = 1 - a * (starRingEnd ℂ) a := by
      rw [← overlap_conj, hr, overlap_add hψ.isWave hψ.isWave hφ.isWave, overlap_self, hψ.norm,
        ← overlap_conj φ ψ, ← ha]
      simp only [Complex.ofReal_one, one_mul, neg_mul, map_add, map_neg, map_mul, map_one,
        Complex.conj_conj]
      ring
    rw [h3, overlap_self, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h1
    exact_mod_cast h1
  have hrE : (E + q - δ) * (∫ x, ‖r x‖ ^ 2) ≤ fieldEnergy m V w φ r := by
    set S := ∫ x, ‖r x‖ ^ 2 with hS
    have hS0 : 0 ≤ S := integral_nonneg fun x => sq_nonneg _
    rcases hS0.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]
      exact (oneBody_nonneg hm hV r).trans (hone r)
    · have hc : ‖(((√S)⁻¹ : ℝ) : ℂ)‖ ^ 2 = S⁻¹ := by
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hS0]
      have h2 := horth _ (hrw.const_mul (((√S)⁻¹ : ℝ) : ℂ)) (by
        simp only [norm_const_mul_sq, integral_const_mul, hc]
        exact inv_mul_cancel₀ h0.ne') (by rw [overlap_const_mul, hr0, mul_zero])
      rw [fieldEnergy_const_mul hrw.diff, hc, le_inv_mul_iff₀ h0] at h2
      rwa [mul_comm]
  -- the parallelogram law for the energy above `μ - δ`
  have h1 := fieldEnergy_unitary (m := m) hwm hw.abs_le hφ.isWave hψ.isWave
    (hφ.isWave.const_mul (-a)) 1 1
  have h2 := integral_norm_unitary hψ.isWave (hφ.isWave.const_mul (-a)) 1 1
  have h3 := hlow _ (hψ.isWave.comb (hφ.isWave.const_mul (-a)) (-(starRingEnd ℂ) 1)
    ((starRingEnd ℂ) 1))
  have e1 : (fun x => 1 * ψ x + 1 * (-a * φ x)) = r := by
    ext x; simp only [hr]; ring
  have e2 : ∫ x, ‖1 * ψ x + 1 * (-a * φ x)‖ ^ 2 = 1 - ‖a‖ ^ 2 := by
    rw [← hrn]; exact congrArg (fun f : Pos d → ℂ => ∫ x, ‖f x‖ ^ 2) e1
  have e3 : fieldEnergy m V w φ (fun x => -a * φ x) = ‖a‖ ^ 2 * μ := by
    rw [fieldEnergy_const_mul hφ.diff, norm_neg]
  have e4 : ∫ x, ‖-a * φ x‖ ^ 2 = ‖a‖ ^ 2 := by
    simp only [norm_const_mul_sq, integral_const_mul, hφ.norm, norm_neg, mul_one]
  rw [e1, e3] at h1
  rw [e2, e4, hψ.norm] at h2
  simp only [norm_one, one_pow] at h1 h2
  rw [hrn] at hrE
  have ha1 : ‖a‖ ^ 2 ≤ 1 := by
    have h4 := norm_overlap_sq_le hφ.isWave hψ.isWave
    rwa [hφ.norm, hψ.norm, mul_one] at h4
  have ha0 : 0 ≤ ‖a‖ ^ 2 := sq_nonneg _
  have h5 : (E + q - δ) * (1 - ‖a‖ ^ 2) ≥ (μ + (q - w 0) - 2 * δ) * (1 - ‖a‖ ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hδ0 : 0 < δ := by positivity
  have hη3 : η = 3 * δ := by rw [hδ]; ring
  rw [hη3]
  generalize fieldEnergy m V w φ
    (fun x => -(starRingEnd ℂ) 1 * ψ x + (starRingEnd ℂ) 1 * (-a * φ x)) = F' at h1 h3
  generalize ∫ x, ‖-(starRingEnd ℂ) 1 * ψ x + (starRingEnd ℂ) 1 * (-a * φ x)‖ ^ 2 = S' at h2 h3
  generalize ‖a‖ ^ 2 = s at h1 h2 hrE ha1 ha0 h5 ⊢
  have hS' : S' = 1 + 3 * s := by linarith
  rw [hS'] at h3
  have h6 : δ * s ≤ δ * 1 := mul_le_mul_of_nonneg_left ha1 hδ0.le
  have h7 : 0 ≤ δ * s := mul_nonneg hδ0.le ha0
  linarith

include hq in
/-- **Nearly all atoms are in one state.** For every `ε > 0` there is a state `φ`, the same for all
numbers of atoms, such that `φ` holds a share of at least `1 - ε` of the atoms, in every state of
sufficiently many atoms whose energy per atom is sufficiently close to the lowest. -/
theorem exists_condensate {ε : ℝ} (hε : 0 < ε) : ∃ φ, IsOneState V w φ ∧ ∃ τ > 0, ∃ N₀ : ℕ,
    ∀ n ≥ N₀, ∀ Φ : (Fin (n + 1) → Pos d) → ℂ, IsState V (fun x => w x / ((n + 1 : ℕ) - 1)) Φ →
      manyEnergy m V (fun x => w x / ((n + 1 : ℕ) - 1)) Φ / (n + 1 : ℕ) ≤
        groundEnergy (n + 1) m V (fun x => w x / ((n + 1 : ℕ) - 1)) / (n + 1 : ℕ) + τ →
      1 - ε ≤ share φ Φ := by
  have hΔ : 0 < (q - w 0) / 2 := by linarith
  set κ := ε * ((q - w 0) / 2) / 3 with hκ
  have hκ0 : 0 < κ := by positivity
  obtain ⟨φ, hφ, h⟩ := exists_hasGap hw hwm hm hV hw0 hg hgap hκ0
  have ht : Tendsto (fun n : ℕ => w 0 / (2 * (n : ℝ))) atTop (𝓝 0) :=
    (Tendsto.const_mul_atTop two_pos tendsto_natCast_atTop_atTop).const_div_atTop _
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hκ0))
  refine ⟨φ, hφ, κ, hκ0, max N₀ 1, fun n hn Φ hΦ hE => ?_⟩
  have h1 := one_sub_share_le hw hwm hm hV hφ hΔ h
    (lt_of_lt_of_le one_pos ((le_max_right _ _).trans hn)) hΦ hE
  have h2 := hN₀ n ((le_max_left _ _).trans hn)
  have h3 : (κ + κ + w 0 / (2 * n)) / ((q - w 0) / 2) ≤ ε := by
    rw [div_le_iff₀ hΔ]
    have : ε * ((q - w 0) / 2) = 3 * κ := by rw [hκ]; ring
    linarith
  linarith

end Gap

end PhyslibColdAtoms.ManyAtoms
