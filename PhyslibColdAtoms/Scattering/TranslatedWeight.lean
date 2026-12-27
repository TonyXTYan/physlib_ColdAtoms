/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.TranslatedShell

/-!
# Momentum weight of a pair of translated windows

## Overview

The two windows are disjoint and have equal volume. Both stations can
test membership in their union locally when the two momenta are opposite.
A local filter must preserve coherence between corresponding modes.

## Key results

* `pairedWeight_union` identifies the admission numerator for any
  measurable selection in the first ball and its translate.
* `translated_pair_bounds` controls the weight and mismatch of the actual
  state using the selection volume and a uniform reference error.
* `kickWindow_pair` bounds this weight below and the mismatch between the
  two amplitudes above for the actual finite-time scattering state.

## Hypotheses

The unit hard sphere and input tolerance of `TranslatedShell`. The general
estimate applies from time 10⁸ whenever the reference mismatch bound holds.
The central window uses the interval from 10⁸ to 10⁹. Weight and squared
mismatch are unnormalised.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory LongTail

/-- Either input of the splitter on Alice's side. Bob uses the negative of this set. -/
noncomputable def kickUnion : Set Space3 := kickWindow ∪ (fun k => k + kickQ) '' kickWindow

/-- The local tests agree for opposite momenta, including outside both windows. -/
theorem kick_flags (k : Space3) : -(-k) ∈ kickUnion ↔ k ∈ kickUnion := by rw [neg_neg]

/-- Total weight of the two input modes for a given offset. -/
noncomputable def kickInput (x : SquareIntegrable) (k : Space3) : ℝ :=
  ‖x k‖ ^ 2 + ‖x (k + kickQ)‖ ^ 2

/-- Unnormalised probability of admission by both stations. -/
noncomputable def kickWeight (x : SquareIntegrable) : ℝ := ∫ k in kickWindow, kickInput x k

/-- The complex amplitude mismatch includes relative phase. -/
noncomputable def kickDefect (x : SquareIntegrable) (k : Space3) : ℝ :=
  ‖x k - x (k + kickQ)‖ ^ 2

private lemma shift_embedding : MeasurableEmbedding (fun k : Space3 => k + kickQ) :=
  (Homeomorph.addRight kickQ).measurableEmbedding

/-- The two input regions determined by a selection of first labels. -/
noncomputable def pairedRegion (W : Set Space3) : Set Space3 :=
  W ∪ (fun k => k + kickQ) '' W

/-- Integrated weight of both branches labelled by the first selection. -/
noncomputable def pairedWeight (W : Set Space3) (x : SquareIntegrable) : ℝ :=
  ∫ k in W, kickInput x k

/-- Membership in the two translated inputs is measurable. -/
lemma measurableSet_pairedRegion {W : Set Space3} (hm : MeasurableSet W) :
    MeasurableSet (pairedRegion W) :=
  hm.union (shift_embedding.measurableSet_image' hm)

/-- Membership in either central window is measurable. -/
lemma measurableSet_kickUnion : MeasurableSet kickUnion :=
  measurableSet_pairedRegion measurableSet_kickWindow

/-- Integrability of the sum of the input weights. -/
lemma integrable_kickInput (x : SquareIntegrable) : Integrable (kickInput x) := by
  have hw : MemLp (fun k => x (k + kickQ)) 2 volume :=
    (Lp.memLp x).comp_measurePreserving (measurePreserving_add_right volume kickQ)
  exact integrable_weight (Lp.memLp x) hw

/-- Integrability of the branch discrepancy. -/
lemma integrable_kickDefect (x : SquareIntegrable) : Integrable (kickDefect x) :=
  ((Lp.memLp x).sub ((Lp.memLp x).comp_measurePreserving
    (measurePreserving_add_right volume kickQ))).integrable_norm_pow two_ne_zero

/-- Integrate over both disjoint branches using their common label. -/
lemma integral_pairedRegion {W : Set Space3} (hm : MeasurableSet W)
    (hs : W ⊆ transverseRegion) {f : Space3 → ℝ} (hi : Integrable f) :
    (∫ k in W, f k + f (k + kickQ)) = ∫ k in pairedRegion W, f k := by
  have hd : Disjoint W ((fun k => k + kickQ) '' W) := by
    refine transverseRegion_disjoint.mono hs ?_
    rintro _ ⟨k, hk, rfl⟩
    exact transverse_kick (hs hk)
  have h := measurePreserving_add_right volume kickQ
  have hj := h.integrable_comp_of_integrable hi
  change (∫ k in W, f k + (f ∘ fun j => j + kickQ) k) = ∫ k in pairedRegion W, f k
  rw [pairedRegion, integral_add hi.integrableOn hj.integrableOn,
    setIntegral_union hd (shift_embedding.measurableSet_image' hm) hi.integrableOn hi.integrableOn]
  exact congrArg ((∫ k in W, f k) + ·) (h.setIntegral_image_emb shift_embedding f W).symm

/-- Translation counts each admitted momentum exactly once. -/
theorem pairedWeight_union {W : Set Space3} (hm : MeasurableSet W)
    (hs : W ⊆ transverseRegion) (x : SquareIntegrable) :
    pairedWeight W x = ∫ k in pairedRegion W, ‖x k‖ ^ 2 :=
  integral_pairedRegion hm hs ((Lp.memLp x).integrable_norm_pow two_ne_zero)

/-- The same identity for the original central window. -/
theorem kickWeight_union (x : SquareIntegrable) :
    kickWeight x = ∫ k in kickUnion, ‖x k‖ ^ 2 :=
  pairedWeight_union measurableSet_kickWindow kickWindow_subset x

-- Retain 99% of each reference weight and charge the squared error 99 times.
private lemma branch_lower (a c : ℂ) (hc : ((15 / 16 : ℝ) ^ 3) ^ 2 ≤ ‖c‖ ^ 2) :
    0.99 * ((15 / 16 : ℝ) ^ 3) ^ 2 ≤ ‖a‖ ^ 2 + 99 * ‖a - c‖ ^ 2 := by
  have h := norm_le_norm_add_norm_sub' c a
  rw [norm_sub_rev] at h
  nlinarith only [hc, pow_le_pow_left₀ (norm_nonneg _) h 2, sq_nonneg (‖a‖ - 99 * ‖a - c‖)]

-- Give the small integrated errors a larger coefficient so that the
-- uniform reference bound enters with a coefficient close to one.
private lemma three_errors (a b c d : ℂ) {ε : ℝ} (h : ‖c - d‖ ≤ ε) :
    ‖a - b‖ ^ 2 ≤ 12 * (‖a - c‖ ^ 2 + ‖b - d‖ ^ 2) + 1.2 * ε ^ 2 := by
  have h' : ‖a - b‖ ≤ ‖a - c‖ + ‖b - d‖ + ε := by
    linarith only [norm_sub_le_norm_sub_add_norm_sub a c b,
      norm_sub_le_norm_sub_add_norm_sub c d b, norm_sub_rev d b, h]
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h' 2,
    sq_nonneg (‖a - c‖ - ‖b - d‖), sq_nonneg (5 * (‖a - c‖ + ‖b - d‖) - ε)]

/-- With the stated input tolerance the full weight stays below 0.07 at every time. -/
theorem sphereMeasurement_weight_le (t : ℝ) {g : SquareIntegrable}
    (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) : ‖sphereMeasurement t g‖ ^ 2 ≤ 0.07 := by
  let S := hardSphere 1 (by norm_num)
  have hx : ‖sphereMeasurement t g‖ = ‖g‖ := norm_measuredFlight S.core_lt_ofShortRange
    S.tail_ofShortRange (by norm_num : (0 : ℝ) < 1) t g
  have hz : ‖shellInput‖ ≤ 0.2615 := by
    nlinarith only [shellInput_sq, Real.pi_lt_d2, norm_nonneg shellInput]
  have hx' : ‖sphereMeasurement t g‖ ≤ 0.262 := by
    linarith only [hx, norm_sub_norm_le g shellInput, hg, hz]
  exact (pow_le_pow_left₀ (norm_nonneg _) hx' 2).trans (by norm_num)

private lemma pair_bounds_of_close {W : Set Space3} (hm : MeasurableSet W)
    (hs : W ⊆ transverseRegion) {t : ℝ} (x : SquareIntegrable)
    (hy : MemLp (shellReference t) 2 volume)
    (he : (∫ k, ‖x k - shellReference t k‖ ^ 2) ≤ 2 / 10 ^ 18)
    {ε : ℝ} (href : ∀ k ∈ W, ‖shellReference t k - shellReference t (k + kickQ)‖ ≤ ε) :
    1.98 * ((15 / 16 : ℝ) ^ 3) ^ 2 * volume.real W - 99 * (2 / 10 ^ 18) ≤ pairedWeight W x ∧
    (∫ k in W, kickDefect x k) ≤ 12 * (2 / 10 ^ 18) + 1.2 * ε ^ 2 * volume.real W := by
  let y := shellReference t
  let E := fun k => ‖x k - y k‖ ^ 2
  let F := fun k => E k + E (k + kickQ)
  have hi : Integrable E := ((Lp.memLp x).sub hy).integrable_norm_pow two_ne_zero
  have hj := (measurePreserving_add_right volume kickQ).integrable_comp_of_integrable hi
  have hf : Integrable F := hi.add hj
  have hF : (∫ k in W, F k) ≤ 2 / 10 ^ 18 := by
    unfold F
    rw [integral_pairedRegion hm hs hi]
    exact (setIntegral_le_integral hi (ae_of_all _ fun _ => sq_nonneg _)).trans he
  have hv := ((measure_mono hs).trans_lt volume_transverseRegion_lt_top).ne
  constructor
  · let B := 1.98 * ((15 / 16 : ℝ) ^ 3) ^ 2
    have h : (∫ _ in W, B) ≤ ∫ k in W, kickInput x k + 99 * F k := by
      refine setIntegral_mono_on (integrableOn_const hv)
        (((integrable_kickInput x).add (hf.const_mul 99)).integrableOn) hm ?_
      intro k hk
      obtain ⟨ha, hb⟩ := transverse_kick_norm (hs hk)
      have low (j : Space3) (hr : |‖j‖ - 1 / 4| ≤ 1 / 32) :
          0.99 * ((15 / 16 : ℝ) ^ 3) ^ 2 ≤ ‖x j‖ ^ 2 + 99 * ‖x j - y j‖ ^ 2 := by
        apply branch_lower
        rw [show ‖y j‖ = ‖shellBeam j‖ from norm_shellReference t j]
        exact shellBeam_sq_lower hr
      change B ≤ kickInput x k + 99 * F k
      dsimp only [B, kickInput, F, E]
      linarith only [low k ha, low (k + kickQ) hb]
    rw [setIntegral_const, smul_eq_mul, integral_add (integrable_kickInput x).integrableOn
      (hf.const_mul 99).integrableOn, integral_const_mul] at h
    change B * volume.real W - 99 * (2 / 10 ^ 18) ≤ pairedWeight W x
    rw [mul_comm B, sub_le_iff_le_add]
    exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hF (by norm_num)))
  · have hc : IntegrableOn (fun _ : Space3 => 1.2 * ε ^ 2) W := integrableOn_const hv
    have h : (∫ k in W, kickDefect x k) ≤ ∫ k in W, 12 * F k + 1.2 * ε ^ 2 := by
      exact setIntegral_mono_on (integrable_kickDefect x).integrableOn
        ((hf.const_mul 12).integrableOn.add hc) hm
        (fun k hk => three_errors (x k) (x (k + kickQ)) (y k) (y (k + kickQ)) (href k hk))
    rw [integral_add (hf.const_mul 12).integrableOn hc, integral_const_mul, setIntegral_const,
      smul_eq_mul] at h
    change (∫ k in W, kickDefect x k) ≤ _
    linarith only [h, hF]

/-- For a measurable set of first inputs the two branch errors draw on
one global squared error bound, since the translated inputs are disjoint.
The pointwise bound ε is required only for the reference amplitudes. -/
theorem translated_pair_bounds {W : Set Space3} (hm : MeasurableSet W)
    (hs : W ⊆ transverseRegion) {t : ℝ} (ht : 100000000 ≤ t)
    {g : SquareIntegrable} (hg : ‖g - shellInput‖ ≤ 1 / 1000000000)
    {ε : ℝ} (href : ∀ k ∈ W, ‖shellReference t k - shellReference t (k + kickQ)‖ ≤ ε) :
    let x := sphereMeasurement t g
    1.98 * ((15 / 16 : ℝ) ^ 3) ^ 2 * volume.real W - 99 * (2 / 10 ^ 18) ≤ pairedWeight W x ∧
    (∫ k in W, kickDefect x k) ≤ 12 * (2 / 10 ^ 18) + 1.2 * ε ^ 2 * volume.real W := by
  obtain ⟨hy, he⟩ := translated_settling ht hg
  exact pair_bounds_of_close hm hs (sphereMeasurement t g) hy he href

/-- Both weights are retained. The mismatch costs at most four parts in a
thousand of the joint weight, also for perturbations without radial symmetry. -/
theorem kickWindow_pair {t : ℝ} (ht : 100000000 ≤ t) (hu : t ≤ 1000000000)
    {g : SquareIntegrable} (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) :
    let x := sphereMeasurement t g
    48 / 10 ^ 16 ≤ kickWeight x ∧
      (∫ k in kickWindow, kickDefect x k) ≤ 0.004 * kickWeight x ∧
      ‖x‖ ^ 2 ≤ 0.07 := by
  obtain ⟨hw, hd⟩ := translated_pair_bounds measurableSet_kickWindow kickWindow_subset ht hg
    (fun _ hk => translated_reference (by linarith) hu hk)
  rw [kickWindow_volume] at hw hd
  change _ ≤ kickWeight (sphereMeasurement t g) at hw
  exact ⟨by linarith only [hw], by linarith only [hw, hd], sphereMeasurement_weight_le t hg⟩

end PhyslibColdAtoms.Scattering
