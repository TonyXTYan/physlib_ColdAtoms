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
* `translated_pair_local` controls weight and mismatch given an error
  bound on the paired region and the integrated reference discrepancy.
* `translated_pair_integral` uses the global settling estimate.
* `translated_pair_bounds` specialises to a uniform reference error.
* `kickWindow_pair` bounds this weight below and the mismatch between the
  two amplitudes above for the actual finite-time scattering state.

## Hypotheses

The reference is the radial shell scattered by the unit hard sphere.
The local estimate assumes an integrated error on both input regions.
The global estimate uses the input tolerance of `TranslatedShell` and
time at least 10⁸. The central window uses the interval from 10⁸ to 10⁹.
Weight and squared mismatch are unnormalised.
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

-- Retain a fraction A/(A+1) of each reference weight and charge the
-- squared error A times.
private lemma branch_lower (u c : ℂ) {L A : ℝ} (hA : 0 < A) (hc : L ≤ ‖c‖ ^ 2) :
    A / (A + 1) * L ≤ ‖u‖ ^ 2 + A * ‖u - c‖ ^ 2 := by
  have h := norm_le_norm_add_norm_sub' c u
  rw [norm_sub_rev] at h
  have h' := hc.trans (pow_le_pow_left₀ (norm_nonneg _) h 2)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h' hA.le, sq_nonneg (‖u‖ - A * ‖u - c‖)]

-- A larger B lowers the coefficient of the reference error.
private lemma three_errors (u v c d : ℂ) {B : ℝ} (hB : 0 < B) :
    ‖u - v‖ ^ 2 ≤ 2 * (1 + B) * (‖u - c‖ ^ 2 + ‖v - d‖ ^ 2) +
      (1 + 1 / B) * ‖c - d‖ ^ 2 := by
  have h : ‖u - v‖ ≤ ‖u - c‖ + ‖v - d‖ + ‖c - d‖ := by
    linarith only [norm_sub_le_norm_sub_add_norm_sub u c v,
      norm_sub_le_norm_sub_add_norm_sub c d v, norm_sub_rev d v]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) hB.le,
    mul_nonneg (show 0 ≤ B * (1+B) by positivity) (sq_nonneg (‖u - c‖ - ‖v - d‖)),
    sq_nonneg (B * (‖u - c‖ + ‖v - d‖) - ‖c - d‖)]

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

/-- The squared reference mismatch is integrable over all labels. -/
lemma integrable_reference_defect (t : ℝ) :
    Integrable (fun k => ‖shellReference t k - shellReference t (k + kickQ)‖ ^ 2) := by
  have hy := shellReference_memLp t
  have hz := hy.comp_measurePreserving (measurePreserving_add_right volume kickQ)
  exact (hy.sub hz).integrable_norm_pow two_ne_zero

/-- On a measurable selection, a lower bound L on each reference weight
and a squared error bound on the two input regions suffice. Increasing a or b retains more
reference weight or charges less for mismatch at the expense of sensitivity
to finite flight and preparation errors. -/
theorem translated_pair_local {W : Set Space3} (hm : MeasurableSet W)
    (hs : W ⊆ transverseRegion) {x : SquareIntegrable} {t ε : ℝ}
    (he : (∫ k in pairedRegion W, ‖x k - shellReference t k‖ ^ 2) ≤ ε)
    {L a b : ℝ} (hl : ∀ k ∈ W, L ≤ ‖shellBeam k‖ ^ 2 ∧ L ≤ ‖shellBeam (k + kickQ)‖ ^ 2)
    (ha : 0 < a) (hb : 0 < b) :
    2 * (a / (a+1)) * L * volume.real W - a * ε ≤ pairedWeight W x ∧
    (∫ k in W, kickDefect x k) ≤ 2 * (1+b) * ε +
      (1+1/b) * (∫ k in W, ‖shellReference t k - shellReference t (k + kickQ)‖ ^ 2) := by
  let y := shellReference t
  have hy := shellReference_memLp t
  let E := fun k => ‖x k - y k‖ ^ 2
  let F := fun k => E k + E (k + kickQ)
  have hi : Integrable E := ((Lp.memLp x).sub hy).integrable_norm_pow two_ne_zero
  have hj := (measurePreserving_add_right volume kickQ).integrable_comp_of_integrable hi
  have hf : Integrable F := hi.add hj
  have hF : (∫ k in W, F k) ≤ ε := by
    unfold F
    rw [integral_pairedRegion hm hs hi]
    exact he
  have hv := ((measure_mono hs).trans_lt volume_transverseRegion_lt_top).ne
  constructor
  · let B := 2 * (a / (a+1)) * L
    have h : (∫ _ in W, B) ≤ ∫ k in W, kickInput x k + a * F k := by
      refine setIntegral_mono_on (integrableOn_const hv)
        (((integrable_kickInput x).add (hf.const_mul a)).integrableOn) hm ?_
      intro k hk
      obtain ⟨h₁, h₂⟩ := hl k hk
      have low (j : Space3) (hr : L ≤ ‖shellBeam j‖ ^ 2) :
          a / (a+1) * L ≤ ‖x j‖ ^ 2 + a * ‖x j - y j‖ ^ 2 := by
        apply branch_lower _ _ ha
        rwa [show ‖y j‖ = ‖shellBeam j‖ from norm_shellReference t j]
      change B ≤ kickInput x k + a * F k
      dsimp only [B, kickInput, F, E]
      linarith only [low k h₁, low (k + kickQ) h₂]
    rw [setIntegral_const, smul_eq_mul, integral_add (integrable_kickInput x).integrableOn
      (hf.const_mul a).integrableOn, integral_const_mul] at h
    change B * volume.real W - a * ε ≤ pairedWeight W x
    rw [mul_comm B, sub_le_iff_le_add]
    exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hF ha.le))
  · let R := fun k => ‖y k - y (k + kickQ)‖ ^ 2
    have hr : Integrable R := integrable_reference_defect t
    have h : (∫ k in W, kickDefect x k) ≤ ∫ k in W,
        2 * (1+b) * F k + (1+1/b) * R k :=
      setIntegral_mono_on (integrable_kickDefect x).integrableOn
        (((hf.const_mul _).add (hr.const_mul _)).integrableOn) hm
        (fun k _ => three_errors (x k) (x (k + kickQ)) (y k) (y (k + kickQ)) hb)
    rw [integral_add (hf.const_mul _).integrableOn (hr.const_mul _).integrableOn,
      integral_const_mul, integral_const_mul] at h
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_left hF (by positivity)) le_rfl)

/-- The global squared settling error controls that on any subset. -/
lemma translated_error_on (W : Set Space3) {t : ℝ} (ht : 100000000 ≤ t)
    {g : SquareIntegrable} (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) :
    (∫ k in W, ‖sphereMeasurement t g k - shellReference t k‖ ^ 2) ≤ 2 / 10 ^ 18 := by
  obtain ⟨hy, he⟩ := translated_settling ht hg
  have hi := ((Lp.memLp (sphereMeasurement t g)).sub hy).integrable_norm_pow two_ne_zero
  exact (setIntegral_le_integral hi (ae_of_all _ fun _ => sq_nonneg _)).trans he

/-- From time 10⁸ the global allowance for the two input errors gives
weight and mismatch bounds for any measurable selection in the first ball. -/
theorem translated_pair_integral {W : Set Space3} (hm : MeasurableSet W)
    (hs : W ⊆ transverseRegion) {t : ℝ} (ht : 100000000 ≤ t)
    {g : SquareIntegrable} (hg : ‖g - shellInput‖ ≤ 1 / 1000000000)
    {L a b : ℝ} (hl : ∀ k ∈ W, L ≤ ‖shellBeam k‖ ^ 2 ∧ L ≤ ‖shellBeam (k + kickQ)‖ ^ 2)
    (ha : 0 < a) (hb : 0 < b) :
    let x := sphereMeasurement t g
    2 * (a / (a+1)) * L * volume.real W - a * (2 / 10 ^ 18) ≤ pairedWeight W x ∧
    (∫ k in W, kickDefect x k) ≤ 2 * (1+b) * (2 / 10 ^ 18) +
      (1+1/b) * (∫ k in W, ‖shellReference t k - shellReference t (k + kickQ)‖ ^ 2) := by
  exact translated_pair_local hm hs (translated_error_on _ ht hg) hl ha hb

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
  have hl (k : Space3) (hk : k ∈ W) := transverse_kick_norm (hs hk)
  obtain ⟨hw, hd⟩ := translated_pair_integral hm hs ht hg
    (fun k hk => ⟨shellBeam_sq_lower (hl k hk).1, shellBeam_sq_lower (hl k hk).2⟩)
    (a := 99) (b := 5) (by norm_num) (by norm_num)
  have hv := ((measure_mono hs).trans_lt volume_transverseRegion_lt_top).ne
  have h : (∫ k in W, ‖shellReference t k - shellReference t (k + kickQ)‖ ^ 2) ≤
      ∫ _ in W, ε ^ 2 :=
    setIntegral_mono_on (integrable_reference_defect t).integrableOn (integrableOn_const hv)
      hm (fun k hk => pow_le_pow_left₀ (norm_nonneg _) (href k hk) 2)
  rw [setIntegral_const, smul_eq_mul] at h
  exact ⟨by linarith only [hw], by linarith only [hd, h]⟩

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
