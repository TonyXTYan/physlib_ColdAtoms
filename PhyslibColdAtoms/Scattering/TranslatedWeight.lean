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

* `kickWeight_union` identifies the probability numerator for admission
  with the squared norm integrated over the two windows.
* `kickWindow_pair` bounds this weight below and the mismatch between the
  two amplitudes above for the actual finite-time scattering state.

## Hypotheses

The same unit hard sphere, input tolerance and flight times as in
`TranslatedShell`. Weight and squared mismatch are unnormalised.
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

/-- Membership in either window is measurable. -/
lemma measurableSet_kickUnion : MeasurableSet kickUnion :=
  measurableSet_kickWindow.union (shift_embedding.measurableSet_image' measurableSet_kickWindow)

/-- Integrability of the sum of the input weights. -/
lemma integrable_kickInput (x : SquareIntegrable) : Integrable (kickInput x) := by
  have hw : MemLp (fun k => x (k + kickQ)) 2 volume :=
    (Lp.memLp x).comp_measurePreserving (measurePreserving_add_right volume kickQ)
  exact integrable_weight (Lp.memLp x) hw

/-- Integrability of the branch discrepancy. -/
lemma integrable_kickDefect (x : SquareIntegrable) : Integrable (kickDefect x) :=
  ((Lp.memLp x).sub ((Lp.memLp x).comp_measurePreserving
    (measurePreserving_add_right volume kickQ))).integrable_norm_pow two_ne_zero

/-- Translation gives each momentum in the union exactly one contribution. -/
theorem kickWeight_union (x : SquareIntegrable) :
    kickWeight x = ∫ k in kickUnion, ‖x k‖ ^ 2 := by
  let f := fun k : Space3 => ‖x k‖ ^ 2
  have hi : Integrable f := (Lp.memLp x).integrable_norm_pow two_ne_zero
  have h := measurePreserving_add_right volume kickQ
  have hj := h.integrable_comp_of_integrable hi
  change (∫ k in kickWindow, f k + (f ∘ fun j => j + kickQ) k) = ∫ k in kickUnion, f k
  unfold kickUnion
  rw [integral_add hi.integrableOn hj.integrableOn,
    setIntegral_union kickWindow_disjoint (shift_embedding.measurableSet_image'
      measurableSet_kickWindow) hi.integrableOn hi.integrableOn]
  exact congrArg ((∫ k in kickWindow, f k) + ·)
    (h.setIntegral_image_emb shift_embedding f kickWindow).symm

private lemma three_errors (a b c d : ℂ) (h : ‖c - d‖ ≤ 0.011) :
    ‖a - b‖ ^ 2 ≤ 3 * (‖a - c‖ ^ 2 + ‖b - d‖ ^ 2 + 0.011 ^ 2) := by
  have h' : ‖a - b‖ ≤ ‖a - c‖ + ‖b - d‖ + 0.011 := by
    linarith only [norm_sub_le_norm_sub_add_norm_sub a c b,
      norm_sub_le_norm_sub_add_norm_sub c d b, norm_sub_rev d b, h]
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h' 2,
    sq_nonneg (‖a - c‖ - ‖b - d‖), sq_nonneg (‖a - c‖ - 0.011), sq_nonneg (‖b - d‖ - 0.011)]

set_option maxHeartbeats 600000 in
/-- Both weights are retained. The mismatch costs at most four parts in a
thousand of the joint weight, also for perturbations without radial symmetry. -/
theorem kickWindow_pair {t : ℝ} (ht : 100000000 ≤ t) (hu : t ≤ 1000000000)
    {g : SquareIntegrable} (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) :
    let x := sphereMeasurement t g
    48 / 10 ^ 16 ≤ kickWeight x ∧
      (∫ k in kickWindow, kickDefect x k) ≤ 0.004 * kickWeight x ∧
      ‖x‖ ^ 2 ≤ 0.07 := by
  let x := sphereMeasurement t g
  let y := shellReference t
  let E := fun k => ‖x k - y k‖ ^ 2
  obtain ⟨hy, he⟩ := translated_settling ht hg
  have hi : Integrable E := ((Lp.memLp x).sub hy).integrable_norm_pow two_ne_zero
  have hE : (∫ k in kickWindow, E k) ≤ 2 / 10 ^ 18 :=
    (setIntegral_le_integral hi (ae_of_all _ fun _ => sq_nonneg _)).trans he
  have hw : 48 / 10 ^ 16 ≤ kickWeight x := by
    have h : (∫ k in kickWindow, ‖shellBeam k‖ ^ 2) ≤
        ∫ k in kickWindow, 2 * (kickInput x k + E k) := by
      refine setIntegral_mono_on shellBeam_isPacket.integrable_norm_sq.integrableOn
        (((integrable_kickInput x).add hi).const_mul 2).integrableOn measurableSet_kickWindow ?_
      intro k _
      have ha := norm_le_norm_add_norm_sub' (y k) (x k)
      rw [norm_sub_rev] at ha
      rw [← norm_shellReference t k]
      change ‖y k‖ ^ 2 ≤ 2 * ((‖x k‖ ^ 2 + ‖x (k + kickQ)‖ ^ 2) + ‖x k - y k‖ ^ 2)
      nlinarith only [pow_le_pow_left₀ (norm_nonneg _) ha 2, sq_nonneg ‖x (k + kickQ)‖,
        sq_nonneg (‖x k‖ - ‖x k - y k‖)]
    rw [integral_const_mul, integral_add (integrable_kickInput x).integrableOn hi.integrableOn] at h
    unfold kickWeight
    linarith only [h, kickWindow_weight, hE]
  refine ⟨hw, ?_, ?_⟩
  · have h := measurePreserving_add_right volume kickQ
    have hj := h.integrable_comp_of_integrable hi
    simp only [Function.comp_def] at hj
    have hF : (∫ k in kickWindow, E (k + kickQ)) ≤ 2 / 10 ^ 18 :=
      (setIntegral_le_integral hj (ae_of_all _ fun _ => sq_nonneg _)).trans
        ((h.integral_comp shift_embedding E).le.trans he)
    have hv : volume kickWindow ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono kickWindow_subset) volume_transverseRegion_lt_top).ne
    have hc : IntegrableOn (fun _ : Space3 => (0.011 : ℝ) ^ 2) kickWindow := integrableOn_const hv
    have hle : (∫ k in kickWindow, kickDefect x k) ≤
        ∫ k in kickWindow, 3 * (E k + E (k + kickQ) + 0.011 ^ 2) := by
      exact setIntegral_mono_on (integrable_kickDefect x).integrableOn
        (((hi.add hj).integrableOn.add hc).const_mul 3) measurableSet_kickWindow
        (fun _ hk => three_errors _ _ _ _ (translated_reference (by linarith) hu hk))
    have hadd := hi.add hj
    simp only [Pi.add_def] at hadd
    rw [integral_const_mul, integral_add hadd.integrableOn hc,
      integral_add hi.integrableOn hj.integrableOn, setIntegral_const, smul_eq_mul,
      kickWindow_volume] at hle
    change (∫ k in kickWindow, kickDefect x k) ≤ 0.004 * kickWeight x
    linarith only [hle, hw, hE, hF]
  · let S := hardSphere 1 (by norm_num)
    have hx : ‖x‖ = ‖g‖ := norm_measuredFlight S.core_lt_ofShortRange S.tail_ofShortRange
      (by norm_num : (0 : ℝ) < 1) t g
    have hz : ‖shellInput‖ ≤ 0.2615 := by
      nlinarith only [shellInput_sq, Real.pi_lt_d2, norm_nonneg shellInput]
    have hx' : ‖x‖ ≤ 0.262 := by linarith only [hx, norm_sub_norm_le g shellInput, hg, hz]
    exact (pow_le_pow_left₀ (norm_nonneg _) hx' 2).trans (by norm_num)

end PhyslibColdAtoms.Scattering
