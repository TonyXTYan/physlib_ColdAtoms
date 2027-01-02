/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.StripOverlap

/-!
# Joint and one-sided probabilities for moving pairs

## Overview

The outgoing reference has amplitude at most one. A local upper bound
on its weight and an integrated squared error bound limit how much
probability the thin boundary regions can carry. In the shared region,
the paired amplitudes still obey the original comparison. All weights
refer to the relative momentum after the flight.

## Key results

* `boostedWeight_upper_local` uses the error on both translated inputs.
* `boostedWeight_upper_scaled` allows a trade between volume and
  scattering error when estimating the weight of a boundary region.
* `boostedWeight_upper` bounds the two-branch weight on a measurable
  set of relative labels by its volume and the scattering error.
* `KickSelection.central_budget` bounds joint admission, the squared
  amplitude mismatch and one-sided admission for one strip.
* `KickSelection.strips_budget` gives the corresponding bounds across
  all 901 strips at the design time.

## Hypotheses

The local upper bound requires an integrated error on the input regions.
The moving-pair estimates use unit masses, a unit hard sphere and ℏ = 1.
In each total-momentum sector the relative input is within 10⁻⁹ in
absolute L² norm of the correlated shell. No pointwise density bound
on the perturbed state is assumed.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set
noncomputable section

private lemma reference_upper (k : Space3) (t : ℝ) : ‖shellReference t k‖ ≤ 1 := by
  rw [norm_shellReference]
  change ‖((max 0 (1 - (8 * ‖k‖ - 2) ^ 2) ^ 3 : ℝ) : ℂ)‖ ≤ 1
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact pow_le_one₀ (by positivity) (max_le zero_le_one (sub_le_self _ (sq_nonneg _)))

private lemma amplitude_upper (a b : ℂ) (hb : ‖b‖ ≤ 1) {c : ℝ} (hc : 0 < c) :
    ‖a‖ ^ 2 ≤ (1 + 1 / c) + (c + 1) * ‖a - b‖ ^ 2 := by
  have h : ‖a‖ ≤ 1 + ‖a - b‖ := by
    linarith only [norm_le_norm_add_norm_sub' a b, norm_sub_rev b a, hb]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) hc.le,
    sq_nonneg (c * ‖a - b‖ - 1)]

/-- An integrated squared error bound on the two input regions gives
an upper weight bound at any time. A larger c charges more for that
error and less for the volume of the selection. -/
theorem boostedWeight_upper_local {W : Set Space3} (hm : MeasurableSet W)
    (hs : W ⊆ transverseRegion) {x : SquareIntegrable} {t ε : ℝ}
    (he : (∫ k in pairedRegion W, ‖x k - shellReference t k‖ ^ 2) ≤ ε) {c : ℝ} (hp : 0 < c) :
    pairedWeight W x ≤ 2 * (1 + 1 / c) * volume.real W + (c + 1) * ε := by
  let y := shellReference t
  have hy := shellReference_memLp t
  have hB (k : Space3) : ‖y k‖ ≤ 1 := reference_upper k t
  let E := fun k => ‖x k - y k‖ ^ 2
  let F := fun k => E k + E (k + kickQ)
  have hi : Integrable E := ((Lp.memLp x).sub hy).integrable_norm_pow two_ne_zero
  have hj := (measurePreserving_add_right volume kickQ).integrable_comp_of_integrable hi
  have hf : Integrable F := hi.add hj
  have hF : (∫ k in W, F k) ≤ ε := by
    unfold F
    rw [integral_pairedRegion hm hs hi]
    exact he
  have hc : IntegrableOn (fun _ => 2 * (1 + 1 / c)) W :=
    integrableOn_const ((measure_mono hs).trans_lt volume_transverseRegion_lt_top).ne
  have ht : IntegrableOn (fun k => (c + 1) * F k + 2 * (1 + 1 / c)) W :=
    (hf.const_mul _).integrableOn.add hc
  have h : (∫ k in W, kickInput x k) ≤ ∫ k in W, (c + 1) * F k + 2 * (1 + 1 / c) := by
    refine setIntegral_mono_on (integrable_kickInput x).integrableOn ht hm ?_
    intro k _
    change kickInput x k ≤ (c + 1) * F k + 2 * (1 + 1 / c)
    dsimp only [kickInput, F, E]
    linarith only [amplitude_upper (x k) _ (hB k) hp,
      amplitude_upper (x (k + kickQ)) _ (hB (k + kickQ)) hp]
  rw [integral_add (hf.const_mul _).integrableOn hc, setIntegral_const,
    smul_eq_mul, integral_const_mul] at h
  unfold pairedWeight
  linarith only [h, mul_le_mul_of_nonneg_left hF (by positivity : 0 ≤ c + 1)]

/-- A higher c reduces the volume coefficient towards two, while
charging more for the discrepancy of the state from the reference. -/
theorem boostedWeight_upper_scaled {W : Set Space3} (hm : MeasurableSet W)
    (hs : W ⊆ transverseRegion) {t : ℝ} (ht : 100000000 ≤ t)
    {g : SquareIntegrable} (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) {c : ℝ} (hc : 0 < c) :
    pairedWeight W (sphereMeasurement t g) ≤
      2 * (1 + 1 / c) * volume.real W + (c + 1) * (2 / 10 ^ 18) := by
  exact boostedWeight_upper_local hm hs (translated_error_on _ ht hg) hc

/-- Both branches of one boundary region draw on a single allowance
for the squared error of the entire scattered state. -/
theorem boostedWeight_upper {W : Set Space3} (hm : MeasurableSet W)
    (hs : W ⊆ transverseRegion) {t : ℝ} (ht : 100000000 ≤ t)
    {g : SquareIntegrable} (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) :
    pairedWeight W (sphereMeasurement t g) ≤ 2.5 * volume.real W + 1 / 10 ^ 17 := by
  linarith only [boostedWeight_upper_scaled hm hs ht hg (c := 4) (by norm_num)]

namespace KickSelection

variable (S : KickSelection) (s : Space3) (x : SquareIntegrable)

/-- Combined weight of all pairs accepted by exactly one station. -/
def singleWeight : ℝ := pairedWeight (S.solo s) x + pairedWeight (S.solo (-s)) x

/-- A lower bound p on joint admission, a relative mismatch bound δ
and a bound ρ on one-sided weight relative to joint weight. -/
structure Budget (p δ ρ : ℝ) : Prop where
  /-- The incident packet has positive norm. -/
  positive : 0 < ‖x‖ ^ 2
  /-- Both local filters pass with at least this fraction of the full weight. -/
  passed : p * ‖x‖ ^ 2 ≤ pairedWeight (S.joint s) x
  /-- Squared mismatch on the joint labels. -/
  defect : (∫ k in S.joint s, kickDefect x k) ≤ δ * pairedWeight (S.joint s) x
  /-- Relative weight of both one-sided cases together. -/
  single : S.singleWeight s x ≤ ρ * pairedWeight (S.joint s) x

variable {S s x} {t : ℝ} {g : SquareIntegrable}

private theorem overlap_bounds (h : S.Overlap s) (ht : 100000000 ≤ t)
    (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) {ε : ℝ}
    (href : ∀ k ∈ S.labels, ‖shellReference t k - shellReference t (k + kickQ)‖ ≤ ε) :
    let y := sphereMeasurement t g
    1.98 * ((15 / 16 : ℝ) ^ 3) ^ 2 * (0.997 * volume.real S.labels) - 99 * (2 / 10 ^ 18)
        ≤ pairedWeight (S.joint s) y ∧
      (∫ k in S.joint s, kickDefect y k) ≤
        12 * (2 / 10 ^ 18) + 1.2 * ε ^ 2 * volume.real S.labels ∧
      S.singleWeight s y ≤ 2 * (2.5 * (0.003 * volume.real S.labels) + 1 / 10 ^ 17) ∧
      pairedWeight (S.joint s) y ≤ ‖y‖ ^ 2 := by
  let y := sphereMeasurement t g
  have hs := h.nominal.trans S.subset
  obtain ⟨hw, hd⟩ := translated_pair_bounds (S.measurable_joint s) hs ht hg
    (fun k hk => href k (h.nominal hk))
  have one {v : Space3} (hv : S.Overlap v) :
      pairedWeight (S.solo v) y ≤ 2.5 * (0.003 * volume.real S.labels) + 1 / 10 ^ 17 := by
    have sub : S.solo v ⊆ transverseRegion := fun _ hv' => hv.inside (Or.inl hv'.1)
    refine (boostedWeight_upper (S.measurable_solo v) sub ht hg).trans ?_
    linarith only [hv.solo_volume]
  refine ⟨?_, hd.trans ?_, ?_, ?_⟩
  · linarith only [hw, h.volume_le]
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (measureReal_mono h.nominal ((measure_mono S.subset).trans_lt
        volume_transverseRegion_lt_top).ne) (by positivity))
  · change pairedWeight (S.solo s) y + pairedWeight (S.solo (-s)) y ≤ _
    linarith only [one h, one h.neg]
  · rw [pairedWeight_union (S.measurable_joint s) hs, norm_sq_eq_integral]
    exact setIntegral_le_integral ((Lp.memLp y).integrable_norm_pow two_ne_zero)
      (ae_of_all _ fun _ => sq_nonneg _)

/-- At least 3.03 × 10⁻¹³ of the incident pairs pass both central
filters. At most 1.225% as many pass on exactly one side. -/
theorem central_budget (hs : SmallBoost s) (ht : 100000000 ≤ t) (hu : t ≤ 1000000000)
    (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) :
    central.Budget s (sphereMeasurement t g) (303 / 10 ^ 15) 0.00125 0.01225 := by
  obtain ⟨hw, hd, hr, hx⟩ := overlap_bounds (central_overlap hs) ht hg
    (fun _ hk => translated_reference (by linarith) hu hk)
  have hv : volume.real central.labels = 1 / 62500000000000 := kickWindow_volume
  rw [hv] at hw hd hr
  exact ⟨by linarith only [hw, hx], by linarith only [hw, sphereMeasurement_weight_le t hg],
    by linarith only [hw, hd], by linarith only [hw, hr]⟩

/-- At least 2.76 × 10⁻¹⁰ of the incident pairs pass both 901-strip
filters. At most 1.12% as many pass on exactly one side. -/
theorem strips_budget (hs : SmallBoost s) (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) :
    strips.Budget s (sphereMeasurement 1000000000 g) (276 / 10 ^ 12) 0.0001 0.0112 := by
  obtain ⟨hw, hd, hr, hx⟩ := overlap_bounds (strips_overlap hs) (t := 1000000000)
    (by norm_num) hg (fun _ hk => phaseWindow_reference hk)
  have hv : volume.real strips.labels = 901 * (1 / 62500000000000) :=
    phaseWindow_volume.trans (by rw [kickWindow_volume])
  rw [hv] at hw hd hr
  exact ⟨by linarith only [hw, hx],
    by linarith only [hw, sphereMeasurement_weight_le 1000000000 hg],
    by linarith only [hw, hd], by linarith only [hw, hr]⟩

end KickSelection

end

end PhyslibColdAtoms.Scattering
