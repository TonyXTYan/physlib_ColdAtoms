/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.BoostWeight
import PhyslibColdAtoms.Scattering.DesignGains
import PhyslibColdAtoms.Scattering.DesignOverlap
import PhyslibColdAtoms.Scattering.StripResidual

/-!
# Weight and mismatch for a variable strip design

## Overview

On both inputs the sheared coordinate and the two transverse coordinates
keep the shell weight at least 0.959. Accounting for opposite local shifts
and the finite flight leaves at least 1.91 times the nominal label volume
as joint weight. The norm of the full state then gives a joint fraction
of at least 28 times that volume. On the boundary we use the upper bound
one on the reference amplitude. At most 0.64% as much weight is admitted
on just one arm as on both.

## Key results

* `StripDesign.shell_lower` bounds both reference branch weights.
* `StripDesign.mismatch` includes the integrated phase error and the
  absolute preparation and flight errors.
* `StripDesign.budget` supplies all three bounds for a single allowed
  half total momentum.

## Hypotheses

Flight time is at least 10⁸ and first-input volume at least 10⁻¹¹. The masses, hard-sphere
radius and kinetic coefficient are one. Each half total momentum lies
in the allowed box and the relative input is within 10⁻⁹ in L² of the
specified shell. The bounds precede any setting choice or detector loss.
-/

namespace PhyslibColdAtoms.Scattering.StripDesign

open MeasureTheory Set
noncomputable section

/-- Integrated squared amplitude discrepancy relative to joint weight. -/
def mismatch (h : ℝ) : ℝ := 0.177 * h ^ 2 + 0.000053 * h + 0.000022

variable (D : StripDesign) {s : Space3} {g : SquareIntegrable}

-- The input lies much closer to the peak of the shell than the radius
-- of the whole transverse ball would guarantee.
private lemma shell_bound {k : Space3} (hk : |‖k‖ - 1 / 4| ≤ 0.0104) :
    0.959 ≤ ‖shellBeam k‖ ^ 2 := by
  have hb : |8 * ‖k‖ - 2| ≤ 0.0832 := by
    rw [abs_le] at hk ⊢
    constructor <;> linarith only [hk]
  have hp : 1 - (0.0832 : ℝ) ^ 2 ≤ max 0 (1 - (8 * ‖k‖ - 2) ^ 2) := by
    apply le_max_of_le_right
    have h := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs] at h
    exact sub_le_sub_left h 1
  change 0.959 ≤ ‖((max 0 (1 - (8 * ‖k‖ - 2) ^ 2) ^ 3 : ℝ) : ℂ)‖ ^ 2
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine le_trans (b := ((1 - (0.0832 : ℝ) ^ 2) ^ 3) ^ 2) (by norm_num) ?_
  exact pow_le_pow_left₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) hp 3) 2

/-- The entire selection is close to the radial maximum on both branches,
including the outer edges of the extreme turns. -/
theorem shell_lower {k : Space3} (hk : k ∈ D.selection.labels) :
    0.959 ≤ ‖shellBeam k‖ ^ 2 ∧ 0.959 ≤ ‖shellBeam (k + kickQ)‖ ^ 2 := by
  obtain ⟨_, _, _, hy, hz⟩ := D.mem_iff.mp hk
  have he := D.energy hk
  rw [kickQ_energy_diff, abs_le] at he
  have hx : 0.23999 ≤ k 0 ∧ k 0 ≤ 0.260007 := by
    rw [abs_le] at hy
    constructor <;> linarith only [hy, he]
  have hnorm : ‖k‖ ^ 2 = k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
  have hl : 0.0575 ≤ ‖k‖ ^ 2 := by
    linarith only [hnorm, pow_le_pow_left₀ (by norm_num) hx.1 2, sq_nonneg (k 1), sq_nonneg (k 2)]
  have hu : ‖k‖ ^ 2 ≤ 0.067805 := by
    have hy' := pow_le_pow_left₀ (abs_nonneg _) hy 2
    have hz' := pow_le_pow_left₀ (abs_nonneg _) hz 2
    rw [sq_abs] at hy' hz'
    linarith only [hnorm, pow_le_pow_left₀ (by linarith only [hx]) hx.2 2, hy', hz']
  have low (j : Space3) (h : |‖k‖ ^ 2 - ‖j‖ ^ 2| ≤ 1 / 320000) :
      0.959 ≤ ‖shellBeam j‖ ^ 2 := by
    rw [abs_le] at h
    have ha : 0.2396 ≤ ‖j‖ :=
      le_of_sq_le_sq (by linarith only [hl, h]) (norm_nonneg j)
    have hb : ‖j‖ ≤ 0.2604 :=
      le_of_sq_le_sq (by linarith only [hu, h]) (by norm_num)
    exact shell_bound (abs_le.mpr ⟨by linarith only [ha], by linarith only [hb]⟩)
  exact ⟨low k (by norm_num), low _ (D.energy hk)⟩

/-- The norm stays positive with the allowed preparation error, and
the packet has squared mass at most 0.0681. -/
lemma full_weight (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) :
    0 < ‖sphereMeasurement D.time g‖ ^ 2 ∧ ‖sphereMeasurement D.time g‖ ^ 2 ≤ 0.0681 := by
  let S := hardSphere 1 (by norm_num)
  have hx : ‖sphereMeasurement D.time g‖ = ‖g‖ :=
    LongTail.norm_measuredFlight S.core_lt_ofShortRange S.tail_ofShortRange
      (by norm_num : (0 : ℝ) < 1) D.time g
  have hl : 0.26 ≤ ‖shellInput‖ :=
    le_of_sq_le_sq (by linarith only [shellInput_sq_ge]) (norm_nonneg _)
  have hu : ‖shellInput‖ ≤ 0.26091 :=
    le_of_sq_le_sq (by linarith only [shellInput_sq, Real.pi_lt_d4]) (by norm_num)
  have ha : 0 < ‖g‖ := by
    linarith only [hl, norm_sub_norm_le shellInput g, norm_sub_rev g shellInput, hg]
  have hb : ‖g‖ ≤ 0.26095 := by
    linarith only [hu, norm_sub_norm_le g shellInput, hg]
  rw [hx]
  exact ⟨pow_pos ha 2, (pow_le_pow_left₀ ha.le hb 2).trans (by norm_num)⟩

private lemma joint_lower (he : D.Eligible) (ho : D.selection.Overlap s)
    (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) :
    1.91 * volume.real D.selection.labels ≤
      pairedWeight (D.selection.joint s) (sphereMeasurement D.time g) := by
  have h := (translated_pair_integral (D.selection.measurable_joint s)
    (ho.nominal.trans D.selection.subset) he.1 hg (fun _ hk => D.shell_lower (ho.nominal hk))
    (a := 999) (b := 100) (by norm_num) (by norm_num)).1
  have hv₀ := he.2
  linarith only [h, ho.volume_le, hv₀]

private lemma solo_upper (ht : 100000000 ≤ D.time) (ho : D.selection.Overlap s)
    (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) :
    pairedWeight (D.selection.solo s) (sphereMeasurement D.time g) ≤
      2.02 * (0.003 * volume.real D.selection.labels) + 101 * (2 / 10 ^ 18) := by
  have hs : D.selection.solo s ⊆ transverseRegion := fun _ h => ho.inside (Or.inl h.1)
  have h := boostedWeight_upper_scaled (D.selection.measurable_solo s) hs ht hg
    (c := 100) (by norm_num)
  linarith only [h, ho.solo_volume]

/-- For each allowed sector the normalised joint weight reaches the
admission floor. The squared discrepancy and both one-sided weights
together are controlled relative to the joint weight. -/
theorem budget (he : D.Eligible) (hs : D.Allowed s) (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) :
    D.selection.Budget s (sphereMeasurement D.time g) D.admission (mismatch D.width) 0.0064 := by
  have ho := D.overlap hs
  have hj := D.joint_lower he ho hg
  have hv : 0 ≤ volume.real D.selection.labels := measureReal_nonneg
  obtain ⟨hx, hn⟩ := D.full_weight hg
  have hv₀ := he.2
  refine ⟨hx, ?_, ?_, ?_⟩
  · rw [D.admission_eq]
    refine (mul_le_mul_of_nonneg_left hn (by positivity)).trans ?_
    linarith only [hj, hv]
  · have hm : 0 ≤ mismatch D.width := by
      have := D.positive
      unfold mismatch
      positivity
    refine (integral_mono_measure (Measure.restrict_mono ho.nominal le_rfl)
      (ae_of_all _ fun _ => sq_nonneg _) (integrable_kickDefect _).integrableOn).trans ?_
    refine (D.defect_le he.1 hg).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hj hm))
    unfold mismatch
    linarith only [hv₀, mul_nonneg D.positive.le hv, mul_nonneg (sq_nonneg D.width) hv]
  · unfold KickSelection.singleWeight
    linarith only [hj, D.solo_upper he.1 ho hg, D.solo_upper he.1 ho.neg hg, hv₀]

end

end PhyslibColdAtoms.Scattering.StripDesign
