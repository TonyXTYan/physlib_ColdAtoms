/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.BoostedWindows

/-!
# Retained volume under opposite momentum shifts

## Overview

Contract each parallel strip by 0.999 about its own centre. This inner
box passes both tests. Its volume is 0.999³ times the original volume.
Conversely, the two shifts cannot take a label to different turns.
A jointly admitted label is therefore still on its original strip,
including its boundary.

## Key results

* `KickSelection.central_overlap` gives the joint volume and transverse
  bounds for a single pair of windows.
* `KickSelection.strips_overlap` gives the same fractional tolerance
  for all 901 strips together.

## Hypotheses

The two unit masses have half total momentum satisfying `SmallBoost`.
The filter centres are fixed in the laboratory. The shifts are used
only to describe which relative momenta these filters admit.
-/

namespace PhyslibColdAtoms.Scattering.KickSelection

open MeasureTheory Set
open scoped Pointwise
noncomputable section

variable {s k : Space3}

private lemma midpoint (hp : k + s ∈ kickWindow) (hm : k + -s ∈ kickWindow) :
    k ∈ kickWindow := by
  simp only [kickWindow, mem_ofPred_eq, PiLp.add_apply, PiLp.neg_apply, abs_le] at *
  rcases hp with ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩
  rcases hm with ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩⟩

private lemma same_turn (hs : SmallBoost s) {m n : ℤ}
    (hp : k + s ∈ phaseStrip m) (hm : k + -s ∈ phaseStrip n) : m = n := by
  by_contra hmn
  have h : 1 ≤ |(m : ℝ) - n| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hmn)
  have hgap := mul_le_mul_of_nonneg_left h Real.pi_pos.le
  rw [← abs_of_pos Real.pi_pos, ← abs_mul, abs_of_pos Real.pi_pos] at hgap
  have ha := (mem_phaseStrip.mp hp).1
  have hb := (mem_phaseStrip.mp hm).1
  simp only [kickQ_energy_diff, PiLp.add_apply, PiLp.neg_apply, abs_le] at ha hb
  have hd := abs_le.mp hs.shear
  have he : |Real.pi * ((m : ℝ) - n)| ≤ 0.011 := by
    rw [abs_le]
    constructor <;> linarith
  linarith only [he, hgap, Real.pi_gt_three]

private lemma strips_nominal (hs : SmallBoost s) : strips.joint s ⊆ strips.labels := by
  rintro k ⟨hp, hm⟩
  obtain ⟨m, hb, ha⟩ := mem_phaseWindow.mp hp
  obtain ⟨n, _, hc⟩ := mem_phaseWindow.mp hm
  obtain rfl := same_turn hs ha hc
  refine mem_phaseWindow.mpr ⟨m, hb, ?_⟩
  let v := (4 * Real.pi * (m : ℝ) / 1000000000) • (haloAxis 0 : Space3)
  change k - v ∈ kickWindow
  apply midpoint (s := s)
  · rw [sub_add_eq_add_sub]
    exact ha
  · rw [sub_add_eq_add_sub]
    exact hc

private lemma shifted_inside (hs : SmallBoost s) (hk : k + s ∈ phaseWindow) :
    k ∈ transverseRegion := by
  have hd := phaseWindow_energy hk
  obtain ⟨m, _, hm⟩ := mem_phaseWindow.mp hk
  obtain ⟨_, hy, hz⟩ := mem_phaseStrip.mp hm
  simp only [kickQ_energy_diff, PiLp.add_apply, abs_le] at hd hy hz
  have h₁ := abs_le.mp hs.shear
  have h₂ := abs_le.mp hs.second
  have h₃ := abs_le.mp hs.third
  have hx : |k 0 - 1/4| ≤ 0.011 := by rw [abs_le]; constructor <;> linarith
  have hy' : |k 1| ≤ 0.011 := by rw [abs_le]; constructor <;> linarith
  have hz' : |k 2| ≤ 0.011 := by rw [abs_le]; constructor <;> linarith
  rw [transverseRegion, Metric.mem_ball, dist_eq_norm]
  apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
  norm_num [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, haloAxis, PiLp.single_apply]
  have sq {v : ℝ} (hv : |v| ≤ 0.011) : v^2 ≤ 0.011^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg v) hv 2
  linarith only [sq hx, sq hy', sq hz']

private lemma inside (hs : SmallBoost s) {S : KickSelection} (h : S.labels ⊆ phaseWindow) :
    S.eitherSide s ⊆ transverseRegion := by
  rintro k (hp | hm)
  · exact shifted_inside hs (h hp)
  · exact shifted_inside hs.neg (h hm)

private def offsetCentre : Space3 := (1/4000 : ℝ) • (haloAxis 0 : Space3)

private lemma contracted (hs : SmallBoost s) (hk : k ∈ kickWindow) :
    (0.999 : ℝ) • k + offsetCentre + s ∈ kickWindow := by
  obtain ⟨ha, hb, hc⟩ := hs
  norm_num [kickWindow, offsetCentre, haloAxis, PiLp.single_apply, abs_le] at hk ha hb hc ⊢
  rcases hk with ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩⟩

private lemma central_volume (hs : SmallBoost s) :
    0.997 * volume.real kickWindow ≤ volume.real (central.joint s) := by
  have hsub : (fun k => k + -offsetCentre) ⁻¹' ((0.999 : ℝ) • kickWindow) ⊆
      central.joint s := by
    intro k hk
    obtain ⟨l, hl, he⟩ := mem_smul_set.mp hk
    have h : k = (0.999 : ℝ) • l + offsetCentre := by rw [he]; simp
    rw [h]
    exact ⟨contracted hs hl, contracted hs.neg hl⟩
  have hi : central.joint s ⊆ transverseRegion := fun _ h =>
    kickWindow_subset (midpoint h.1 h.2)
  refine le_trans ?_ (measureReal_mono hsub
    ((measure_mono hi).trans_lt volume_transverseRegion_lt_top).ne)
  rw [Measure.real, Measure.real, measure_preimage_add_right,
    Measure.addHaar_smul_of_nonneg _ (by norm_num : (0:ℝ) ≤ 0.999),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  change (0.997 : ℝ) * _ ≤ 0.999 ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) * _
  rw [finrank_euclideanSpace_fin]
  exact mul_le_mul_of_nonneg_right (by norm_num) ENNReal.toReal_nonneg

/-- The original two windows retain a jointly accepted inner box. -/
theorem central_overlap (hs : SmallBoost s) : central.Overlap s := by
  refine ⟨inside hs ?_, fun _ h => midpoint h.1 h.2, central_volume hs⟩
  intro k hk
  exact mem_phaseWindow.mpr ⟨0, by norm_num, by rwa [phaseStrip_zero]⟩

private def shared (s : Space3) (m : ℤ) : Set Space3 :=
  {k | k + s ∈ phaseStrip m ∧ k + -s ∈ phaseStrip m}

private lemma shared_measurable (s : Space3) (m : ℤ) : MeasurableSet (shared s m) :=
  ((measurableSet_phaseStrip m).preimage (measurable_id.add_const s)).inter
    ((measurableSet_phaseStrip m).preimage (measurable_id.add_const (-s)))

private lemma shared_volume (s : Space3) (m : ℤ) :
    volume.real (shared s m) = volume.real (central.joint s) := by
  let v := (4 * Real.pi * (m : ℝ) / 1000000000) • (haloAxis 0 : Space3)
  have he : shared s m = (fun k => k + -v) ⁻¹' central.joint s := by
    ext k
    change ((k + s - v ∈ kickWindow) ∧ (k + -s - v ∈ kickWindow)) ↔
      (k + -v + s ∈ kickWindow) ∧ (k + -v + -s ∈ kickWindow)
    rw [← sub_eq_add_neg k v, sub_add_eq_add_sub, sub_add_eq_add_sub k v (-s)]
  rw [he, Measure.real, measure_preimage_add_right, Measure.real]

/-- All 901 strips retain the same fractional overlap. No ladder can
straddle two distinct turns, even when only its boundary is shared. -/
theorem strips_overlap (hs : SmallBoost s) : strips.Overlap s := by
  have hn := strips_nominal hs
  refine ⟨inside hs Subset.rfl, hn, ?_⟩
  let turns := Finset.Icc (-450 : ℤ) 450
  have hu : (⋃ m ∈ turns, shared s m) ⊆ strips.joint s := by
    intro k hk
    obtain ⟨m, hm, hl⟩ := mem_iUnion₂.mp hk
    exact ⟨mem_phaseWindow.mpr ⟨m, Finset.mem_Icc.mp hm, hl.1⟩,
      mem_phaseWindow.mpr ⟨m, Finset.mem_Icc.mp hm, hl.2⟩⟩
  have hd : (turns : Set ℤ).PairwiseDisjoint (shared s) := by
    intro m _ n _ hmn
    exact Set.disjoint_left.mpr fun _ h₁ h₂ =>
      (Set.disjoint_left.mp (phaseStrip_disjoint hmn)) h₁.1 h₂.1
  have hf : volume (strips.joint s) ≠ ⊤ :=
    ((measure_mono (hn.trans strips.subset)).trans_lt volume_transverseRegion_lt_top).ne
  refine le_trans ?_ (measureReal_mono hu hf)
  have hfin (m : ℤ) (hm : m ∈ turns) : volume (shared s m) ≠ ⊤ :=
    ne_top_of_le_ne_top hf (measure_mono ((subset_biUnion_of_mem hm).trans hu))
  rw [measureReal_biUnion_finset hd (fun i _ => shared_measurable s i) hfin]
  change 0.997 * volume.real phaseWindow ≤ _
  rw [phaseWindow_volume]
  simp only [shared_volume, Finset.sum_const, turns, Int.card_Icc, nsmul_eq_mul]
  norm_num
  linarith only [central_volume hs]

end

end PhyslibColdAtoms.Scattering.KickSelection
