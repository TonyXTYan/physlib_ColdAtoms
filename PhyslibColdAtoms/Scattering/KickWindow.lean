/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.TransverseRegion

/-!
# Two narrow momentum windows joined by a fixed kick

## Overview

The kick translates the first transverse ball onto the second. The kinetic
energies need not match across a translation. Their difference is linear in
the displacement from the plane of resonance. Restricting the first ball
to a thin box in sheared coordinates keeps the difference small, with two
directions still 1/50 wide.

## Key results

* `kickCell_volume` gives the volume for arbitrary centres and half-widths.
* `kickWindow_disjoint` separates the first window from its translate.
* `kickWindow_energy` bounds the squared momentum difference by `10⁻¹¹`.
* `kickWindow_weight` gives at least `10⁻¹⁴` of unnormalised squared
  amplitude in the first window for the incident shell profile.

## Hypotheses

The transverse centres are a quarter of a momentum unit along the first
and second axes. The weight uses Lebesgue measure in momentum space.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set

/-- The displacement between the two transverse centres. -/
noncomputable def kickQ : Space3 :=
  (1 / 4 : ℝ) • (haloAxis 1 : Space3) - (1 / 4 : ℝ) • (haloAxis 0 : Space3)

/-- The first window is thin in the direction of the kick. -/
def kickWindow : Set Space3 :=
  {k | |k 0 - k 1 - 1 / 4| ≤ 1 / 50000000000 ∧ |k 1| ≤ 1 / 100 ∧ |k 2| ≤ 1 / 100}

private lemma norm_sq_three (k : Space3) :
    ‖k‖ ^ 2 = k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

/-- The squared size of one step of the ladder. -/
theorem kickQ_norm_sq : ‖kickQ‖ ^ 2 = (1/8 : ℝ) := by
  norm_num [norm_sq_three, kickQ, haloAxis, PiLp.single_apply]

/-- The signed difference in squared momenta is linear in the distance
from the resonance plane. -/
theorem kickQ_energy_diff (k : Space3) :
    ‖k‖ ^ 2 - ‖k + kickQ‖ ^ 2 = (k 0 - k 1 - 1 / 4) / 2 := by
  norm_num [norm_sq_three, kickQ, haloAxis, PiLp.single_apply]
  ring

/-- The shear limits the free kinetic phase drift per unit flight time. -/
theorem kickWindow_energy {k : Space3} (hk : k ∈ kickWindow) :
    |‖k‖ ^ 2 - ‖k + kickQ‖ ^ 2| ≤ 1 / 100000000000 := by
  rw [kickQ_energy_diff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith only [hk.1]

/-- A box containing the resonant window and small shifts along the first axis
still fits inside the transverse ball. -/
theorem transverse_box {k : Space3} (hx : |k 0 - 1 / 4| ≤ 1 / 80)
    (hy : |k 1| ≤ 1 / 100) (hz : |k 2| ≤ 1 / 100) : k ∈ transverseRegion := by
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hx 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hy 2
  have h₃ := pow_le_pow_left₀ (abs_nonneg _) hz 2
  rw [sq_abs] at h₁ h₂ h₃
  rw [transverseRegion, Metric.mem_ball, dist_eq_norm]
  apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
  norm_num [norm_sq_three, haloAxis, PiLp.single_apply]
  linarith only [h₁, h₂, h₃]

/-- The entire first window fits in the ball about the first centre. -/
theorem kickWindow_subset : kickWindow ⊆ transverseRegion := by
  rintro k ⟨hu, hy, hz⟩
  refine transverse_box ?_ hy hz
  rw [abs_le] at hu hy ⊢
  constructor <;> linarith

/-- One kick translates any point of the first ball into the second. -/
theorem transverse_kick {k : Space3} (ht : k ∈ transverseRegion) :
    k + kickQ ∈ swapTransverse '' transverseRegion := by
  rw [transverseRegion_image]
  rw [transverseRegion, Metric.mem_ball, dist_eq_norm] at ht
  rw [Metric.mem_ball, dist_eq_norm, kickQ, add_sub_assoc, sub_right_comm, sub_self,
    zero_sub, ← sub_eq_add_neg]
  exact ht

/-- The translated window fits in the ball about the second centre. -/
theorem kickWindow_shift_subset :
    ((fun k => k + kickQ) '' kickWindow) ⊆ swapTransverse '' transverseRegion := by
  rintro _ ⟨k, hk, rfl⟩
  exact transverse_kick (kickWindow_subset hk)

/-- A momentum cannot be in both input windows. -/
theorem kickWindow_disjoint : Disjoint kickWindow ((fun k => k + kickQ) '' kickWindow) :=
  transverseRegion_disjoint.mono kickWindow_subset kickWindow_shift_subset

/-- Both radial momenta lie within a thirty-second of the shell centre. -/
theorem transverse_kick_norm {k : Space3} (hk : k ∈ transverseRegion) :
    |‖k‖ - 1 / 4| ≤ 1 / 32 ∧ |‖k + kickQ‖ - 1 / 4| ≤ 1 / 32 := by
  have bound {x : Space3} {i : Fin 3}
      (h : x ∈ Metric.ball ((1 / 4 : ℝ) • (haloAxis i : Space3)) (1 / 32)) :
      |‖x‖ - 1 / 4| ≤ 1 / 32 := by
    rw [Metric.mem_ball, dist_eq_norm] at h
    have hh := (abs_norm_sub_norm_le _ _).trans h.le
    simpa [norm_smul] using hh
  have hb := transverse_kick hk
  rw [transverseRegion_image] at hb
  exact ⟨bound hk, bound hb⟩

/-- Both inputs of the central window satisfy the radial bounds. -/
theorem kickWindow_norm {k : Space3} (hk : k ∈ kickWindow) :
    |‖k‖ - 1 / 4| ≤ 1 / 32 ∧ |‖k + kickQ‖ - 1 / 4| ≤ 1 / 32 :=
  transverse_kick_norm (kickWindow_subset hk)

/-- Keep the transverse pair and use the displacement from resonance
as the last coordinate. -/
noncomputable def kickFrame (k : Space3) : (Fin 2 → ℝ) × ℝ :=
  (fun i => k i.succ, k 0 + (-(k 1) - 1 / 4))

/-- Shearing the first coordinate preserves momentum volume. -/
lemma kickFrame_volume : MeasurePreserving kickFrame := by
  have h₀ := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).comp
    (PiLp.volume_preserving_ofLp (Fin 3))
  have h₁ : MeasurePreserving (fun z : (Fin 2 → ℝ) × ℝ => (z.1, z.2 + (-(z.1 0) - 1 / 4)))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product
      (g := fun (v : Fin 2 → ℝ) (x : ℝ) => x + (-(v 0) - 1 / 4))
      (by fun_prop) (ae_of_all _ fun v => (measurePreserving_add_right volume (-(v 0) - 1 / 4)).map_eq)
  exact h₁.comp (Measure.measurePreserving_swap.comp h₀)

/-- A box centred at displacement a in the sheared frame, with half-width
b along the shear and d in each of the other two coordinates. -/
noncomputable def kickCell (a b d : ℝ) : Set Space3 :=
  kickFrame ⁻¹' ((univ.pi fun _ => Icc (-d) d) ×ˢ Icc (a - b) (a + b))

/-- The three bounds defining a box in laboratory coordinates. -/
theorem mem_kickCell {k : Space3} {a b d : ℝ} :
    k ∈ kickCell a b d ↔
      |k 0 - k 1 - 1 / 4 - a| ≤ b ∧ |k 1| ≤ d ∧ |k 2| ≤ d := by
  change ((∀ i : Fin 2, i ∈ univ → k i.succ ∈ Icc (-d) d) ∧
    k 0 + (-(k 1) - 1 / 4) ∈ Icc (a - b) (a + b)) ↔ _
  rw [and_comm]
  apply and_congr
  · rw [mem_Icc, abs_le]
    constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith
  · simp only [mem_univ, forall_const, Fin.forall_fin_two, mem_Icc, abs_le]
    rfl

private lemma measurable_frame_box (a b d : ℝ) :
    MeasurableSet ((univ.pi fun _ : Fin 2 => Icc (-d) d) ×ˢ Icc (a - b) (a + b)) :=
  (MeasurableSet.pi (to_countable _) fun _ _ => measurableSet_Icc).prod measurableSet_Icc

/-- Any sheared box is measurable. -/
lemma measurableSet_kickCell (a b d : ℝ) : MeasurableSet (kickCell a b d) :=
  (measurable_frame_box a b d).preimage kickFrame_volume.measurable

/-- Multiply the three full widths to obtain the exact volume. -/
theorem kickCell_volume (a : ℝ) {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) :
    volume.real (kickCell a b d) = (2 * d) ^ 2 * (2 * b) := by
  rw [Measure.real, kickCell, kickFrame_volume.measure_preimage
    (measurable_frame_box a b d).nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_prod, volume_pi_pi]
  simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_mul, ENNReal.toReal_pow]
  rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
  ring

private lemma kickWindow_eq : kickWindow = kickCell 0 (1 / 50000000000) (1 / 100) := by
  ext k
  rw [mem_kickCell, sub_zero]
  rfl

/-- The sheared window is measurable for the momentum integrals. -/
lemma measurableSet_kickWindow : MeasurableSet kickWindow := by
  rw [kickWindow_eq]
  exact measurableSet_kickCell _ _ _

/-- The shear preserves volume, so the three widths multiply. -/
theorem kickWindow_volume : volume.real kickWindow = 1 / 62500000000000 := by
  rw [kickWindow_eq, kickCell_volume _ (by norm_num) (by norm_num)]
  norm_num

/-- Lower bound for the squared shell profile on either transverse input. -/
theorem shellBeam_sq_lower {k : Space3} (hk : |‖k‖ - 1 / 4| ≤ 1 / 32) :
    ((15 / 16 : ℝ) ^ 3) ^ 2 ≤ ‖shellBeam k‖ ^ 2 := by
  have hd := abs_le.mp hk
  have hp : (15 / 16 : ℝ) ≤ max 0 (1 - (8 * ‖k‖ - 2) ^ 2) := by
    apply le_max_of_le_right
    nlinarith [hd.1, hd.2]
  change _ ≤ ‖((max 0 (1 - (8 * ‖k‖ - 2) ^ 2) ^ 3 : ℝ) : ℂ)‖ ^ 2
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  gcongr

/-- The shell profile gives a uniform lower bound on the incident weight
of any measurable part of the first ball. -/
theorem shell_weight_on_subset {W : Set Space3} (hm : MeasurableSet W) (hs : W ⊆ transverseRegion) :
    volume.real W * ((15 / 16 : ℝ) ^ 3) ^ 2 ≤ ∫ k in W, ‖shellBeam k‖ ^ 2 := by
  have hf := (measure_mono hs).trans_lt volume_transverseRegion_lt_top
  refine le_trans ?_ (setIntegral_mono_on (integrableOn_const hf.ne)
    shellBeam_isPacket.integrable_norm_sq.integrableOn hm
    (fun _ hk => shellBeam_sq_lower (transverse_kick_norm (hs hk)).1))
  rw [setIntegral_const, smul_eq_mul]

/-- The squared amplitude on the first window is large enough to survive
a small absolute perturbation of the packet. -/
theorem kickWindow_weight :
    (1 / 100000000000000 : ℝ) ≤ ∫ k in kickWindow, ‖shellBeam k‖ ^ 2 := by
  refine le_trans ?_ (shell_weight_on_subset measurableSet_kickWindow kickWindow_subset)
  rw [kickWindow_volume]
  norm_num

end PhyslibColdAtoms.Scattering
