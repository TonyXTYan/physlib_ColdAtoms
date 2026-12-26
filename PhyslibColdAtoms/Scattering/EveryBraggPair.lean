/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.KickTable

/-!
# A finite flight followed by two fixed Bragg kicks

## Overview

A pair scatters from a hard sphere. At a specified time the two local
filters pass opposite momentum windows coherently. The kick at each
station is fixed across its window. In the admitted part, the defect
between the two complex amplitudes reduces the Bell score. Outside it,
both stations record a miss and the contribution to CHSH is exactly two
per unit of weight. The denominator is the weight of the entire packet.

## Key results

* `braggCHSH_lower` bounds the measured score of any packet in terms of
  its admitted weight and integrated branch discrepancy.
* `braggCHSH_margin` gives the guaranteed excess as a multiple of
  the admitted fraction for packets with small branch discrepancy.
* `everyBraggPair` gives a normalised probability law and a strict CHSH
  excess throughout a finite interval with input and pulse tolerances.
* `nominalBraggPair` gives a concrete instance at the first allowed time.

## Hypotheses

One distinguishable pair per trial, both masses one, total momentum zero,
ℏ = 1 and sphere radius one. The input is already correlated.
After the specified flight the model switches to independent square
pulses in stationary effective lattices. The filters preserve coherence,
the settings are chosen independently of admission, and the two detectors
have independent efficiency 85%. The bound is on the expectation. It gives
neither an experimental rate nor a finite-sample significance.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory PhyslibQuantumMechanics.Bell
noncomputable section

variable (a : KickSetting 0) (b : KickSetting (Real.pi / 2))
  (c : KickSetting (3 * Real.pi / 4)) (d : KickSetting (5 * Real.pi / 4))

/-- CHSH from the four full detector tables, including all double misses. -/
def braggCHSH (x : SquareIntegrable) : ℝ :=
  clickProduct (fullKickTable a c x) + clickProduct (fullKickTable a d x) +
    clickProduct (fullKickTable b c x) - clickProduct (fullKickTable b d x)

/-- Weight times the Bell score. The two missed windows contribute twice
their weight, while the admitted score pays for the amplitude mismatch. -/
theorem braggCHSH_lower (x : SquareIntegrable) (hx : 0 < ‖x‖ ^ 2) :
    2 * ‖x‖ ^ 2 + 0.0698 * kickWeight x - 2.555 * (∫ k in kickWindow, kickDefect x k) ≤
      braggCHSH a b c d x * ‖x‖ ^ 2 := by
  have hi := (integrable_kickInput x).integrableOn (s := kickWindow)
  have hj := (integrable_kickDefect x).integrableOn (s := kickWindow)
  have hac := integrable_kickCorr a c x
  have had := integrable_kickCorr a d x
  have hbc := integrable_kickCorr b c x
  have hbd := integrable_kickCorr b d x
  have h₁ : IntegrableOn (fun k => kickCorr a c x k + kickCorr a d x k) kickWindow :=
    hac.add had
  have h₂ : IntegrableOn (fun k => kickCorr a c x k + kickCorr a d x k + kickCorr b c x k)
      kickWindow := h₁.add hbc
  have h (k : Space3) :
      2.0698 * kickInput x k - 2.555 * kickDefect x k ≤
        kickCorr a c x k + kickCorr a d x k + kickCorr b c x k - kickCorr b d x k := by
    simp only [kickCorr, kickCounts_score, kickInput, kickDefect]
    exact ladderScore_lower _ _ _ _ _ _
  have he := integral_mono ((hi.const_mul 2.0698).sub (hj.const_mul 2.555))
    (((hac.add had).add hbc).sub hbd) h
  simp only [Pi.sub_apply, Pi.add_apply] at he
  rw [integral_sub (hi.const_mul _) (hj.const_mul _), integral_const_mul, integral_const_mul,
    integral_sub h₂ hbd, integral_add h₁ hbc,
    integral_add hac had] at he
  simp only [braggCHSH, clickProduct_fullKickTable, ← add_div, ← sub_div, div_mul_cancel₀ _ hx.ne']
  have hw := kickWeight_add_outside x
  unfold kickWeight at hw ⊢
  linarith only [he, hw]

/-- If the integrated squared discrepancy is at most 0.4% of the admitted
weight, the guaranteed excess is 0.05958 times the admitted fraction. -/
theorem braggCHSH_margin (x : SquareIntegrable) (hx : 0 < ‖x‖ ^ 2)
    (hd : (∫ k in kickWindow, kickDefect x k) ≤ 0.004 * kickWeight x) :
    2 + 0.05958 * (kickWeight x / ‖x‖ ^ 2) ≤ braggCHSH a b c d x := by
  rw [← mul_div_assoc, ← le_sub_iff_add_le', div_le_iff₀ hx]
  linarith only [braggCHSH_lower a b c d x hx, hd]

/-- In the calibrated family all tables are probability laws. Every
permitted choice of the four pulses gives a strict violation on the
incident ensemble throughout the stated flight interval. -/
theorem everyBraggPair {t : ℝ} (ht : 100000000 ≤ t) (hu : t ≤ 1000000000)
    {g : SquareIntegrable} (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) :
    let x := sphereMeasurement t g
    (∀ {α β : ℝ} (p : KickSetting α) (q : KickSetting β),
      (∀ i j, 0 ≤ fullKickTable p q x i j) ∧ ∑ i, ∑ j, fullKickTable p q x i j = 1) ∧
      2 + 4 / 10 ^ 15 < braggCHSH a b c d x := by
  let x := sphereMeasurement t g
  obtain ⟨hw, hd, hn⟩ := kickWindow_pair ht hu hg
  have hx : 0 < ‖x‖ ^ 2 := by
    linarith only [hw, kickWeight_add_outside x, kickOutside_nonneg x]
  refine ⟨fun p q => fullKickTable_law p q x hx, ?_⟩
  apply lt_of_lt_of_le _ (braggCHSH_margin a b c d x hx hd)
  apply add_lt_add_right
  rw [← mul_div_assoc, lt_div_iff₀ hx]
  linarith only [hw, hn]

/-- The unperturbed shell and nominal pulses at time 10⁸ meet all tolerances. -/
theorem nominalBraggPair :
    2 + 4 / 10 ^ 15 <
      braggCHSH (.nominal _) (.nominal _) (.nominal _) (.nominal _)
        (sphereMeasurement 100000000 shellInput) :=
  (everyBraggPair (.nominal _) (.nominal _) (.nominal _) (.nominal _)
    (t := 100000000) (g := shellInput) le_rfl (by norm_num) (by norm_num)).2

end

end PhyslibColdAtoms.Scattering
