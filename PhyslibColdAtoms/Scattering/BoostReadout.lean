/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.BoostedWindows

/-!
# Independent Bragg pulses on the two shifted ladders

## Overview

A moving pair sees different Doppler shifts on the two arms. Evaluate
the same calibrated pulse functions at the two local labels. Integrate
the raw weights on any given set of relative labels. The marginal of an
admitted atom does not depend on the remote pulse, so it also describes
the local response if the other filter rejects.

## Key results

* `KickSelection.boost_frequencies` gives both kinetic spectra.
* `KickSelection.block_law` and `KickSelection.block_left` describe
  the total and a local marginal before normalisation.
* `KickSelection.single_negative` limits the negative weight on a
  one-sided trial to the detector efficiency times its incident weight.
* `KickSelection.block_lower` bounds the jointly admitted score by
  the paired weight and integrated discrepancy.

## Hypotheses

The two masses and ℏ are one. Opposite local kicks act independently
after the flight, with no subsequent interaction. Each detector fires
with probability 17/20 independently of the output and the other detector.
-/

namespace PhyslibColdAtoms.Scattering.KickSelection

open MeasureTheory PhyslibQuantumMechanics.Bragg PhyslibQuantumMechanics.Bell
noncomputable section

variable (S : KickSelection) (s : Space3) (W : Set Space3)
  {α β α' β' : ℝ} (a : KickSetting α) (b : KickSetting β) (x : SquareIntegrable)

/-- Relative momentum k gives physical inputs k+s and −(k−s). The two
ladders conserve their total momentum 2s at corresponding rungs. -/
theorem boost_frequencies {k : Space3} (hk : k ∈ S.joint s) (n : ℤ) :
    let l := k + s
    let r := -(k + -s)
    l + (n : ℝ) • kickQ + (r + (n : ℝ) • (-kickQ)) = 2 • s ∧
    (S.pulse a l).freq n =
      64 * (‖l + (n : ℝ) • kickQ‖ ^ 2 / 2 - (‖l‖ ^ 2 + ‖l + kickQ‖ ^ 2) / 4) ∧
    (S.pulse b (-r)).freq n =
      64 * (‖r + (n : ℝ) • (-kickQ)‖ ^ 2 / 2 - (‖r‖ ^ 2 + ‖r + -kickQ‖ ^ 2) / 4) := by
  dsimp only
  rw [neg_neg, smul_neg, two_smul]
  exact ⟨by abel, (S.frequencies a hk.1 n).1, by simpa only [smul_neg] using
    (S.frequencies b hk.2 n).2⟩

/-- The two Doppler shifts are equal and opposite changes from the
stationary detuning. Both depend only on the shear component of s. -/
theorem boost_detuning (s k : Space3) :
    kickDetuning (k + s) = kickDetuning k + 16 * (s 0 - s 1) ∧
    kickDetuning (k + -s) = kickDetuning k - 16 * (s 0 - s 1) := by
  simp only [kickDetuning, kickQ_energy_diff, PiLp.add_apply, PiLp.neg_apply]
  constructor <;> ring

/-- Weights on a block of relative labels. Only the local label and
the local setting enter each pulse. -/
def block (i j : Click) : ℝ :=
  ∫ k in W, kickClicks (S.pulse a (k + s)) (S.pulse b (k + -s))
    (x k) (x (k + kickQ)) i j

/-- Each raw cell is integrable on an arbitrary measurable block. -/
lemma integrable_block (i j : Click) :
    IntegrableOn (fun k => kickClicks (S.pulse a (k + s)) (S.pulse b (k + -s))
      (x k) (x (k + kickQ)) i j) W :=
  (integrable_ladder_counts x (fun k => S.pulse a (k + s)) (fun k => S.pulse b (k + -s))
    (fun i => (S.measurable_negative a i).comp (measurable_id.add_const s))
    (fun j => (S.measurable_negative b j).comp (measurable_id.add_const (-s))) i j).integrableOn

/-- Nonnegative raw cells sum to the full weight of the two inputs. -/
theorem block_law :
    (∀ i j, 0 ≤ S.block s W a b x i j) ∧
      ∑ i, ∑ j, S.block s W a b x i j = pairedWeight W x := by
  constructor
  · exact fun i j => integral_nonneg fun _ => (kickClicks_law _ _ _ _).1 i j
  · unfold block
    have hi := S.integrable_block s W a b x
    simp only [← integral_finsetSum _ fun j _ => hi _ j]
    rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
    simp_rw [(kickClicks_law _ _ _ _).2]
    rfl

/-- The first local marginal is unchanged by a different remote pulse. -/
theorem block_left (b' : KickSetting β') (i : Click) :
    ∑ j, S.block s W a b x i j = ∑ j, S.block s W a b' x i j := by
  unfold block
  rw [← integral_finsetSum _ fun j _ => S.integrable_block s W a b x i j,
    ← integral_finsetSum _ fun j _ => S.integrable_block s W a b' x i j]
  exact integral_congr_ae (ae_of_all _ fun _ => kickClicks_left _ _ _ _ _ i)

/-- The second local marginal is unchanged by a different remote pulse. -/
theorem block_right (a' : KickSetting α') (j : Click) :
    ∑ i, S.block s W a b x i j = ∑ i, S.block s W a' b x i j := by
  unfold block
  rw [← integral_finsetSum _ fun i _ => S.integrable_block s W a b x i j,
    ← integral_finsetSum _ fun i _ => S.integrable_block s W a' b x i j]
  exact integral_congr_ae (ae_of_all _ fun _ => kickClicks_right _ _ _ _ _ j)

/-- One admitted station, with the other arm traced out. The auxiliary
pulse is arbitrary by `block_left` and provides no remote information. -/
def single (i : Click) : ℝ :=
  ∑ j, S.block s (S.solo s) a (.nominal 0) x i j

/-- Misses are included when only one station admits its atom. -/
theorem single_law : (∀ i, 0 ≤ S.single s a x i) ∧
    ∑ i, S.single s a x i = pairedWeight (S.solo s) x := by
  obtain ⟨hn, ht⟩ := S.block_law s (S.solo s) a (.nominal 0) x
  exact ⟨fun i => Finset.sum_nonneg fun j _ => hn i j, ht⟩

private lemma miss {γ : ℝ} (p : CertifiedPulse α) (q : CertifiedPulse γ) (u v : ℂ) :
    ∑ j, kickClicks p q u v none j = (3/20) * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  have ht := (BraggPair.outcome_scores p q u v).1
  simp only [kickClicks, Fintype.sum_option, lossyProb, Fin.sum_univ_two]
  linarith only [ht]

/-- A lone admitted atom scores −1 only if detected. -/
theorem single_negative :
    S.single s a x (some 1) ≤ (17/20) * pairedWeight (S.solo s) x := by
  have hm : S.single s a x none = (3/20) * pairedWeight (S.solo s) x := by
    unfold single block pairedWeight
    rw [← integral_finsetSum _ fun j _ => S.integrable_block s (S.solo s) a (.nominal 0) x none j]
    simp_rw [miss]
    rw [integral_const_mul]
    rfl
  obtain ⟨hn, ht⟩ := S.single_law s a x
  simp only [Fintype.sum_option, Fin.sum_univ_two] at ht
  linarith only [ht, hm, hn (some 0)]

/-- Weighted product of the two local scores on a relative ladder. -/
def productAt (k : Space3) : ℝ :=
  clickProduct (kickClicks (S.pulse a (k + s)) (S.pulse b (k + -s)) (x k) (x (k + kickQ)))

/-- Integrability of the local product score on a block of labels. -/
lemma integrable_productAt : IntegrableOn (S.productAt s a b x) W := by
  unfold productAt clickProduct
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (S.integrable_block s W a b x i j).const_mul _

/-- Integrating raw scores and taking the product score of the
integrated table give the same result. -/
lemma block_product :
    clickProduct (S.block s W a b x) = ∫ k in W, S.productAt s a b x k := by
  unfold clickProduct block productAt clickProduct
  have hi (i j : Click) := (S.integrable_block s W a b x i j).const_mul (value 1 i * value 1 j)
  simp only [← integral_const_mul]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  exact Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun j _ => hi i j).symm

variable (a₀ : KickSetting 0) (a₁ : KickSetting (Real.pi / 2))
  (b₀ : KickSetting (3 * Real.pi / 4)) (b₁ : KickSetting (5 * Real.pi / 4))

/-- The CHSH sum of the nine joint cells before division by any weight. -/
def blockScore : ℝ :=
  clickProduct (S.block s W a₀ b₀ x) + clickProduct (S.block s W a₀ b₁ x) +
  clickProduct (S.block s W a₁ b₀ x) - clickProduct (S.block s W a₁ b₁ x)

/-- Any affine bound in the input weight and squared mismatch passes
from individual ladders to the integrated detector table. -/
theorem block_lower_of_pointwise {C F : ℝ}
    (h : ∀ k, C * kickInput x k - F * kickDefect x k ≤
      S.productAt s a₀ b₀ x k + S.productAt s a₀ b₁ x k +
      S.productAt s a₁ b₀ x k - S.productAt s a₁ b₁ x k) :
    C * pairedWeight W x - F * (∫ k in W, kickDefect x k) ≤
      S.blockScore s W x a₀ a₁ b₀ b₁ := by
  have hac := S.integrable_productAt s W a₀ b₀ x
  have had := S.integrable_productAt s W a₀ b₁ x
  have hbc := S.integrable_productAt s W a₁ b₀ x
  have hbd := S.integrable_productAt s W a₁ b₁ x
  have hi := (integrable_kickInput x).integrableOn (s := W)
  have hj := (integrable_kickDefect x).integrableOn (s := W)
  have h₂ : IntegrableOn (fun k => S.productAt s a₀ b₀ x k + S.productAt s a₀ b₁ x k)
      W := hac.add had
  have h₃ : IntegrableOn (fun k => S.productAt s a₀ b₀ x k + S.productAt s a₀ b₁ x k +
      S.productAt s a₁ b₀ x k) W := h₂.add hbc
  simp only [pairedWeight, blockScore, block_product, ← integral_const_mul]
  rw [← integral_sub (hi.const_mul _) (hj.const_mul _),
    ← integral_add hac had, ← integral_add h₂ hbc,
    ← integral_sub h₃ hbd]
  exact integral_mono ((hi.const_mul C).sub (hj.const_mul F)) (h₃.sub hbd) h

/-- Different local frequencies are allowed in the two splitter estimates. -/
theorem block_lower :
    2.0698 * pairedWeight W x - 2.555 * (∫ k in W, kickDefect x k) ≤
      S.blockScore s W x a₀ a₁ b₀ b₁ := by
  apply block_lower_of_pointwise
  intro k
  simp only [productAt, kickInput, kickDefect, clickProduct_kickClicks]
  exact ladderScore_lower _ _ _ _ _ _

end

end PhyslibColdAtoms.Scattering.KickSelection
