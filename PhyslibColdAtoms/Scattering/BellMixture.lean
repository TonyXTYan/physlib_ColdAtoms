/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.BoostEvidence

/-!
# Averaging Bell records over a common source of variation

## Overview

For each of the four setting pairs, average all nine probabilities
over the same distribution. The recorded correlations and CHSH score
average linearly. Common bounds on the CHSH score and the fourth
correlation survive even if an auxiliary bound varies between sectors.

## Key results

* `BellLaw.mixture` gives the averaged table, including all misses.
* `BellLaw.mixture_product` and `BellLaw.mixture_chsh` identify its scores.
* `BellLaw.mixture_bounds` preserves the joint inequalities used for
  the fixed-count product test.

## Hypotheses

The mixing law is a probability measure independent of the settings.
Only the conditional record probabilities need to be measurable up to
null sets. The result describes a single trial. Applying a product test
to repeated records also requires independent draws from the same law.
-/

namespace PhyslibColdAtoms.Scattering.BellLaw

open MeasureTheory PhyslibQuantumMechanics.Bell
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (Q : Ω → BellLaw) (hm : ∀ a b i j, AEStronglyMeasurable (fun w => (Q w).cell a b i j) μ)

include hm in
private lemma integrable_cell (a b : Bool) (i j : Click) :
    Integrable (fun w => (Q w).cell a b i j) μ := by
  refine (integrable_const (μ := μ) (1 : ℝ)).mono' (hm a b i j) (ae_of_all _ fun w => ?_)
  have hn := (Q w).nonneg a b
  rw [Real.norm_of_nonneg (hn i j), ← (Q w).total a b]
  exact (Finset.single_le_sum (f := (Q w).cell a b i) (fun j _ => hn i j)
    (Finset.mem_univ j)).trans (Finset.single_le_sum
      (fun i _ => Finset.sum_nonneg fun j _ => hn i j) (Finset.mem_univ i))

/-- Average every conditional record probability against the same law. -/
def mixture : BellLaw where
  cell a b i j := ∫ w, (Q w).cell a b i j ∂μ
  nonneg a b i j := integral_nonneg fun w => (Q w).nonneg a b i j
  total a b := by
    have hi := integrable_cell μ Q hm a b
    simp only [← integral_finsetSum _ fun j _ => hi _ j]
    rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
    simp only [BellLaw.total, integral_const, probReal_univ, one_smul]

include hm in
private lemma integrable_product (a b : Bool) :
    Integrable (fun w => clickProduct ((Q w).cell a b)) μ := by
  unfold clickProduct
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (integrable_cell μ Q hm a b i j).const_mul _

/-- The product correlation is the average of the conditional correlations. -/
theorem mixture_product (a b : Bool) :
    clickProduct ((mixture μ Q hm).cell a b) =
      ∫ w, clickProduct ((Q w).cell a b) ∂μ := by
  have hi (i j : Click) := (integrable_cell μ Q hm a b i j).const_mul (value 1 i * value 1 j)
  simp only [clickProduct, mixture, ← integral_const_mul]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  exact Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun j _ => hi i j).symm

include hm in
private lemma integrable_chsh : Integrable (fun w => (Q w).chsh) μ :=
  let h := integrable_product μ Q hm
  (((h false false).add (h false true)).add (h true false)).sub (h true true)

/-- The same distribution at all four setting pairs preserves the CHSH average. -/
theorem mixture_chsh : (mixture μ Q hm).chsh = ∫ w, (Q w).chsh ∂μ := by
  have h := integrable_product μ Q hm
  have h₁ := (h false false).fun_add (h false true)
  have h₂ := h₁.fun_add (h true false)
  simp only [chsh, mixture_product]
  rw [integral_sub h₂ (h true true), integral_add h₁ (h true false),
    integral_add (h false false) (h false true)]

/-- Common bounds on score and disagreement survive mixing. The auxiliary
number u need not be a measurable choice. The conditional CHSH score
provides a measurable upper bound on u, which relaxes the disagreement
inequality when r is nonnegative. -/
theorem mixture_bounds {f z r : ℝ} (hz : 0 < z) (hr : 0 ≤ r)
    (h : ∀ᵐ w ∂μ, ∃ u : ℝ, f ≤ u ∧ 2 + z * u ≤ (Q w).chsh ∧
      1 - r * u ≤ clickProduct ((Q w).cell true true)) :
    ∃ u : ℝ, f ≤ u ∧ 2 + z * u ≤ (mixture μ Q hm).chsh ∧
      1 - r * u ≤ clickProduct ((mixture μ Q hm).cell true true) := by
  let U := fun w => ((Q w).chsh - 2) / z
  have hU : Integrable U μ :=
    ((integrable_chsh μ Q hm).sub (integrable_const _)).div_const z
  have hu : ∀ᵐ w ∂μ, f ≤ U w ∧ 1 - r * U w ≤ clickProduct ((Q w).cell true true) := by
    filter_upwards [h] with w hw
    obtain ⟨u, hf, hs, hc⟩ := hw
    have he : u ≤ U w := (le_div_iff₀ hz).mpr (by linarith only [hs])
    exact ⟨hf.trans he, (sub_le_sub_left (mul_le_mul_of_nonneg_left he hr) 1).trans hc⟩
  refine ⟨∫ w, U w ∂μ, ?_, ?_, ?_⟩
  · simpa using integral_mono_ae (integrable_const f) hU (hu.mono fun _ h => h.1)
  · unfold U
    rw [mixture_chsh, integral_div, integral_sub (integrable_chsh μ Q hm) (integrable_const _),
      integral_const, probReal_univ, one_smul, mul_div_cancel₀ _ hz.ne']
    linarith
  · have hc := integral_mono_ae ((integrable_const (1 : ℝ)).sub (hU.const_mul r))
      (integrable_product μ Q hm true true) (hu.mono fun _ h => h.2)
    simp only [Pi.sub_apply] at hc
    rw [integral_sub (integrable_const _) (hU.const_mul r), integral_const_mul,
      integral_const, probReal_univ, one_smul] at hc
    rw [mixture_product]
    exact hc

end

end PhyslibColdAtoms.Scattering.BellLaw
