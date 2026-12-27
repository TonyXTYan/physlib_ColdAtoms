/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.BoostBell

/-!
# Averaging the detector law over total momentum

## Overview

The source draws a half total momentum s from a fixed probability law.
The relative packet is the same in each sector. The local pulse settings
do not depend on s. Joint measurability in s and the relative label k
allows a continuous distribution as well as a discrete mixture.

## Key results

* `KickSelection.measurable_boostTable` includes the moving filter
  boundaries and the local transition amplitudes.
* `KickSelection.mixed_law` gives nine nonnegative probabilities that
  sum to one after averaging.
* `KickSelection.mixed_marginals` retains both local marginals.
* `KickSelection.mixed_chsh` identifies the CHSH expectation with the
  average of the sector expectations.

## Hypotheses

The distribution describes a classical mixture of total momenta.
The incident relative weight is nonzero. The geometric overlap
conditions need only hold almost surely.
-/

namespace PhyslibColdAtoms.Scattering.KickSelection

open MeasureTheory Set PhyslibQuantumMechanics.Bell
noncomputable section

private lemma moving_integral {W : Space3 → Set Space3}
    (hW : ∀ s, MeasurableSet (W s)) (hu : MeasurableSet {p : Space3 × Space3 | p.2 ∈ W p.1})
    {f : Space3 → Space3 → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable fun s => ∫ k in W s, f s k := by
  classical
  have hm : Measurable (Function.uncurry fun s => (W s).indicator (f s)) := by
    convert hf.indicator hu using 1
    ext ⟨s, k⟩
    simp [Function.uncurry, indicator]
  have hi := (hm.stronglyMeasurable.integral_prod_right (ν := volume)).measurable
  simpa only [integral_indicator (hW _)] using hi

variable (S : KickSelection) (x : SquareIntegrable)
  {α β α' β' : ℝ} (a : KickSetting α) (b : KickSetting β)

private lemma measurable_block {W : Space3 → Set Space3} (hW : ∀ s, MeasurableSet (W s))
    (hu : MeasurableSet {p : Space3 × Space3 | p.2 ∈ W p.1}) (i j : Click) :
    Measurable fun s => S.block s (W s) a b x i j := by
  have hx := (Lp.stronglyMeasurable x).measurable
  unfold block
  refine moving_integral hW hu ?_
  exact measurable_ladder_counts
    (fun p : Space3 × Space3 => S.pulse a (p.2 + p.1))
    (fun p => S.pulse b (p.2 + -p.1))
    (fun l => (S.measurable_negative a l).comp (measurable_snd.add measurable_fst))
    (fun l => (S.measurable_negative b l).comp (measurable_snd.add measurable_fst.neg))
    (hx.comp measurable_snd) (hx.comp (measurable_snd.add_const kickQ)) i j

private lemma admissible :
    MeasurableSet {p : Space3 × Space3 | p.2 ∈ S.localLabels p.1} ∧
    MeasurableSet {p : Space3 × Space3 | p.2 ∈ S.localLabels (-p.1)} :=
  ⟨S.measurable.preimage (measurable_snd.add measurable_fst),
    S.measurable.preimage (measurable_snd.add measurable_fst.neg)⟩

/-- Joint admission weight is measurable in the unobserved half momentum. -/
lemma measurable_jointWeight : Measurable fun s => pairedWeight (S.joint s) x := by
  have hx := (Lp.stronglyMeasurable x).measurable
  unfold pairedWeight
  refine moving_integral S.measurable_joint (S.admissible.1.inter S.admissible.2) ?_
  exact ((hx.comp measurable_snd).norm.pow_const 2).add
    ((hx.comp (measurable_snd.add_const kickQ)).norm.pow_const 2)

private lemma measurable_single (i : Click) : Measurable fun s => S.single s a x i :=
  Finset.measurable_sum _ fun j _ =>
    S.measurable_block x a (.nominal 0) S.measurable_solo
      (S.admissible.1.diff S.admissible.2) i j

/-- Rejection at both stations is measurable in the sector momentum. -/
lemma measurable_unseen : Measurable fun s => S.unseen s x := by
  have h (s : Space3) : MeasurableSet (pairedRegion (S.eitherSide s))ᶜ :=
    (measurableSet_pairedRegion (S.measurable_eitherSide s)).compl
  have hW := measurableSet_pairedRegion S.measurable
  have hl : MeasurableSet {p : Space3 × Space3 | p.2 + p.1 ∈ pairedRegion S.labels} :=
    hW.preimage (measurable_snd.add measurable_fst)
  have hr : MeasurableSet {p : Space3 × Space3 | p.2 + -p.1 ∈ pairedRegion S.labels} :=
    hW.preimage (measurable_snd.add measurable_fst.neg)
  unfold unseen
  refine moving_integral h ?_ (((Lp.stronglyMeasurable x).measurable.comp measurable_snd).norm.pow_const 2)
  -- Both rejected means that neither of the two local unions accepts.
  convert (hl.union hr).compl using 1
  ext ⟨s, k⟩
  simp only [mem_ofPred_eq, mem_compl_iff, mem_union, local_filter]
  simp only [eitherSide, pairedRegion, image_union, mem_union]
  tauto

/-- Each full detector cell is measurable in the source momentum. -/
theorem measurable_boostTable (i j : Click) :
    Measurable fun s => S.boostTable s x a b i j := by
  have hm := S.measurable_block x a b S.measurable_joint
    (S.admissible.1.inter S.admissible.2) i j
  have hl := S.measurable_single x a i
  have hr := (S.measurable_single x b j).comp (measurable_neg : Measurable fun s : Space3 => -s)
  have hu := S.measurable_unseen x
  have cond (P : Prop) [Decidable P] {f : Space3 → ℝ} (hf : Measurable f) :
      Measurable (fun s => if P then f s else 0) := by
    by_cases hp : P
    · simpa only [ite_eq_left hp] using hf
    · simp only [ite_eq_right hp]
      exact measurable_const
  exact (((hm.add (cond (j = none) hl)).add (cond (i = none) hr)).add
    (cond (i = none ∧ j = none) hu)).div_const _

variable (ν : Measure Space3)

/-- Average over sectors with the same pulse choices in every sector. -/
def mixedTable (i j : Click) : ℝ := ∫ s, S.boostTable s x a b i j ∂ν

variable [IsProbabilityMeasure ν] (ho : ∀ᵐ s ∂ν, S.Overlap s) (hx : 0 < ‖x‖ ^ 2)
include ho hx

/-- The integral over the source distribution exists for each cell. -/
lemma integrable_boostTable (i j : Click) :
    Integrable (fun s => S.boostTable s x a b i j) ν := by
  refine (integrable_const (μ := ν) (1 : ℝ)).mono'
    (S.measurable_boostTable x a b i j).aestronglyMeasurable ?_
  filter_upwards [ho] with s hs
  obtain ⟨hn, ht⟩ := S.boost_law s x a b hs hx
  rw [Real.norm_of_nonneg (hn i j), ← ht]
  exact (Finset.single_le_sum (f := S.boostTable s x a b i) (fun j _ => hn i j)
    (Finset.mem_univ j)).trans (Finset.single_le_sum
      (fun i _ => Finset.sum_nonneg fun j _ => hn i j) (Finset.mem_univ i))

/-- Nonnegativity and normalisation survive averaging over the source. -/
theorem mixed_law :
    (∀ i j, 0 ≤ S.mixedTable x a b ν i j) ∧
      ∑ i, ∑ j, S.mixedTable x a b ν i j = 1 := by
  constructor
  · intro i j
    exact integral_nonneg_of_ae (ho.mono fun s h => (S.boost_law s x a b h hx).1 i j)
  · have hi := S.integrable_boostTable x a b ν ho hx
    unfold mixedTable
    simp only [← integral_finsetSum _ fun j _ => hi _ j]
    rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
    exact (integral_congr_ae (g := fun _ => (1 : ℝ))
      (ho.mono fun s h => (S.boost_law s x a b h hx).2)).trans (by simp)

/-- Neither marginal depends on the pulse chosen at the other station. -/
theorem mixed_marginals (a' : KickSetting α') (b' : KickSetting β') (i j : Click) :
    (∑ l, S.mixedTable x a b ν i l) = (∑ l, S.mixedTable x a b' ν i l) ∧
    (∑ l, S.mixedTable x a b ν l j) = (∑ l, S.mixedTable x a' b ν l j) := by
  unfold mixedTable
  constructor
  · rw [← integral_finsetSum _ fun l _ => S.integrable_boostTable x a b ν ho hx i l,
      ← integral_finsetSum _ fun l _ => S.integrable_boostTable x a b' ν ho hx i l]
    exact integral_congr_ae (ae_of_all _ fun s => S.boost_left s x a b b' i)
  · rw [← integral_finsetSum _ fun l _ => S.integrable_boostTable x a b ν ho hx l j,
      ← integral_finsetSum _ fun l _ => S.integrable_boostTable x a' b ν ho hx l j]
    exact integral_congr_ae (ae_of_all _ fun s => S.boost_right s x a b a' j)

/-- A sector correlation is integrable against the common source law. -/
lemma integrable_physicalProduct :
    Integrable (fun s => clickProduct (S.boostTable s x a b)) ν := by
  unfold clickProduct
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (S.integrable_boostTable x a b ν ho hx i j).const_mul _

/-- The full correlation is the source average of the sector correlations. -/
theorem mixed_product :
    clickProduct (S.mixedTable x a b ν) =
      ∫ s, clickProduct (S.boostTable s x a b) ∂ν := by
  have hi (i j : Click) :=
    (S.integrable_boostTable x a b ν ho hx i j).const_mul (value 1 i * value 1 j)
  unfold clickProduct mixedTable
  simp only [← integral_const_mul]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  exact Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun j _ => hi i j).symm

variable (a₀ : KickSetting 0) (a₁ : KickSetting (Real.pi / 2))
  (b₀ : KickSetting (3 * Real.pi / 4)) (b₁ : KickSetting (5 * Real.pi / 4))

/-- Signed CHSH on the single observed table at each setting pair. -/
def mixedCHSH : ℝ :=
  clickProduct (S.mixedTable x a₀ b₀ ν) + clickProduct (S.mixedTable x a₀ b₁ ν) +
    clickProduct (S.mixedTable x a₁ b₀ ν) - clickProduct (S.mixedTable x a₁ b₁ ν)

/-- The sector CHSH score is integrable against the source law. -/
theorem integrable_boostCHSH :
    Integrable (fun s => S.boostCHSH s x a₀ a₁ b₀ b₁) ν :=
  ((S.integrable_physicalProduct x a₀ b₀ ν ho hx).add
    (S.integrable_physicalProduct x a₀ b₁ ν ho hx)).add
      (S.integrable_physicalProduct x a₁ b₀ ν ho hx) |>.sub
        (S.integrable_physicalProduct x a₁ b₁ ν ho hx)

/-- The signed CHSH combination commutes with the setting-independent mixture. -/
theorem mixed_chsh :
    S.mixedCHSH x ν a₀ a₁ b₀ b₁ = ∫ s, S.boostCHSH s x a₀ a₁ b₀ b₁ ∂ν := by
  have h := S.integrable_physicalProduct x a₀ b₀ ν ho hx
  have h' := S.integrable_physicalProduct x a₀ b₁ ν ho hx
  have h₂ := S.integrable_physicalProduct x a₁ b₀ ν ho hx
  have h₃ := S.integrable_physicalProduct x a₁ b₁ ν ho hx
  have h₄ : Integrable (fun s => clickProduct (S.boostTable s x a₀ b₀) +
      clickProduct (S.boostTable s x a₀ b₁)) ν := h.add h'
  have h₅ : Integrable (fun s => clickProduct (S.boostTable s x a₀ b₀) +
      clickProduct (S.boostTable s x a₀ b₁) + clickProduct (S.boostTable s x a₁ b₀)) ν :=
    h₄.add h₂
  simp only [mixedCHSH, mixed_product _ _ _ _ _ ho hx, boostCHSH]
  rw [integral_sub h₅ h₃, integral_add h₄ h₂, integral_add h h']

end

end PhyslibColdAtoms.Scattering.KickSelection
