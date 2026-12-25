/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.DiluteGas.SoftAverage

/-!
# `N` atoms in a box: the energy is at least that of the coupling `4πħ²a/m`

## Overview

`N` atoms of mass `m` in a cube of side `ℓ` repel each other by a potential of short range, of any
strength, or with a hard core. With `g = 4πħ²a/m`, where `a` is the scattering length of two atoms, their
energy is at least

  `(g/2) N(N-1)/ℓ³`

up to factors that tend to one for a large box. The statement holds for **every** wave of the `N` atoms,
with any correlations and any symmetry, and no condition at the walls. In perturbation theory with the
bare potential one would find `∫V d³x` in place of `g`, which can be much larger or infinite.

## Idea

A small share `ε` of the kinetic energy is kept. The rest, with the potential, is traded for the soft
potential of Dyson's lemma. That one is weak enough that the kept kinetic energy holds the wave nearly
constant, and then the energy is the average of the soft potential. Lieb and Yngvason use Temple's
inequality for the last step. Here it is done by hand, from `|Ψ|² ≥ (1-δ)|c|² - |Ψ-c|²/δ`.

## Key results

* `boxEnergy` : the energy of `N` atoms in the cube.
* `mean_energy_ge` : the bound for the averages over the cube.
* `boxEnergy_ge` : **the bound in physical units.**

## References

* E. H. Lieb, J. Yngvason, Phys. Rev. Lett. 80, 2504 (1998).
-/

namespace PhyslibColdAtoms.DiluteGas

open MeasureTheory Finset Function Filter Constants
open ManyAtoms (Pos)
open Scattering (ShortRange Space3)
open scoped ENNReal Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ShortRange} {ℓ : ℝ}

/-! ## A. Integrals over the cube -/

/-- The positions of all atoms in the cube. -/
def boxes (ι : Type*) (ℓ : ℝ) : Set (ι → Pos 3) := Set.univ.pi fun _ => cube ℓ

omit [Fintype ι] [DecidableEq ι] in
lemma isCompact_boxes : IsCompact (boxes ι ℓ) := isCompact_univ_pi fun _ => isCompact_cube

omit [DecidableEq ι] in
lemma measurableSet_boxes : MeasurableSet (boxes ι ℓ) := MeasurableSet.univ_pi fun _ => measurableSet_cube

omit [DecidableEq ι] in
/-- Averages over the cube are integrals over the volume, divided by it. -/
lemma pi_cubeUnif_eq (hℓ : 0 < ℓ) : (Measure.pi fun _ : ι => cubeUnif ℓ) =
    (ENNReal.ofReal ((ℓ ^ 3) ^ Fintype.card ι))⁻¹ • volume.restrict (boxes ι ℓ) := by
  have := cubeUnif_isProbability hℓ
  refine Measure.pi_eq fun s hs => ?_
  rw [_root_.smul_apply, Measure.restrict_apply (MeasurableSet.univ_pi hs), boxes,
    ← Set.pi_inter_distrib, volume_pi, Measure.pi_pi]
  have h1 : ∀ i, cubeUnif ℓ (s i) = (ENNReal.ofReal (ℓ ^ 3))⁻¹ * volume (s i ∩ cube ℓ) := fun i => by
    rw [cubeUnif_eq hℓ, _root_.smul_apply, Measure.restrict_apply (hs i), smul_eq_mul]
  simp only [h1, prod_mul_distrib, prod_const, card_univ, smul_eq_mul]
  rw [ENNReal.ofReal_pow (by positivity), ENNReal.inv_pow]

omit [DecidableEq ι] in
lemma integral_mean (hℓ : 0 < ℓ) (g : (ι → Pos 3) → ℝ) :
    ∫ X, g X ∂(Measure.pi fun _ : ι => cubeUnif ℓ) =
      ((ℓ ^ 3) ^ Fintype.card ι)⁻¹ * ∫ X in boxes ι ℓ, g X := by
  rw [pi_cubeUnif_eq hℓ, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul]

omit [DecidableEq ι] in
lemma integrableOn_boxes {g : (ι → Pos 3) → ℝ} (hg : Continuous g) : IntegrableOn g (boxes ι ℓ) :=
  hg.continuousOn.integrableOn_compact isCompact_boxes

omit [DecidableEq ι] in
lemma integrableOn_repulsion {Ψ : (ι → Pos 3) → ℂ} (hΨ : IsWave S Ψ) (i j : ι) :
    IntegrableOn (fun X => S.U (eucl (X i - X j)) * ‖Ψ X‖ ^ 2) (boxes ι ℓ) := by
  have h1 : IntegrableOn (fun X => ‖Ψ X‖ ^ 2) (boxes ι ℓ) :=
    integrableOn_boxes (hΨ.contDiff.continuous.norm.pow 2)
  refine h1.bdd_mul (c := S.bound) ?_ (ae_of_all _ fun X => ?_)
  · exact (S.boundedBy.meas.comp (continuous_eucl.comp (by fun_prop)).measurable).aestronglyMeasurable
  · rw [Real.norm_eq_abs]; exact S.boundedBy.abs_le _

lemma integrableOn_atomDensity {Ψ : (ι → Pos 3) → ℂ} (hΨ : IsWave S Ψ) (i : ι) :
    IntegrableOn (atomDensity S Ψ i) (boxes ι ℓ) :=
  (integrableOn_boxes (continuous_gradAt hΨ.contDiff i)).add
    (integrable_finsetSum _ fun j _ => integrableOn_repulsion hΨ i j)

lemma atomDensity_ge (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r) {Ψ : (ι → Pos 3) → ℂ} (hΨ : IsWave S Ψ) (i : ι)
    (X : ι → Pos 3) : gradAt i Ψ X ≤ atomDensity S Ψ i X :=
  le_add_of_nonneg_right (sum_nonneg fun _ hj => hΨ.repulsion_nonneg hU X (ne_of_mem_erase hj).symm)

lemma integrableOn_partDensity {Ψ : (ι → Pos 3) → ℂ} (hΨ : IsWave S Ψ) {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (R : ℝ) (i : ι) : IntegrableOn (partDensity S d R Ψ i) (boxes ι ℓ) := by
  refine Integrable.add ?_ (integrable_finsetSum _ fun j _ => integrableOn_repulsion hΨ i j)
  refine (integrableOn_boxes (continuous_gradAt hΨ.contDiff i)).bdd_mul (c := 1)
    (measurable_share_at d R _ i).aestronglyMeasurable (ae_of_all _ fun X => ?_)
  change ‖share d R _ X (X i)‖ ≤ 1
  rw [Real.norm_of_nonneg (share_nonneg hd1 _ _ _ _)]
  exact share_le hd0 _ _ _ _

lemma partDensity_nonneg (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r) {Ψ : (ι → Pos 3) → ℂ} (hΨ : IsWave S Ψ)
    {d : ℝ} (hd1 : d ≤ 1) (R : ℝ) (i : ι) (X : ι → Pos 3) : 0 ≤ partDensity S d R Ψ i X :=
  add_nonneg (mul_nonneg (share_nonneg hd1 _ _ _ _) (gradAt_nonneg Ψ i X))
    (sum_nonneg fun _ hj => hΨ.repulsion_nonneg hU X (ne_of_mem_erase hj).symm)

/-- A share `ε` of all kinetic energy and the rest near other atoms. -/
lemma partDensity_ge (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r) {Ψ : (ι → Pos 3) → ℂ} (hΨ : IsWave S Ψ)
    {d ε : ℝ} (hε : 0 ≤ ε) (hd : d ≤ 1 - ε) (R : ℝ) (i : ι) (X : ι → Pos 3) :
    ε * gradAt i Ψ X + (1 - ε) * partDensity S 1 R Ψ i X ≤ partDensity S d R Ψ i X := by
  have h1 := mul_le_mul_of_nonneg_right (share_split hd R (univ.erase i) X (X i)) (gradAt_nonneg Ψ i X)
  have h2 : 0 ≤ ∑ j ∈ univ.erase i, S.U (eucl (X i - X j)) * ‖Ψ X‖ ^ 2 :=
    sum_nonneg fun _ hj => hΨ.repulsion_nonneg hU X (ne_of_mem_erase hj).symm
  have h3 := mul_nonneg hε h2
  unfold partDensity
  linarith

/-- Dyson's lemma for all atoms, with integrals of real functions. -/
theorem dyson_many (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r) {w : ℝ → ℝ} {b : ℝ} (hw : IsSoft S w b)
    {Ψ : (ι → Pos 3) → ℂ} (hΨ : IsWave S Ψ) {R : ℝ} (hR : ∀ r, R ≤ r → w r = 0) :
    S.scatteringLength * ∫ X in boxes ι ℓ, (∑ i, softAt w i X) * ‖Ψ X‖ ^ 2 ≤
      ∫ X in boxes ι ℓ, ∑ i, partDensity S 1 R Ψ i X := by
  have ha : 0 ≤ S.scatteringLength := S.core_nonneg.trans (S.core_le_scatteringLength hU)
  have hb : 0 ≤ b := (hw.nonneg 0).trans (hw.le 0)
  have hn : ∀ i X, 0 ≤ softAt (ι := ι) w i X := fun i X => nearest_nonneg hw.nonneg _ _ _
  have i1 : ∀ i, IntegrableOn (fun X => softAt w i X * ‖Ψ X‖ ^ 2) (boxes ι ℓ) := fun i => by
    have h1 : IntegrableOn (fun X => ‖Ψ X‖ ^ 2) (boxes ι ℓ) :=
      integrableOn_boxes (hΨ.contDiff.continuous.norm.pow 2)
    refine h1.bdd_mul (c := b) (measurable_softAt hw.meas i).aestronglyMeasurable (ae_of_all _ fun X => ?_)
    rw [Real.norm_of_nonneg (hn i X)]
    exact nearest_le hb hw.le _ _ _
  simp only [sum_mul]
  rw [integral_finsetSum _ fun i _ => i1 i,
    integral_finsetSum _ fun i _ => integrableOn_partDensity hΨ zero_le_one le_rfl R i, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h1 := dyson_atom hU hw hΨ (convex_cube (ℓ := ℓ)) measurableSet_cube hR i
  have h2 : ∀ X, 0 ≤ partDensity S 1 R Ψ i X := fun X =>
    partDensity_nonneg hU hΨ le_rfl R i X
  rw [← integral_const_mul]
  refine (ENNReal.ofReal_le_ofReal_iff (integral_nonneg h2)).1 ?_
  rw [ofReal_integral_eq_lintegral_ofReal ((i1 i).const_mul _)
      (ae_of_all _ fun X => mul_nonneg ha (mul_nonneg (hn i X) (sq_nonneg _))),
    ofReal_integral_eq_lintegral_ofReal (integrableOn_partDensity hΨ zero_le_one le_rfl R i) (ae_of_all _ h2)]
  exact h1

/-! ## B. A weak potential and a gap -/

/-- For a wave that is nearly the constant `c`: `|z|² ≥ (1-δ)|c|² - |z-c|²/δ`. -/
lemma norm_sq_ge (z c : ℂ) {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) :
    (1 - δ) * ‖c‖ ^ 2 - δ⁻¹ * ‖z - c‖ ^ 2 ≤ ‖z‖ ^ 2 := by
  have h2 : ‖c‖ ≤ ‖z‖ + ‖z - c‖ := by
    calc ‖c‖ = ‖z - (z - c)‖ := by rw [sub_sub_cancel]
      _ ≤ _ := norm_sub_le _ _
  have h3 : ‖c‖ ^ 2 ≤ (‖z‖ + ‖z - c‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have h4 := mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 h1)
  have h5 : (1 - δ) * (‖z‖ + ‖z - c‖) ^ 2 ≤ ‖z‖ ^ 2 + δ⁻¹ * ‖z - c‖ ^ 2 := by
    have e : ‖z‖ ^ 2 + δ⁻¹ * ‖z - c‖ ^ 2 - (1 - δ) * (‖z‖ + ‖z - c‖) ^ 2 =
        δ⁻¹ * ((δ * ‖z‖ - (1 - δ) * ‖z - c‖) ^ 2 + δ * ‖z - c‖ ^ 2) := by
      field_simp
      ring
    have : 0 ≤ δ⁻¹ * ((δ * ‖z‖ - (1 - δ) * ‖z - c‖) ^ 2 + δ * ‖z - c‖ ^ 2) := by positivity
    linarith
  linarith

/-- **The energy per volume of configuration space**, in units of `ħ²/2m`. A share `ε` of the kinetic
energy holds the wave together against the soft potential; `δ` is the price. The share
`d ≤ 1 - ε` of the kinetic energy farther than `R` from all other atoms is not needed. -/
theorem mean_energy_ge (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r) (hℓ : 0 < ℓ) {w : ℝ → ℝ} {b : ℝ}
    (hw : IsSoft S w b) {Ψ : (ι → Pos 3) → ℂ} (hΨ : IsWave S Ψ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {R : ℝ} (hR : ∀ r, R ≤ r → w r = 0) {d : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ 1 - ε)
    (hδ : S.scatteringLength * (Fintype.card ι * b) * ℓ ^ 2 / ε ≤ 1) {M : ℝ}
    (hM : M ≤ ∫ X, ∑ i, softAt w i X ∂(Measure.pi fun _ : ι => cubeUnif ℓ)) :
    (1 - ε) * (1 - S.scatteringLength * (Fintype.card ι * b) * ℓ ^ 2 / ε) *
        (S.scatteringLength * M) * ∫ X, ‖Ψ X‖ ^ 2 ∂(Measure.pi fun _ : ι => cubeUnif ℓ) ≤
      ∫ X, ∑ i, partDensity S d R Ψ i X ∂(Measure.pi fun _ : ι => cubeUnif ℓ) := by
  have := cubeUnif_isProbability hℓ
  set μ := Measure.pi fun _ : ι => cubeUnif ℓ with hμ
  have ha : 0 ≤ S.scatteringLength := S.core_nonneg.trans (S.core_le_scatteringLength hU)
  have hb : 0 ≤ b := (hw.nonneg 0).trans (hw.le 0)
  set a := S.scatteringLength
  set B : ℝ := Fintype.card ι * b with hB
  have hB0 : 0 ≤ B := by positivity
  set W : (ι → Pos 3) → ℝ := fun X => ∑ i, softAt w i X with hW
  have hW0 : ∀ X, 0 ≤ W X := fun X => sum_nonneg fun i _ => nearest_nonneg hw.nonneg _ _ _
  have hWB : ∀ X, W X ≤ B := fun X => by
    refine (sum_le_sum fun i _ => nearest_le hb hw.le _ _ _).trans_eq ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
  have hWm : Measurable W := Finset.measurable_sum _ fun i _ => measurable_softAt hw.meas i
  have hcont := hΨ.contDiff.continuous
  have iC : ∀ {g : (ι → Pos 3) → ℝ}, Continuous g → Integrable g μ := fun hg =>
    integrable_of_continuous_pi isCompact_cube ae_cubeUnif hg
  have iWg : ∀ {g : (ι → Pos 3) → ℝ}, Continuous g → Integrable (fun X => W X * g X) μ := fun hg =>
    (iC hg).bdd_mul (c := B) hWm.aestronglyMeasurable (ae_of_all _ fun X => by
      rw [Real.norm_of_nonneg (hW0 X)]; exact hWB X)
  have iΨ : Integrable Ψ μ := by
    obtain ⟨C, hC⟩ := (isCompact_boxes (ι := ι) (ℓ := ℓ)).exists_bound_of_continuousOn hcont.continuousOn
    refine Integrable.of_bound hcont.measurable.aestronglyMeasurable C ?_
    filter_upwards [ae_pi_mem (ι := ι) ae_cubeUnif] with X hX using hC X hX
  set c := ∫ X, Ψ X ∂μ with hc
  set n := ∫ X, ‖Ψ X‖ ^ 2 ∂μ with hn
  set D := ∫ X, ∑ i, partDensity S 1 R Ψ i X ∂μ with hD
  set D₀ := ∑ i, ∫ X, gradAt i Ψ X ∂μ with hD₀
  set wbar := ∫ X, W X ∂μ with hwbar
  have hwbar0 : 0 ≤ wbar := integral_nonneg hW0
  have hwbarB : wbar ≤ B := by
    have := integral_mono (μ := μ) (integrable_of_bdd hWm.aestronglyMeasurable (C := B) fun X => by
      rw [Real.norm_of_nonneg (hW0 X)]; exact hWB X) (integrable_const B) hWB
    simpa using this
  have hn0 : 0 ≤ n := integral_nonneg fun X => sq_nonneg _
  -- the deviation from the mean
  have hdev : ∫ X, ‖Ψ X - c‖ ^ 2 ∂μ = n - ‖c‖ ^ 2 := by
    have h1 : Integrable (fun X => (inner ℝ (Ψ X) c : ℝ)) μ := iΨ.inner_const c
    have h2 : ∫ X, (inner ℝ (Ψ X) c : ℝ) ∂μ = ‖c‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← integral_inner iΨ c]
      exact integral_congr_ae (ae_of_all _ fun x => real_inner_comm _ _)
    simp only [norm_sub_sq_real]
    have i3 : Integrable (fun X => ‖Ψ X‖ ^ 2 - 2 * (inner ℝ (Ψ X) c : ℝ)) μ :=
      (iC (hcont.norm.pow 2)).sub (h1.const_mul 2)
    rw [integral_add i3 (integrable_const _),
      integral_sub (f := fun X => ‖Ψ X‖ ^ 2) (iC (hcont.norm.pow 2)) (h1.const_mul 2),
      integral_const_mul, h2, ← hn]
    simp
    ring
  have hv0 : 0 ≤ n - ‖c‖ ^ 2 := by
    rw [← hdev]; exact integral_nonneg fun X => sq_nonneg _
  -- kinetic energy
  have hgap := box_gap hℓ hΨ.contDiff
  have hDE : ∀ g : (ι → Pos 3) → ℝ, ∫ X, g X ∂μ = ((ℓ ^ 3) ^ Fintype.card ι)⁻¹ * ∫ X in boxes ι ℓ, g X :=
    integral_mean hℓ
  have hK0 : 0 ≤ ((ℓ ^ 3) ^ Fintype.card ι)⁻¹ := by positivity
  have hsum : ε * D₀ + (1 - ε) * D ≤ ∫ X, ∑ i, partDensity S d R Ψ i X ∂μ := by
    have hd1 : d ≤ 1 := by linarith
    have j1 : IntegrableOn (fun X => ∑ i, gradAt i Ψ X) (boxes ι ℓ) :=
      integrable_finsetSum _ fun i _ => integrableOn_boxes (continuous_gradAt hΨ.contDiff i)
    have j2 : ∀ {d : ℝ}, 0 ≤ d → d ≤ 1 → IntegrableOn (fun X => ∑ i, partDensity S d R Ψ i X) (boxes ι ℓ) :=
      fun h0 h1 => integrable_finsetSum _ fun i _ => integrableOn_partDensity hΨ h0 h1 R i
    rw [hD₀, ← integral_finsetSum _ fun i _ => iC (continuous_gradAt hΨ.contDiff i), hD, hDE, hDE, hDE,
      mul_left_comm, mul_left_comm (1 - ε), ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hK0
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (j1.const_mul ε) ((j2 zero_le_one le_rfl).const_mul (1 - ε))]
    refine integral_mono ((j1.const_mul ε).add ((j2 zero_le_one le_rfl).const_mul (1 - ε))) (j2 hd0 hd1)
      fun X => ?_
    simp only [mul_sum]
    rw [← sum_add_distrib]
    exact sum_le_sum fun i _ => partDensity_ge hU hΨ hε.le hd R i X
  have hdys : a * ∫ X, W X * ‖Ψ X‖ ^ 2 ∂μ ≤ D := by
    rw [hD, hDE, hDE, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (dyson_many hU hw hΨ hR) hK0
  have hD0 : 0 ≤ D := integral_nonneg fun X => sum_nonneg fun i _ => partDensity_nonneg hU hΨ le_rfl R i X
  have hD₀0 : 0 ≤ D₀ := sum_nonneg fun i _ => integral_nonneg fun X => gradAt_nonneg Ψ i X
  have h1ε : 0 ≤ 1 - ε := sub_nonneg.2 hε1
  have hMle : (1 - ε) * (1 - a * B * ℓ ^ 2 / ε) * (a * M) * n ≤
      (1 - ε) * (1 - a * B * ℓ ^ 2 / ε) * (a * wbar) * n :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM ha)
      (mul_nonneg h1ε (sub_nonneg.2 hδ))) hn0
  refine hMle.trans (le_trans ?_ hsum)
  rcases (mul_nonneg ha hB0).eq_or_lt with h0 | h0
  · have : a * wbar = 0 := le_antisymm (h0 ▸ mul_le_mul_of_nonneg_left hwbarB ha) (mul_nonneg ha hwbar0)
    rw [this]
    simpa using add_nonneg (mul_nonneg hε.le hD₀0) (mul_nonneg h1ε hD0)
  set δ := a * B * ℓ ^ 2 / ε with hδdef
  have hδ0 : 0 < δ := by positivity
  -- the soft potential in a nearly constant wave
  have hsoft : (1 - δ) * ‖c‖ ^ 2 * wbar - δ⁻¹ * B * (n - ‖c‖ ^ 2) ≤ ∫ X, W X * ‖Ψ X‖ ^ 2 ∂μ := by
    have hcd : Continuous fun X => ‖Ψ X - c‖ ^ 2 := (hcont.sub continuous_const).norm.pow 2
    have hWi : Integrable W μ := by simpa using iWg (continuous_const (y := (1 : ℝ)))
    rw [← hdev, hwbar, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub (hWi.const_mul _) ((iC hcd).const_mul _)]
    refine integral_mono ((hWi.const_mul _).sub ((iC hcd).const_mul _)) (iWg (hcont.norm.pow 2))
      fun X => ?_
    have h3 := mul_le_mul_of_nonneg_left (norm_sq_ge (Ψ X) c hδ0 hδ) (hW0 X)
    have h4 : W X * (δ⁻¹ * ‖Ψ X - c‖ ^ 2) ≤ B * (δ⁻¹ * ‖Ψ X - c‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (hWB X) (by positivity)
    simp only
    nlinarith
  -- put together
  have e1 : a * (δ⁻¹ * B) = ε / ℓ ^ 2 := by
    rw [hδdef]
    have ha0 : a ≠ 0 := fun h => by simp [h] at h0
    have hB1 : B ≠ 0 := fun h => by simp [h] at h0
    field_simp
  have h5 : (n - ‖c‖ ^ 2) * (2 / ℓ ^ 2) ≤ D₀ := by
    have h6 : n - ‖c‖ ^ 2 ≤ ℓ ^ 2 / 2 * D₀ := sub_le_iff_le_add'.2 hgap
    calc (n - ‖c‖ ^ 2) * (2 / ℓ ^ 2) ≤ ℓ ^ 2 / 2 * D₀ * (2 / ℓ ^ 2) :=
          mul_le_mul_of_nonneg_right h6 (by positivity)
      _ = D₀ := by field_simp
  have h6 : (1 - δ) * ‖c‖ ^ 2 * (a * wbar) - ε / ℓ ^ 2 * (n - ‖c‖ ^ 2) ≤ D := by
    refine le_trans ?_ hdys
    calc _ = a * ((1 - δ) * ‖c‖ ^ 2 * wbar - δ⁻¹ * B * (n - ‖c‖ ^ 2)) := by rw [← e1]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsoft ha
  -- the soft potential itself is smaller than the gap
  have h7 : (1 - δ) * (a * wbar) ≤ ε / ℓ ^ 2 := by
    calc (1 - δ) * (a * wbar) ≤ 1 * (a * B) := mul_le_mul (by linarith)
          (mul_le_mul_of_nonneg_left hwbarB ha) (mul_nonneg ha hwbar0) zero_le_one
      _ = δ * (ε / ℓ ^ 2) := by rw [hδdef]; field_simp
      _ ≤ 1 * (ε / ℓ ^ 2) := mul_le_mul_of_nonneg_right hδ (by positivity)
      _ = _ := one_mul _
  have h8 := mul_le_mul_of_nonneg_left h5 hε.le
  have h9 := mul_le_mul_of_nonneg_left h6 h1ε
  have h10 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h7 hv0) h1ε
  have h11 : 0 ≤ ε * (ε / ℓ ^ 2 * (n - ‖c‖ ^ 2)) := by positivity
  have e2 : ε * ((n - ‖c‖ ^ 2) * (2 / ℓ ^ 2)) = 2 * (ε / ℓ ^ 2 * (n - ‖c‖ ^ 2)) := by ring
  rw [e2] at h8
  nlinarith

/-! ## C. In physical units -/

/-- The energy of `N` atoms of mass `m` in the cube of side `ℓ`:
`∑ᵢ (ħ²/2m) ∫|∇ᵢΨ|² + ½ ∑_{i≠j} ∫ V(xᵢ - xⱼ)|Ψ|²`, integrated over all positions in the cube. -/
noncomputable def boxEnergy (m : ℝ) (S : ShortRange) (ℓ : ℝ) (Ψ : (ι → Pos 3) → ℂ) : ℝ :=
  ∑ i, ℏ ^ 2 / (2 * m) * (∫ X in boxes ι ℓ, gradAt i Ψ X) +
    1 / 2 * ∑ i, ∑ j ∈ univ.erase i, ∫ X in boxes ι ℓ, S.potential m (eucl (X i - X j)) * ‖Ψ X‖ ^ 2

lemma boxEnergy_eq (m : ℝ) {Ψ : (ι → Pos 3) → ℂ} (hΨ : IsWave S Ψ) :
    boxEnergy m S ℓ Ψ = ℏ ^ 2 / (2 * m) * ∫ X in boxes ι ℓ, ∑ i, atomDensity S Ψ i X := by
  have h1 : ∀ i j : ι, ∫ X in boxes ι ℓ, S.potential m (eucl (X i - X j)) * ‖Ψ X‖ ^ 2 =
      ℏ ^ 2 / m * ∫ X in boxes ι ℓ, S.U (eucl (X i - X j)) * ‖Ψ X‖ ^ 2 := fun i j => by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun X => ?_)
    simp only [ShortRange.potential]
    ring
  rw [integral_finsetSum _ fun i _ => integrableOn_atomDensity hΨ i]
  have h2 : ∀ i : ι, ∫ X in boxes ι ℓ, atomDensity S Ψ i X = (∫ X in boxes ι ℓ, gradAt i Ψ X) +
      ∑ j ∈ univ.erase i, ∫ X in boxes ι ℓ, S.U (eucl (X i - X j)) * ‖Ψ X‖ ^ 2 := fun i => by
    simp only [atomDensity]
    rw [integral_add (integrableOn_boxes (continuous_gradAt hΨ.contDiff i))
      (integrable_finsetSum _ fun j _ => integrableOn_repulsion hΨ i j),
      integral_finsetSum _ fun j _ => integrableOn_repulsion hΨ i j]
  simp only [boxEnergy, h1, h2, sum_add_distrib, ← mul_sum]
  ring

/-- The coupling `g = 4πħ²a/m` of two atoms, which is `∫ V ψ₀ d³x`
(`ShortRange.integral_potential_mul_pairWave`). -/
noncomputable def pairCoupling (m : ℝ) (S : ShortRange) : ℝ := 4 * Real.pi * ℏ ^ 2 * S.scatteringLength / m

/-- The factor by which the bound of `boxEnergy_ge` differs from the energy of the coupling `g`. -/
noncomputable def lossFactor (S : ShortRange) (ℓ R ε n : ℝ) : ℝ :=
  (1 - ε) * (1 - 3 * S.scatteringLength * n * ℓ ^ 2 / (ε * (R ^ 3 - S.range ^ 3))) *
    ((1 - 2 * R / ℓ) ^ 3 - (n - 2) * (4 / 3 * Real.pi * (R / ℓ) ^ 3))

/-- The bound in units of `ħ²/2m`. A share `d` of the kinetic energy is left over where an atom is farther
than `R` from all others. -/
theorem boxDensity_ge (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r) {R : ℝ}
    (hR : S.range < R) (hℓ : 2 * R ≤ ℓ) {Ψ : (ι → Pos 3) → ℂ} (hΨ : IsWave S Ψ) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hδ : 3 * S.scatteringLength * Fintype.card ι * ℓ ^ 2 / (ε * (R ^ 3 - S.range ^ 3)) ≤ 1)
    {d : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ 1 - ε) :
    4 * Real.pi * S.scatteringLength / ℓ ^ 3 * lossFactor S ℓ R ε (Fintype.card ι) *
        (Fintype.card ι * (Fintype.card ι - 1)) * ∫ X in boxes ι ℓ, ‖Ψ X‖ ^ 2 ≤
      ∫ X in boxes ι ℓ, ∑ i, partDensity S d R Ψ i X := by
  have h0 : 0 ≤ S.range := S.core_nonneg.trans S.core_le
  have hR0 : 0 < R := h0.trans_lt hR
  have hℓ0 : 0 < ℓ := by linarith
  have hp := cube_sub_pos h0 hR
  have e1 : S.scatteringLength * (Fintype.card ι * (3 / (R ^ 3 - S.range ^ 3))) * ℓ ^ 2 / ε =
      3 * S.scatteringLength * Fintype.card ι * ℓ ^ 2 / (ε * (R ^ 3 - S.range ^ 3)) := by
    field_simp
  have h1 := mean_energy_ge hU hℓ0 (isSoft_shell S hR) hΨ hε hε1
    (fun r hr => Set.indicator_of_notMem (fun h : r ∈ Set.Ioo S.range R => absurd h.2 (not_lt.2 hr)) _) hd0 hd (by rw [e1]; exact hδ)
    (integral_soft_ge (ι := ι) h0 hR hℓ)
  rw [e1, integral_mean hℓ0, integral_mean hℓ0] at h1
  have hV : 0 < ((ℓ ^ 3) ^ Fintype.card ι)⁻¹ := by positivity
  rw [mul_left_comm] at h1
  refine le_trans (le_of_eq ?_) (le_of_mul_le_mul_left h1 hV)
  rw [lossFactor]
  ring

/-- **`N` atoms in a box have at least the energy of the coupling `g = 4πħ²a/m`.** For a repulsive
potential of range `R₀`, of any strength and with or without a hard core, every wave `Ψ` of `N` atoms in
a cube of side `ℓ`, correlated in any way, has an energy of at least

  `(g/2) N(N-1)/ℓ³ · (1-ε) (1 - 3aNℓ²/(ε(R³-R₀³))) ((1-2R/ℓ)³ - (N-2)(4π/3)(R/ℓ)³)`

for every `0 < ε ≤ 1` and every length `R > R₀`. -/
theorem boxEnergy_ge {m : ℝ} (hm : 0 < m) (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r) {R : ℝ}
    (hR : S.range < R) (hℓ : 2 * R ≤ ℓ) {Ψ : (ι → Pos 3) → ℂ} (hΨ : IsWave S Ψ) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hδ : 3 * S.scatteringLength * Fintype.card ι * ℓ ^ 2 / (ε * (R ^ 3 - S.range ^ 3)) ≤ 1) :
    pairCoupling m S / 2 * (Fintype.card ι * (Fintype.card ι - 1) / ℓ ^ 3) *
        lossFactor S ℓ R ε (Fintype.card ι) * ∫ X in boxes ι ℓ, ‖Ψ X‖ ^ 2 ≤ boxEnergy m S ℓ Ψ := by
  have h2 := boxDensity_ge hU hR hℓ hΨ hε hε1 hδ le_rfl (sub_nonneg.2 hε1)
  simp only [partDensity_zero] at h2
  rw [boxEnergy_eq m hΨ]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ ℏ ^ 2 / (2 * m)))
  rw [pairCoupling]
  ring

/-- The price `δ` of keeping the wave together is small in a large box when `R` is a fixed share of its
side. -/
lemma tendsto_price (R₀ C : ℝ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun ℓ : ℝ => C * ℓ ^ 2 / (t * ((t * ℓ) ^ 3 - R₀ ^ 3))) atTop (𝓝 0) := by
  have hinv : Tendsto (fun ℓ : ℝ => (ℓ ^ 3)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop three_ne_zero)
  have h2 : Tendsto (fun ℓ : ℝ => C * ℓ⁻¹ / (t * (t ^ 3 - R₀ ^ 3 * (ℓ ^ 3)⁻¹))) atTop
      (𝓝 (C * 0 / (t * (t ^ 3 - R₀ ^ 3 * 0)))) := by
    refine (tendsto_inv_atTop_zero.const_mul _).div
      (((hinv.const_mul _).const_sub _).const_mul _) ?_
    simp [ht.ne']
  rw [mul_zero, zero_div] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with ℓ hℓ
  have e : t * (t ^ 3 - R₀ ^ 3 * (ℓ ^ 3)⁻¹) = t * ((t * ℓ) ^ 3 - R₀ ^ 3) * (ℓ ^ 3)⁻¹ := by
    field_simp
  rw [e]
  rcases eq_or_ne (t * ((t * ℓ) ^ 3 - R₀ ^ 3)) 0 with h | h
  · simp [h]
  · field_simp

end PhyslibColdAtoms.DiluteGas
