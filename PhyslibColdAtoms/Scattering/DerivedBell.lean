/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.DerivedCounts

/-!
# `S` from the counts of the equation of motion

## Overview

This file joins the beams of `BraggBeams` and the wave of a collision to the equation of motion of a pair in `AtomPlaces`, and writes `S` as a function of the four counts.

## Key results

* `BraggBeams.flying₁`, `BraggBeams.flying₂` : the two atoms of a pair in the four beams, with their kinetic energies.
* `BraggBeams.flying₁_branches`, `BraggBeams.flying₂_branches` : their Doppler shifts and matrices are those of `BraggBeams.sequence`.
* `countCHSH` : `S` from the four counts.
* `windowCHSH_eq_countCHSH` : **`windowCHSH` is `S` from the four counts of the model.**
* `LongTail.tendsto_near` : the four amplitudes before the pulses settle, up to their free phases.
* `LongTail.near_final_ne_zero` : some pairs have the selected momenta.

## Hypotheses

Those of `AtomPlaces` and `DerivedCounts`.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate ENNReal

/-! ## A. The two atoms and the beams of `BraggBeams` -/

namespace BraggBeams

variable (B : BraggBeams) (M : TwoMasses) (P₀ p p' : Space3)

/-- The first atom of a pair with its two beams. Its splitting pulse comes late by `T₁`. -/
noncomputable def flying₁ (T₁ : ℝ) : FlyingAtom where
  c := M.ħ / (2 * M.m₁)
  c_pos := by have := M.ħ_pos; have := M.m₁_pos; positivity
  p := p
  p' := p'
  κ₀ := M.μ₁ • P₀
  mirror := B.lasers.mirror₁
  split := B.lasers.split₁
  mirrorBeam := B.mirror₁
  splitBeam := B.split₁
  χ := B.lasers.phase₁
  delay := T₁

/-- The second atom of a pair, with the opposite momenta. -/
noncomputable def flying₂ (T₂ : ℝ) : FlyingAtom where
  c := M.ħ / (2 * M.m₂)
  c_pos := by have := M.ħ_pos; have := M.m₂_pos; positivity
  p := -p
  p' := -p'
  κ₀ := M.μ₂ • P₀
  mirror := B.lasers.mirror₂
  split := B.lasers.split₂
  mirrorBeam := B.mirror₂
  splitBeam := B.split₂
  χ := B.lasers.phase₂
  delay := T₂

/-- Their detunings are the Doppler shifts of the model. -/
lemma flying₁_detuning (T₁ : ℝ) : (B.flying₁ M P₀ p p' T₁).detuning = M.doppler₁ P₀ (p' - p) 0 := by
  funext κ
  have h := M.m₁_pos.ne'
  rw [FlyingAtom.detuning_eq, TwoMasses.doppler₁]
  simp only [flying₁, inner_smul_right, inner_add_right, inner_sub_right, zero_sub, smul_neg, inner_neg_right, real_inner_smul_left,
    real_inner_comm κ, real_inner_comm P₀]
  field_simp
  ring

lemma flying₂_detuning (T₂ : ℝ) : (B.flying₂ M P₀ p p' T₂).detuning = fun κ => M.doppler₂ P₀ (p' - p) 0 (-κ) := by
  funext κ
  have h := M.m₂_pos.ne'
  rw [FlyingAtom.detuning_eq, TwoMasses.doppler₂]
  simp only [flying₂, inner_smul_right, inner_add_right, inner_sub_right, zero_sub, smul_neg, inner_neg_right, real_inner_smul_left,
    real_inner_comm κ, real_inner_comm P₀, sub_neg_eq_add]
  field_simp
  ring

/-- **The matrices of `BraggBeams.sequence` are those of the flying atoms.** -/
lemma flying₁_branches (T₁ t φ : ℝ) (κ : Space3) : (B.flying₁ M P₀ p p' T₁).branches t φ κ = (B.sequence M).first P₀ p p' (t + T₁) φ κ := by
  rw [sequence_first, FlyingAtom.branches, flying₁_detuning]; rfl

lemma flying₂_branches (T₂ t φ : ℝ) (κ : Space3) : (B.flying₂ M P₀ p p' T₂).branches t φ κ = (B.sequence M).second P₀ p p' (t + T₂) φ κ := by
  rw [sequence_second, FlyingAtom.branches, flying₂_detuning]; rfl

end BraggBeams

/-! ## B. `S` from the four counts -/

/-- `S` from the four counts for all laser phases. -/
noncomputable def countCHSH (N : ℝ → ℝ → Fin 2 → Fin 2 → ℝ) (a₀ a₁ b₀ b₁ : ℝ) : ℝ :=
  bellS (fun φ₁ φ₂ => corr (N φ₁ φ₂) / (N φ₁ φ₂ 0 0 + N φ₁ φ₂ 0 1 + N φ₁ φ₂ 1 0 + N φ₁ φ₂ 1 1)) a₀ a₁ b₀ b₁

lemma tendsto_countCHSH {N : ℕ → ℝ → ℝ → Fin 2 → Fin 2 → ℝ} {N₀ : ℝ → ℝ → Fin 2 → Fin 2 → ℝ} (h : ∀ φ₁ φ₂ i j, Tendsto (fun n => N n φ₁ φ₂ i j) atTop (𝓝 (N₀ φ₁ φ₂ i j)))
    (h0 : ∀ φ₁ φ₂, N₀ φ₁ φ₂ 0 0 + N₀ φ₁ φ₂ 0 1 + N₀ φ₁ φ₂ 1 0 + N₀ φ₁ φ₂ 1 1 ≠ 0) (a₀ a₁ b₀ b₁ : ℝ) :
    Tendsto (fun n => countCHSH (N n) a₀ a₁ b₀ b₁) atTop (𝓝 (countCHSH N₀ a₀ a₁ b₀ b₁)) := by
  have k : ∀ φ₁ φ₂, Tendsto (fun n => corr (N n φ₁ φ₂) / (N n φ₁ φ₂ 0 0 + N n φ₁ φ₂ 0 1 + N n φ₁ φ₂ 1 0 + N n φ₁ φ₂ 1 1)) atTop
      (𝓝 (corr (N₀ φ₁ φ₂) / (N₀ φ₁ φ₂ 0 0 + N₀ φ₁ φ₂ 0 1 + N₀ φ₁ φ₂ 1 0 + N₀ φ₁ φ₂ 1 1))) := fun φ₁ φ₂ =>
    ((((h _ _ 0 0).add (h _ _ 1 1)).sub (h _ _ 0 1)).sub (h _ _ 1 0)).div ((((h _ _ 0 0).add (h _ _ 0 1)).add (h _ _ 1 0)).add (h _ _ 1 1)) (h0 φ₁ φ₂)
  exact (((k _ _).add (k _ _)).add (k _ _)).sub (k _ _)

/-- The selected momenta as a set of momenta of both atoms. -/
def bothIn (D : Set (Space3 × Space3)) : Set (Both Space3 Space3) := {κ | (κ.fst, κ.snd) ∈ D}

lemma measurableSet_bothIn {D : Set (Space3 × Space3)} (mD : MeasurableSet D) : MeasurableSet (bothIn D) :=
  mD.preimage (measurable_both.1.prodMk measurable_both.2)

section Near

variable {p p' : Space3} {D : Set (Space3 × Space3)} (Φ : Space3 → Space3 → ℂ) (n : Fin 2 × Fin 2) {κ : Both Space3 Space3}

lemma near_of_mem (h : κ ∈ bothIn D) : nearSelected p p' D Φ n κ = Φ (site p p' n.1 + κ.fst) (-site p p' n.2 + κ.snd) := by
  rw [nearSelected]; exact ite_eq_left h

lemma near_of_notMem (h : κ ∉ bothIn D) : nearSelected p p' D Φ n κ = 0 := by
  rw [nearSelected]; exact ite_eq_right h

end Near

section Window

variable (A₁ A₂ : FlyingAtom) (M : TwoMasses)

/-- A pair without a wave gives no counts. -/
lemma modelWave_zero (φ₁ φ₂ t : ℝ) {ψ : Fin 2 × Fin 2 → Both Space3 Space3 → ℂ} {κ : Both Space3 Space3} (h : ∀ n, ψ n κ = 0) (i j : Fin 2) :
    modelWave A₁ A₂ φ₁ φ₂ t ψ i j κ = 0 := by
  have : (fun n => ψ n κ) = 0 := funext h
  simp [modelWave, branchProb, outProb, this]

lemma modelWave_split (φ₁ φ₂ t : ℝ) {p p' : Space3} {W V : Set Space3} (Φ : Space3 → Space3 → ℂ) {P x : Space3} (hP : P ∈ W) (hx : x ∈ V) (i j : Fin 2) :
    modelWave A₁ A₂ φ₁ φ₂ t (nearSelected p p' (M.selected W V) Φ) i j (WithLp.toLp 2 (M.split (P, x))) =
      branchProb (A₁.branches t φ₁ (M.μ₁ • P + x)) (A₂.branches t φ₂ (M.μ₂ • P - x))
        (fun n => Φ (site p p' n.1 + (M.split (P, x)).1) (-site p p' n.2 + (M.split (P, x)).2)) i j := by
  have hm : (WithLp.toLp 2 (M.split (P, x)) : Both Space3 Space3) ∈ bothIn (M.selected W V) := (split_mem M W V (P, x)).2 ⟨hP, hx⟩
  have e : (fun n => nearSelected p p' (M.selected W V) Φ n (WithLp.toLp 2 (M.split (P, x)))) =
      fun n => Φ (site p p' n.1 + (M.split (P, x)).1) (-site p p' n.2 + (M.split (P, x)).2) := funext fun n => near_of_mem Φ n hm
  rw [modelWave, e]; rfl

/-- **The counts of the model over the selected momenta**, as an integral over the total momentum and the offset. -/
lemma integral_window (φ₁ φ₂ t : ℝ) {p p' : Space3} {W V : Set Space3} (hW : MeasurableSet W) (hV : MeasurableSet V) {Φ : Space3 → Space3 → ℂ} {ψ : Fin 2 × Fin 2 → Packet (Both Space3 Space3)}
    (hψ : ∀ n, ψ n =ᵐ[volume] nearSelected p p' (M.selected W V) Φ n) (q : Fin 2 → Fin 2 → ℝ) :
    ∑ i, ∑ j, q i j * ∫ κ in bothIn (M.selected W V), modelWave A₁ A₂ φ₁ φ₂ t (fun n => ψ n) i j κ =
      ∫ P in W, ∫ x in V, ∑ i, ∑ j, q i j * branchProb (A₁.branches t φ₁ (M.μ₁ • P + x)) (A₂.branches t φ₂ (M.μ₂ • P - x))
        (fun n => Φ (site p p' n.1 + (M.split (P, x)).1) (-site p p' n.2 + (M.split (P, x)).2)) i j := by
  classical
  obtain ⟨h, hh⟩ : ∃ h : Both Space3 Space3 → ℝ, h = fun κ => ∑ i, ∑ j, q i j * modelWave A₁ A₂ φ₁ φ₂ t (nearSelected p p' (M.selected W V) Φ) i j κ := ⟨_, rfl⟩
  have ae : ∀ᵐ κ, ∀ n, ψ n κ = nearSelected p p' (M.selected W V) Φ n κ := ae_all_iff.2 hψ
  have ae2 : ∀ i j, modelWave A₁ A₂ φ₁ φ₂ t (fun n => ψ n) i j =ᵐ[volume] modelWave A₁ A₂ φ₁ φ₂ t (nearSelected p p' (M.selected W V) Φ) i j := fun i j => by
    filter_upwards [ae] with κ hκ
    simp only [modelWave, hκ]
  have i1 : ∀ i j, Integrable (modelWave A₁ A₂ φ₁ φ₂ t (nearSelected p p' (M.selected W V) Φ) i j) := fun i j =>
    (integrable_modelWave A₁ A₂ φ₁ φ₂ t ψ i j).congr (ae2 i j)
  have ih : Integrable h := by
    rw [hh]; exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (i1 i j).const_mul _
  have mD := measurableSet_bothIn (measurableSet_selected M hW hV)
  have out : ∀ κ ∉ bothIn (M.selected W V), ∀ i j, modelWave A₁ A₂ φ₁ φ₂ t (nearSelected p p' (M.selected W V) Φ) i j κ = 0 := fun κ hκ i j =>
    modelWave_zero _ _ _ _ _ (fun n => near_of_notMem Φ n hκ) i j
  have e1 : ∑ i, ∑ j, q i j * ∫ κ in bothIn (M.selected W V), modelWave A₁ A₂ φ₁ φ₂ t (fun n => ψ n) i j κ = ∫ κ, h κ := by
    rw [hh, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (i1 i j).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (i1 i j).const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, integral_congr_ae (ae_restrict_of_ae (ae2 i j)), setIntegral_eq_integral_of_forall_compl_eq_zero fun κ hκ => out κ hκ i j]
  -- the change of variables
  have mp : MeasurePreserving (fun y : Space3 × Space3 => (WithLp.toLp 2 (M.split y) : Both Space3 Space3)) volume volume :=
    (WithLp.volume_preserving_toLp Space3 Space3).comp (measurePreserving_split M)
  have e2 : ∫ κ, h κ = ∫ y : Space3 × Space3, h (WithLp.toLp 2 (M.split y)) := by
    rw [← integral_map mp.measurable.aemeasurable (by rw [mp.map_eq]; exact ih.aestronglyMeasurable), mp.map_eq]
  have i2 : Integrable (fun y : Space3 × Space3 => h (WithLp.toLp 2 (M.split y))) (volume.prod volume) := mp.integrable_comp_of_integrable ih
  rw [e1, e2, Measure.volume_eq_prod, integral_prod _ i2, ← integral_indicator hW]
  refine integral_congr_ae (ae_of_all _ fun P => ?_)
  have val : ∀ x, h (WithLp.toLp 2 (M.split (P, x))) = if P ∈ W ∧ x ∈ V then ∑ i, ∑ j, q i j * branchProb (A₁.branches t φ₁ (M.μ₁ • P + x)) (A₂.branches t φ₂ (M.μ₂ • P - x))
        (fun n => Φ (site p p' n.1 + (M.split (P, x)).1) (-site p p' n.2 + (M.split (P, x)).2)) i j else 0 := fun x => by
    rw [hh]
    split_ifs with hx
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg (q i j * ·) (modelWave_split A₁ A₂ M φ₁ φ₂ t Φ hx.1 hx.2 i j)
    · have hm : (WithLp.toLp 2 (M.split (P, x)) : Both Space3 Space3) ∉ bothIn (M.selected W V) := fun hm => hx ((split_mem M W V (P, x)).1 hm)
      simp only [out _ hm, mul_zero, Finset.sum_const_zero]
  simp only [val]
  by_cases hP : P ∈ W
  · rw [indicator_of_mem hP, ← integral_indicator hV]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ V <;> simp [hP, hx]
  · rw [indicator_of_notMem hP]
    simp [hP]

variable {M}

/-- The four amplitudes in the order of `fourPair`. -/
lemma four_eq (p p' : Space3) (Φ : Space3 → Space3 → ℂ) (y : Space3 × Space3) : (fun n : Fin 2 × Fin 2 => Φ (site p p' n.1 + y.1) (-site p p' n.2 + y.2)) =
    fourPair (Φ (p + y.1) (-p + y.2)) (Φ (p + y.1) (-p' + y.2)) (Φ (p' + y.1) (-p + y.2)) (Φ (p' + y.1) (-p' + y.2)) := by
  funext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [fourPair, site]

/-- **`windowCHSH` is `S` from the four counts of the model.** -/
theorem windowCHSH_eq_countCHSH (B : BraggBeams) (P₀ p p' : Space3) (t T₁ T₂ : ℝ) {W V : Set Space3} (hW : MeasurableSet W) (hV : MeasurableSet V) {Ψ Φ : Space3 → Space3 → ℂ}
    (hΦ : IsWaveOfPair M t Ψ Φ) {ψ : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (hψ : ∀ n, ψ n =ᵐ[volume] nearSelected p p' (M.selected W V) Φ n) (a₀ a₁ b₀ b₁ : ℝ) :
    windowCHSH M (B.sequence M) W P₀ t T₁ T₂ Ψ p p' V a₀ a₁ b₀ b₁ = countCHSH (fun φ₁ φ₂ i j => ∫ κ in bothIn (M.selected W V),
      modelWave (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) φ₁ φ₂ t (fun n => ψ n) i j κ) a₀ a₁ b₀ b₁ := by
  rw [windowCHSH, countCHSH]
  congr 1
  funext φ₁ φ₂
  have key := integral_window (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) M φ₁ φ₂ t hW hV hψ
  have o : ∀ P, ∀ᵐ x : Space3, ∀ i j, branchProb ((B.flying₁ M P₀ p p' T₁).branches t φ₁ (M.μ₁ • P + x)) ((B.flying₂ M P₀ p p' T₂).branches t φ₂ (M.μ₂ • P - x))
      (fun n => Φ (site p p' n.1 + (M.split (P, x)).1) (-site p p' n.2 + (M.split (P, x)).2)) i j = (B.sequence M).outcome P₀ t T₁ T₂ Ψ p p' φ₁ φ₂ P x i j := fun P => by
    filter_upwards [hΦ.four p p' P] with x hx i j
    rw [four_eq, hx, BraggBeams.flying₁_branches, BraggBeams.flying₂_branches]; rfl
  have conv : ∀ {g f : Space3 → Space3 → ℝ}, (∀ P, ∀ᵐ x : Space3, g P x = f P x) → ∫ P in W, ∫ x in V, f P x = ∫ P in W, ∫ x in V, g P x := fun {g f} h =>
    integral_congr_ae (ae_of_all _ fun P => integral_congr_ae ((ae_restrict_of_ae (h P)).mono fun x hx => hx.symm))
  congr 1
  · rw [conv (g := _) fun P => (o P).mono fun x hx => (?_ : _ = corr ((B.sequence M).outcome P₀ t T₁ T₂ Ψ p p' φ₁ φ₂ P x)), ← key fun i j => !![1, -1; -1, 1] i j]
    · simp [corr, Fin.sum_univ_two]; ring
    · simp only [hx]
      simp [corr, Fin.sum_univ_two]; ring
  · rw [conv (g := _) fun P => (o P).mono fun x hx => (?_ : _ = (B.sequence M).outcome P₀ t T₁ T₂ Ψ p p' φ₁ φ₂ P x 0 0 + (B.sequence M).outcome P₀ t T₁ T₂ Ψ p p' φ₁ φ₂ P x 0 1 +
        (B.sequence M).outcome P₀ t T₁ T₂ Ψ p p' φ₁ φ₂ P x 1 0 + (B.sequence M).outcome P₀ t T₁ T₂ Ψ p p' φ₁ φ₂ P x 1 1), ← key fun _ _ => 1]
    · simp [Fin.sum_univ_two]; ring
    · simp only [hx]
      simp [Fin.sum_univ_two]; ring

end Window

/-! ## C. Free flight before the pulses -/

section Free

variable (A₁ A₂ : FlyingAtom)

/-- The phases of free flight during the time `t`. -/
noncomputable def pairPhase (t : ℝ) (i : Fin 2 × Fin 2) (κ : Both Space3 Space3) : ℂ := ph (-(t * A₁.kinetic i.1 κ.fst)) * ph (-(t * A₂.kinetic i.2 κ.snd))

lemma tame_pairPhase (t : ℝ) (i : Fin 2 × Fin 2) : Tame (pairPhase A₁ A₂ t i) := by
  have := measurable_both (S₁ := Space3) (S₂ := Space3)
  exact Tame.mul (tame_ph (by unfold FlyingAtom.kinetic; fun_prop)) (tame_ph (by unfold FlyingAtom.kinetic; fun_prop))

lemma norm_pairPhase (t : ℝ) (i : Fin 2 × Fin 2) (κ : Both Space3 Space3) : ‖pairPhase A₁ A₂ t i κ‖ = 1 := by
  rw [pairPhase, norm_mul, norm_ph, norm_ph, one_mul]

/-- In the frame that turns with the lasers, free flight only gets phases that don't depend on the momenta. -/
lemma mult_energy (t : ℝ) (i : Fin 2 × Fin 2) (f : Packet (Both Space3 Space3)) : mult (fun κ => ph (-(t * (pairMirror A₁ A₂).energy i κ))) f =
    ph (t * (![0, A₁.freq] i.1 + ![0, A₂.freq] i.2)) • mult (pairPhase A₁ A₂ t i) f := by
  have m1 : Measurable fun κ : Both Space3 Space3 => -(t * (pairMirror A₁ A₂).energy i κ) := by
    have := measurable_both (S₁ := Space3) (S₂ := Space3)
    exact ((((A₁.continuous_energy i.1).measurable.comp this.1).add ((A₂.continuous_energy i.2).measurable.comp this.2)).const_mul t).neg
  refine Lp.ext ?_
  filter_upwards [coeFn_mult (tame_ph m1) f, Lp.coeFn_smul (ph (t * (![0, A₁.freq] i.1 + ![0, A₂.freq] i.2))) (mult (pairPhase A₁ A₂ t i) f),
    coeFn_mult (tame_pairPhase A₁ A₂ t i) f] with κ s1 s2 s3
  rw [s1, s2, Pi.smul_apply, s3, pairPhase, smul_eq_mul, ← mul_assoc, ← ph_add, ← ph_add]
  congr 2
  change -(t * ((A₁.kinetic i.1 κ.fst - ![0, A₁.freq] i.1) + (A₂.kinetic i.2 κ.snd - ![0, A₂.freq] i.2))) = _
  ring

/-- The counts of the model for a wave after free flight. -/
lemma integral_modelWave_free (φ₁ φ₂ t : ℝ) (D : Set (Both Space3 Space3)) (f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) (i j : Fin 2) :
    ∫ κ in D, modelWave A₁ A₂ φ₁ φ₂ t (fun n => mult (pairPhase A₁ A₂ t n) (f n)) i j κ = ∫ κ in D, modelCount A₁ A₂ φ₁ φ₂ (fun n => f n) t i j κ := by
  have ae : ∀ᵐ κ, ∀ n, mult (pairPhase A₁ A₂ t n) (f n) κ = pairPhase A₁ A₂ t n κ * f n κ := ae_all_iff.2 fun n => coeFn_mult (tame_pairPhase A₁ A₂ t n) (f n)
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [ae] with κ hκ
  rw [modelWave, modelCount]
  congr 1
  exact funext hκ

/-- The four counts of the model add up to the number of pairs with momenta in `D`. -/
lemma sum_modelCount (φ₁ φ₂ : ℝ) (D : Set (Both Space3 Space3)) (f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) :
    (∫ κ in D, modelCount A₁ A₂ φ₁ φ₂ (fun n => f n) 0 0 0 κ) + (∫ κ in D, modelCount A₁ A₂ φ₁ φ₂ (fun n => f n) 0 0 1 κ) +
      (∫ κ in D, modelCount A₁ A₂ φ₁ φ₂ (fun n => f n) 0 1 0 κ) + (∫ κ in D, modelCount A₁ A₂ φ₁ φ₂ (fun n => f n) 0 1 1 κ) =
      ∫ κ in D, ((‖f (0, 0) κ‖ ^ 2 + ‖f (1, 1) κ‖ ^ 2) + (‖f (0, 1) κ‖ ^ 2 + ‖f (1, 0) κ‖ ^ 2)) := by
  have e1 : ∀ i j, modelCount A₁ A₂ φ₁ φ₂ (fun n => f n) 0 i j = modelWave A₁ A₂ φ₁ φ₂ 0 (fun n => f n) i j := fun i j => by
    funext κ
    rw [modelCount, modelWave]
    congr 1
    funext n
    simp [pairAt, ph]
  have it : ∀ i j, Integrable (modelWave A₁ A₂ φ₁ φ₂ 0 (fun n => f n) i j) (volume.restrict D) := fun i j => (integrable_modelWave A₁ A₂ φ₁ φ₂ 0 f i j).integrableOn
  have add : ∀ {u v w z : Both Space3 Space3 → ℝ}, Integrable u (volume.restrict D) → Integrable v (volume.restrict D) → Integrable w (volume.restrict D) →
      Integrable z (volume.restrict D) → (∫ κ in D, u κ) + (∫ κ in D, v κ) + (∫ κ in D, w κ) + (∫ κ in D, z κ) = ∫ κ in D, (u κ + v κ + w κ + z κ) := fun hu hv hw hz => by
    exact (((congrArg₂ (· + ·) (congrArg₂ (· + ·) (integral_add hu hv).symm rfl) rfl).trans (congrArg₂ (· + ·) (integral_add (hu.add hv) hw).symm rfl)).trans
      (integral_add ((hu.add hv).add hw) hz).symm)
  rw [e1, e1, e1, e1, add (it 0 0) (it 0 1) (it 1 0) (it 1 1)]
  refine integral_congr_ae (ae_of_all _ fun κ => ?_)
  have e3 : (fun n => f n κ) = fourPair (f (0, 0) κ) (f (0, 1) κ) (f (1, 0) κ) (f (1, 1) κ) := by
    funext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> rfl
  simp only [modelWave, e3]
  exact sum_branchProb (A₁.branches_complete _ _ _) (A₂.branches_complete _ _ _) _ _ _ _

/-- Without pairs in `D` all four amplitudes vanish there. -/
lemma ae_zero_of_sum {D : Set (Both Space3 Space3)} (mD : MeasurableSet D) (f : Fin 2 × Fin 2 → Packet (Both Space3 Space3))
    (h : ∫ κ in D, ((‖f (0, 0) κ‖ ^ 2 + ‖f (1, 1) κ‖ ^ 2) + (‖f (0, 1) κ‖ ^ 2 + ‖f (1, 0) κ‖ ^ 2)) = 0) : ∀ᵐ κ, κ ∈ D → ∀ i, f i κ = 0 := by
  have i2 : Integrable (fun κ => (‖f (0, 0) κ‖ ^ 2 + ‖f (1, 1) κ‖ ^ 2) + (‖f (0, 1) κ‖ ^ 2 + ‖f (1, 0) κ‖ ^ 2)) (volume.restrict D) :=
    (((integrable_norm_sq_packet _).add (integrable_norm_sq_packet _)).add ((integrable_norm_sq_packet _).add (integrable_norm_sq_packet _))).integrableOn
  filter_upwards [(ae_restrict_iff' mD).1 ((integral_eq_zero_iff_of_nonneg (fun κ => by positivity) i2).1 h)] with κ s1 hκ
  have s3 := s1 hκ
  simp only [Pi.zero_apply] at s3
  have q1 := sq_nonneg ‖f (0, 0) κ‖
  have q2 := sq_nonneg ‖f (0, 1) κ‖
  have q3 := sq_nonneg ‖f (1, 0) κ‖
  have q4 := sq_nonneg ‖f (1, 1) κ‖
  have z : ∀ i, ‖f i κ‖ ^ 2 = 0 := fun ⟨i, j⟩ => by
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith
  exact fun i => norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (z i))

end Free

/-! ## D. The wave of the collision before the pulses -/

namespace LongTail

variable {L : LongTail} {D R : ℝ} (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6) (M : TwoMasses)
  {F : Space3 → SquareIntegrable} (hF : Continuous F) (hF2 : Integrable fun P => ‖F P‖ ^ 2) {G : Space3 → Space3 → ℂ} (hG : IsFinal hR hD M F G)
include hF hF2 hG

omit hF in
/-- The final momenta near the selected ones are square-integrable. -/
lemma memLp_near_final (p p' : Space3) {E : Set (Space3 × Space3)} (mE : MeasurableSet E) (n : Fin 2 × Fin 2) : MemLp (nearSelected p p' E G n) 2 := by
  have m := measurable_near p p' mE hG.measurable n
  refine (memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable).2 ⟨(m.norm.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)]
  simp only [← enorm_sq_eq]
  refine (lintegral_near_le M p p' E hG.measurable n).trans_lt ?_
  have mS : Measurable fun y : Space3 × Space3 => ‖G (M.split y).1 (M.split y).2‖ₑ ^ 2 :=
    ((hG.measurable : Measurable fun y : Space3 × Space3 => G y.1 y.2).eNorm.pow_const 2).comp (measurePreserving_split M).measurable
  have e : ∫⁻ y : Space3 × Space3, ‖G (M.split y).1 (M.split y).2‖ₑ ^ 2 = ∫⁻ P, ENNReal.ofReal (‖F P‖ ^ 2) := by
    rw [Measure.volume_eq_prod, lintegral_prod _ mS.aemeasurable]
    refine lintegral_congr fun P => ?_
    rw [← (scatteringOperator hR hD).norm_map (F P), ofReal_norm_sq_packet]
    refine lintegral_congr_ae ?_
    filter_upwards [hG.ae P] with K hK
    simp only [TwoMasses.split]; rw [hK]
  rw [e]
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)).1 hF2.2

omit hF in
/-- **How far each of the four waves near the selected momenta is from its final form**: at most as far as the whole wave of the pair. -/
lemma ofReal_norm_near_sub_le (B : BraggBeams) (P₀ p p' : Space3) (T₁ T₂ : ℝ) {E : Fin 2 × Fin 2 → Set (Space3 × Space3)} (mE : ∀ i, MeasurableSet (E i)) {t : ℝ}
    {Φ : Space3 → Space3 → ℂ} (hΦ : IsWaveOfPair M t (fun P => flight hR hD M.c_pos t (F P)) Φ)
    {ψ : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (hψ : ∀ i, ψ i =ᵐ[volume] nearSelected p p' (E i) Φ i) (i : Fin 2 × Fin 2) :
    ENNReal.ofReal (‖ψ i - mult (fun κ => ph (-(t * (B.flying₁ M P₀ p p' T₁).kinetic i.1 κ.fst)) * ph (-(t * (B.flying₂ M P₀ p p' T₂).kinetic i.2 κ.snd)))
      ((memLp_near_final hR hD M hF2 hG p p' (mE i) i).toLp _)‖ ^ 2) ≤
      ∫⁻ y : Space3 × Space3, ‖waveGap M t Φ G (M.split y).1 (M.split y).2‖ₑ ^ 2 := by
  obtain ⟨m1, m2⟩ := measurable_both (S₁ := Space3) (S₂ := Space3)
  have mw : Measurable (Function.uncurry (waveGap M t Φ G)) := by
    have a : Measurable fun y : Space3 × Space3 => Φ y.1 y.2 := hΦ.measurable
    have b : Measurable fun y : Space3 × Space3 => G y.1 y.2 := hG.measurable
    have c : Measurable fun y : Space3 × Space3 => ph (-(t * (M.ħ / (2 * M.m₁) * ‖y.1‖ ^ 2))) * ph (-(t * (M.ħ / (2 * M.m₂) * ‖y.2‖ ^ 2))) := by unfold ph; fun_prop
    exact a.sub (c.mul b)
  refine le_trans (le_of_eq ?_) (lintegral_near_le M p p' (E i) mw i)
  have tm : Tame fun κ : Both Space3 Space3 => ph (-(t * (B.flying₁ M P₀ p p' T₁).kinetic i.1 κ.fst)) * ph (-(t * (B.flying₂ M P₀ p p' T₂).kinetic i.2 κ.snd)) :=
    Tame.mul (tame_ph (by unfold FlyingAtom.kinetic; fun_prop)) (tame_ph (by unfold FlyingAtom.kinetic; fun_prop))
  rw [ofReal_norm_sq_packet]
  refine lintegral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (ψ i) (mult (fun κ => ph (-(t * (B.flying₁ M P₀ p p' T₁).kinetic i.1 κ.fst)) * ph (-(t * (B.flying₂ M P₀ p p' T₂).kinetic i.2 κ.snd)))
    ((memLp_near_final hR hD M hF2 hG p p' (mE i) i).toLp _)), hψ i, coeFn_mult tm ((memLp_near_final hR hD M hF2 hG p p' (mE i) i).toLp _),
    (memLp_near_final hR hD M hF2 hG p p' (mE i) i).coeFn_toLp] with κ a1 a2 a3 a4
  rw [a1, Pi.sub_apply, a2, a3, a4]
  congr 2
  have s1 : (B.flying₁ M P₀ p p' T₁).kinetic i.1 κ.fst = M.ħ / (2 * M.m₁) * ‖site p p' i.1 + κ.fst‖ ^ 2 := by rw [add_comm]; rfl
  have s2 : (B.flying₂ M P₀ p p' T₂).kinetic i.2 κ.snd = M.ħ / (2 * M.m₂) * ‖-site p p' i.2 + κ.snd‖ ^ 2 := by
    have : (B.flying₂ M P₀ p p' T₂).site i.2 = -site p p' i.2 := by
      obtain ⟨i, j⟩ := i
      fin_cases j <;> rfl
    rw [FlyingAtom.kinetic, this, add_comm]; rfl
  by_cases hκ : κ ∈ bothIn (E i)
  · rw [near_of_mem _ _ hκ, near_of_mem _ _ hκ, near_of_mem _ _ hκ, waveGap, s1, s2]
  · rw [near_of_notMem _ _ hκ, near_of_notMem _ _ hκ, near_of_notMem _ _ hκ, mul_zero, sub_zero]

/-- **Long after the collision the four waves near the selected momenta have fixed momenta and free phases.** -/
theorem tendsto_near (B : BraggBeams) (P₀ p p' : Space3) (T₁ T₂ : ℝ) {E : Fin 2 × Fin 2 → Set (Space3 × Space3)} (mE : ∀ i, MeasurableSet (E i)) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    {Φ : ℕ → Space3 → Space3 → ℂ} (hΦ : ∀ n, IsWaveOfPair M (t n) (fun P => flight hR hD M.c_pos (t n) (F P)) (Φ n))
    {ψ : ℕ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (hψ : ∀ n i, ψ n i =ᵐ[volume] nearSelected p p' (E i) (Φ n) i) :
    Tendsto (fun n => ‖ψ n - fun i => mult (pairPhase (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) (t n) i)
      ((memLp_near_final hR hD M hF2 hG p p' (mE i) i).toLp _)‖) atTop (𝓝 0) := by
  have key := tendsto_waveGap hR hD M hF hF2 hG ht hΦ
  have b := fun n i => ofReal_norm_near_sub_le hR hD M hF2 hG B P₀ p p' T₁ T₂ mE (hΦ n) (hψ n) i
  have one : ∀ i, Tendsto (fun n => ‖ψ n i - mult (fun κ => ph (-(t n * (B.flying₁ M P₀ p p' T₁).kinetic i.1 κ.fst)) * ph (-(t n * (B.flying₂ M P₀ p p' T₂).kinetic i.2 κ.snd)))
      ((memLp_near_final hR hD M hF2 hG p p' (mE i) i).toLp _)‖) atTop (𝓝 0) := fun i => by
    have k := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds key (fun n => zero_le) (fun n => b n i)
    have k2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp k
    simp only [Function.comp_def, ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_zero] at k2
    have k3 := k2.sqrt
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using k3
  exact tendsto_zero_iff_norm_tendsto_zero.1 (tendsto_pi_nhds.2 fun i => tendsto_zero_iff_norm_tendsto_zero.2 (one i))

omit hF hF2 in
/-- Some pairs have the selected momenta, so the detectors see something. -/
lemma near_final_ne_zero (p p' : Space3) {W V : Set Space3} (hW : MeasurableSet W) (hV : MeasurableSet V)
    (held : 0 < ∫ P in W, selWeight p p' V (scatteringOperator hR hD (F P))) :
    ¬ ∀ᵐ κ, ∀ n, nearSelected p p' (M.selected W V) G n κ = 0 := fun h0 => by
  refine held.ne' ?_
  have mp : MeasurePreserving (fun y : Space3 × Space3 => (WithLp.toLp 2 (M.split y) : Both Space3 Space3)) volume volume :=
    (WithLp.volume_preserving_toLp Space3 Space3).comp (measurePreserving_split M)
  have h1 : ∀ᵐ y : Space3 × Space3, ∀ n, nearSelected p p' (M.selected W V) G n (WithLp.toLp 2 (M.split y)) = 0 := mp.quasiMeasurePreserving.ae h0
  rw [Measure.volume_eq_prod] at h1
  have h2 := Measure.ae_ae_of_ae_prod h1
  rw [setIntegral_congr_ae (g := fun _ => (0 : ℝ)) hW, integral_zero]
  filter_upwards [h2] with P hP hPW
  have one : ∀ i : Fin 2, ∀ᵐ x : Space3, x ∈ V → scatteringOperator hR hD (F P) (site p p' i + x) = 0 := fun i => by
    have h3 := (measurePreserving_add_left (volume : Measure Space3) (site p p' i)).quasiMeasurePreserving.ae (hG.ae P)
    filter_upwards [hP, h3] with x a b hx
    have c := a (i, i)
    have hm : (WithLp.toLp 2 (M.split (P, x)) : Both Space3 Space3) ∈ bothIn (M.selected W V) := (split_mem M W V (P, x)).2 ⟨hPW, hx⟩
    rw [near_of_mem _ _ hm] at c
    have e1 : site p p' i + (WithLp.toLp 2 (M.split (P, x)) : Both Space3 Space3).fst = M.μ₁ • P + (site p p' i + x) := by
      change site p p' i + (M.μ₁ • P + x) = _; abel
    have e2 : -site p p' i + (WithLp.toLp 2 (M.split (P, x)) : Both Space3 Space3).snd = M.μ₂ • P - (site p p' i + x) := by
      change -site p p' i + (M.μ₂ • P - x) = _; abel
    rw [← b, ← c, e1, e2]
  rw [selWeight, branchWeight, setIntegral_congr_ae (g := fun _ => (0 : ℝ)) hV, integral_zero]
  filter_upwards [one 0, one 1] with x a b hx
  have a' := a hx
  have b' := b hx
  simp only [site, Matrix.cons_val_zero, Matrix.cons_val_one] at a' b'
  rw [a', b']; simp

end LongTail

end PhyslibColdAtoms.Scattering
