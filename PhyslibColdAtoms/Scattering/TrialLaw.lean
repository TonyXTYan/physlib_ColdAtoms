/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.TrialBell
import PhyslibColdAtoms.Scattering.LadderPairBell

/-!
# Whole trials with pairs that obey the equation of motion

## Overview

A pair that has flown through real pulses has an amplitude on each pair of rungs. Its square says where the two atoms are found. A trial holds several independent pairs with this law, and all of them see the same lasers. The
lasers may wander from trial to trial. This file has the mean numbers of coincidences in such trials.

## Key results

* `pairLaw` : where the two atoms of a pair are found: the rung and the offset of each atom.
* `pairLaw_outcome` : the chance of an outcome is the count of the pair over its size.
* `trialCount`, `trialCount_eq` : **the mean number of coincidences**, true and accidental, over all numbers of pairs and all wanders of the lasers.
* `countCorr_trial_near` : what the accidental coincidences change in a correlation.

## Hypotheses

The pairs of a trial are independent of each other and have the same amplitudes. Each detector registers an atom with a fixed probability.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics.Bell
open scoped ENNReal

variable {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]

/-! ## A. Where the two atoms are found -/

/-- The rung and the offset of each atom. -/
def place₂ (r₁ : ρ₁ → ℤ) (r₂ : ρ₂ → ℤ) (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) (κ : Both Space3 Space3) : (ℤ × Space3) × (ℤ × Space3) := ((rungs r₁ j.1, κ.fst), (rungs r₂ j.2, κ.snd))

omit [Fintype ρ₁] [Fintype ρ₂] in
lemma measurable_place₂ (r₁ : ρ₁ → ℤ) (r₂ : ρ₂ → ℤ) (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) : Measurable (place₂ r₁ r₂ j) :=
  (measurable_const.prodMk measurable_both.1).prodMk (measurable_const.prodMk measurable_both.2)

/-- **Where the two atoms of a pair are found** when it has the amplitudes `b`. -/
noncomputable def pairLaw (r₁ : ρ₁ → ℤ) (r₂ : ρ₂ → ℤ) (b : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)) : Measure ((ℤ × Space3) × (ℤ × Space3)) :=
  (ENNReal.ofReal (sizeOf₂ b ^ 2))⁻¹ • ∑ j, ((volume : Measure (Both Space3 Space3)).withDensity fun κ => ENNReal.ofReal (‖b j κ‖ ^ 2)).map (place₂ r₁ r₂ j)

/-- The first atom comes out on the rung `i`, the second on the rung `j`, with offsets in `D`. -/
def rungSet (D : Set (Space3 × Space3)) (i j : Fin 2) : Set ((ℤ × Space3) × (ℤ × Space3)) := {y | y.1.1 = (i : ℤ) ∧ y.2.1 = (j : ℤ) ∧ (y.1.2, y.2.2) ∈ D}

lemma measurableSet_rungSet {D : Set (Space3 × Space3)} (mD : MeasurableSet D) (i j : Fin 2) : MeasurableSet (rungSet D i j) := by
  refine ((measurableSet_singleton (i : ℤ)).preimage (by fun_prop : Measurable fun y : (ℤ × Space3) × (ℤ × Space3) => y.1.1)).inter
    (((measurableSet_singleton (j : ℤ)).preimage (by fun_prop : Measurable fun y : (ℤ × Space3) × (ℤ × Space3) => y.2.1)).inter (mD.preimage ?_))
  fun_prop

section Law

variable {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {b : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)}

lemma lintegral_packet (f : Packet (Both Space3 Space3)) (D : Set (Both Space3 Space3)) : ∫⁻ κ in D, ENNReal.ofReal (‖f κ‖ ^ 2) = ENNReal.ofReal (countIn D f) :=
  (ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq_packet f).integrableOn (ae_of_all _ fun _ => sq_nonneg _)).symm

/-- A pair is somewhere. -/
lemma isProbabilityMeasure_pairLaw (hb : 0 < sizeOf₂ b) : IsProbabilityMeasure (pairLaw r₁ r₂ b) := ⟨by
  have one : ∀ j, ((volume : Measure (Both Space3 Space3)).withDensity fun κ => ENNReal.ofReal (‖b j κ‖ ^ 2)).map (place₂ r₁ r₂ j) univ = ENNReal.ofReal (‖b j‖ ^ 2) := fun j => by
    rw [Measure.map_apply (measurable_place₂ r₁ r₂ j) MeasurableSet.univ, preimage_univ, withDensity_apply _ MeasurableSet.univ, lintegral_packet, countIn, setIntegral_univ, ← norm_sq_packet]
  rw [pairLaw, _root_.smul_apply, _root_.sum_apply, Finset.sum_congr rfl fun j _ => one j, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, sizeOf₂,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), smul_eq_mul]
  refine ENNReal.inv_mul_cancel ?_ ENNReal.ofReal_ne_top
  have : 0 < sizeOf₂ b ^ 2 := by positivity
  rw [sizeOf₂, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at this
  exact (ENNReal.ofReal_pos.2 this).ne'⟩

/-- **The chance of an outcome** is the count of the pair in this outcome over its size. -/
theorem pairLaw_outcome (h₁ : Function.Injective (rungs r₁)) (h₂ : Function.Injective (rungs r₂)) (hb : 0 < sizeOf₂ b) {D : Set (Space3 × Space3)} (mD : MeasurableSet D) (i j : Fin 2) :
    pairLaw r₁ r₂ b (rungSet D i j) = ENNReal.ofReal (countIn (bothIn D) (b (rung₂ (i, j))) / sizeOf₂ b ^ 2) := by
  classical
  have r : ∀ (r : ρ₁ → ℤ) (i : Fin 2), rungs r (.inl i) = (i : ℤ) := fun r i => by fin_cases i <;> rfl
  have r' : ∀ (r : ρ₂ → ℤ) (i : Fin 2), rungs r (.inl i) = (i : ℤ) := fun r i => by fin_cases i <;> rfl
  have mb := measurableSet_bothIn mD
  have one : ∀ k, ((volume : Measure (Both Space3 Space3)).withDensity fun κ => ENNReal.ofReal (‖b k κ‖ ^ 2)).map (place₂ r₁ r₂ k) (rungSet D i j) =
      if k = rung₂ (i, j) then ENNReal.ofReal (countIn (bothIn D) (b (rung₂ (i, j)))) else 0 := fun k => by
    rw [Measure.map_apply (measurable_place₂ r₁ r₂ k) (measurableSet_rungSet mD i j)]
    split_ifs with h
    · have e : place₂ r₁ r₂ k ⁻¹' rungSet D i j = bothIn D := by
        ext κ; subst h; simp [place₂, rungSet, rung₂, bothIn, r, r']
      rw [e, withDensity_apply _ mb, h, lintegral_packet]
    · have e : place₂ r₁ r₂ k ⁻¹' rungSet D i j = ∅ := by
        ext κ
        simp only [place₂, rungSet, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro a1 a2
        exact absurd (Prod.ext (h₁ (a1.trans (r r₁ i).symm)) (h₂ (a2.trans (r' r₂ j).symm))) h
      rw [e, measure_empty]
  rw [pairLaw, _root_.smul_apply, _root_.sum_apply, Finset.sum_congr rfl fun j _ => one j, Finset.sum_ite_eq' Finset.univ, ite_eq_left (Finset.mem_univ _), smul_eq_mul,
    ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity), div_eq_inv_mul]

end Law

/-! ## B. The coincidences of whole trials -/

variable {X Y Ω : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Ω]

/-- **The mean number of coincidences in the outcome `O`**, over all wanders `ω` of the lasers. A trial holds a number of pairs with the distribution `ρ`, each with the law `μ ω`. The detectors register an atom of the first kind
with the probability `e₁` and one of the second with `e₂`. -/
noncomputable def trialCount (ν : Measure Ω) (ρ : Measure ℕ) (e₁ e₂ : ℝ≥0∞) (μ : Ω → Measure (X × Y)) (O : Set (X × Y)) : ℝ≥0∞ := ∫⁻ ω, meanCount ρ (μ ω) (O.indicator fun _ => e₁ * e₂) ∂ν

/-- True and accidental coincidences. -/
theorem trialCount_eq {ν : Measure Ω} {ρ : Measure ℕ} (hm : meanPairs ρ ≠ ⊤) (ho : meanOthers ρ ≠ ⊤) {e₁ e₂ : ℝ≥0∞} (h₁ : e₁ ≠ ⊤) (h₂ : e₂ ≠ ⊤) {μ : Ω → Measure (X × Y)} (pμ : ∀ ω, IsProbabilityMeasure (μ ω))
    {O : Set (X × Y)} (mO : MeasurableSet O) (meas : AEMeasurable (fun ω => μ ω O) ν) :
    trialCount ν ρ e₁ e₂ μ O = meanPairs ρ * (e₁ * e₂) * ∫⁻ ω, μ ω O ∂ν + meanOthers ρ * (e₁ * e₂) * ∫⁻ ω, ((μ ω).fst.prod (μ ω).snd) O ∂ν := by
  have he : e₁ * e₂ ≠ ⊤ := ENNReal.mul_ne_top h₁ h₂
  have one : ∀ ω, meanCount ρ (μ ω) (O.indicator fun _ => e₁ * e₂) = meanPairs ρ * (e₁ * e₂) * μ ω O + meanOthers ρ * (e₁ * e₂) * ((μ ω).fst.prod (μ ω).snd) O := fun ω => by
    have := pμ ω
    rw [meanCount_eq _ _ (measurable_const.indicator mO), lintegral_indicator_const mO, lintegral_indicator_const mO]; ring
  simp only [trialCount, one]
  rw [lintegral_add_left' (meas.const_mul _), lintegral_const_mul' _ _ (ENNReal.mul_ne_top hm he), lintegral_const_mul' _ _ (ENNReal.mul_ne_top ho he)]

/-! ## C. What the accidental coincidences change -/

/-- Counts that are close in all have a close correlation. -/
lemma corr_near {N N' : Fin 2 → Fin 2 → ℝ} {T r : ℝ} (hT : 0 < T) (h : T ≤ N 0 0 + N 0 1 + N 1 0 + N 1 1) (n0 : ∀ i j, 0 ≤ N' i j)
    (hr : |N' 0 0 - N 0 0| + |N' 0 1 - N 0 1| + |N' 1 0 - N 1 0| + |N' 1 1 - N 1 1| ≤ r * T) :
    |corr N' / (N' 0 0 + N' 0 1 + N' 1 0 + N' 1 1) - corr N / (N 0 0 + N 0 1 + N 1 0 + N 1 1)| ≤ 2 * r := by
  obtain ⟨s, hs⟩ : ∃ s, s = N 0 0 + N 0 1 + N 1 0 + N 1 1 := ⟨_, rfl⟩
  obtain ⟨s', hs'⟩ : ∃ s', s' = N' 0 0 + N' 0 1 + N' 1 0 + N' 1 1 := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = corr N' / s' := ⟨_, rfl⟩
  rw [← hs, ← hs', ← hE]
  have s0 : 0 < s := by rw [hs]; linarith
  have a := n0 0 0; have b := n0 0 1; have c := n0 1 0; have d := n0 1 1
  have s0' : 0 ≤ s' := by rw [hs']; linarith
  obtain ⟨y, hy⟩ : ∃ y, y = |N' 0 0 - N 0 0| + |N' 0 1 - N 0 1| + |N' 1 0 - N 1 0| + |N' 1 1 - N 1 1| := ⟨_, rfl⟩
  have k1 := abs_le.1 (le_refl |N' 0 0 - N 0 0|); have k2 := abs_le.1 (le_refl |N' 0 1 - N 0 1|); have k3 := abs_le.1 (le_refl |N' 1 0 - N 1 0|); have k4 := abs_le.1 (le_refl |N' 1 1 - N 1 1|)
  have x0 : 0 ≤ y := by rw [hy]; positivity
  rw [← hy] at hr
  have c1 : |corr N'| ≤ s' := by rw [hs', abs_le]; simp only [corr]; constructor <;> linarith
  have e1 : E * s' = corr N' := by
    rcases s0'.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]; rw [← h0] at c1; exact (abs_nonpos_iff.1 c1).symm
    · rw [hE, div_mul_cancel₀ _ h0.ne']
  have E1 : |E| ≤ 1 := by rw [hE, abs_div, abs_of_nonneg s0']; exact div_le_one_of_le₀ c1 s0'
  have c2 : |corr N' - corr N| ≤ y := by rw [abs_le, hy]; simp only [corr]; constructor <;> linarith
  have c3 : |s - s'| ≤ y := by rw [abs_le, hs, hs', hy]; constructor <;> linarith
  have e2 : E - corr N / s = ((corr N' - corr N) + E * (s - s')) / s := by rw [← e1]; field_simp; ring
  rw [e2, abs_div, abs_of_pos s0, div_le_iff₀ s0]
  have c4 : |E * (s - s')| ≤ y := by rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) E1).trans c3
  have r0 : 0 ≤ r := by by_contra h'; nlinarith
  calc _ ≤ y + y := (abs_add_le _ _).trans (add_le_add c2 c4)
    _ ≤ 2 * (r * T) := by linarith
    _ ≤ 2 * r * s := by nlinarith [mul_le_mul_of_nonneg_left (h.trans_eq hs.symm) r0]

/-- **What the accidental coincidences and small errors of the counts change in a correlation.** `P` are the counts that the correlation is compared with, `q/Z` is the mean chance of a true coincidence, at most `g` pairs of other pairs
come for each pair, and two atoms of different pairs are counted with at most the chance `α`. -/
theorem countCorr_trial_near {ν : Measure Ω} [IsProbabilityMeasure ν] {ρ : Measure ℕ} (hm0 : meanPairs ρ ≠ 0) (hm : meanPairs ρ ≠ ⊤) {g : ℝ} (g0 : 0 ≤ g) (ho : meanOthers ρ ≤ ENNReal.ofReal g * meanPairs ρ)
    {e₁ e₂ : ℝ≥0∞} (h₁ : e₁ ≠ 0) (h₁' : e₁ ≠ ⊤) (h₂ : e₂ ≠ 0) (h₂' : e₂ ≠ ⊤) {μ : Ω → Measure (X × Y)} (pμ : ∀ ω, IsProbabilityMeasure (μ ω)) {O : Fin 2 → Fin 2 → Set (X × Y)} (mO : ∀ i j, MeasurableSet (O i j))
    (meas : ∀ i j, AEMeasurable (fun ω => μ ω (O i j)) ν) {q P : Fin 2 → Fin 2 → ℝ} {Z : ℝ} (Z0 : 0 < Z) (q0 : ∀ i j, 0 ≤ q i j) (hq : ∀ i j, ∫⁻ ω, μ ω (O i j) ∂ν = ENNReal.ofReal (q i j / Z)) {T r x : ℝ} (hT : 0 < T)
    (h : T ≤ P 0 0 + P 0 1 + P 1 0 + P 1 1) (hx : ∀ i j, |q i j - P i j| ≤ x) {α : ℝ} (α0 : 0 ≤ α) (acc : ∀ ω, ∑ i, ∑ j, ((μ ω).fst.prod (μ ω).snd) (O i j) ≤ ENNReal.ofReal α)
    (hr : 4 * x + g * Z * α ≤ r * T) :
    |countCorr (fun i j => trialCount ν ρ e₁ e₂ μ (O i j)) - corr P / (P 0 0 + P 0 1 + P 1 0 + P 1 1)| ≤ 2 * r := by
  have ho' : meanOthers ρ ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm) ho
  have k0 : 0 < (meanPairs ρ).toReal := ENNReal.toReal_pos hm0 hm
  have he0 : 0 < (e₁ * e₂).toReal := ENNReal.toReal_pos (mul_ne_zero h₁ h₂) (ENNReal.mul_ne_top h₁' h₂')
  obtain ⟨A, hA⟩ : ∃ A : Fin 2 → Fin 2 → ℝ≥0∞, A = fun i j => ∫⁻ ω, ((μ ω).fst.prod (μ ω).snd) (O i j) ∂ν := ⟨_, rfl⟩
  have As : A 0 0 + A 0 1 + A 1 0 + A 1 1 ≤ ENNReal.ofReal α := by
    rw [hA]
    calc _ ≤ ∫⁻ ω, (((μ ω).fst.prod (μ ω).snd) (O 0 0) + ((μ ω).fst.prod (μ ω).snd) (O 0 1) + ((μ ω).fst.prod (μ ω).snd) (O 1 0) + ((μ ω).fst.prod (μ ω).snd) (O 1 1)) ∂ν :=
          (add_le_add_left ((add_le_add_left (le_lintegral_add _ _) _).trans (le_lintegral_add _ _)) _).trans (le_lintegral_add _ _)
      _ ≤ ∫⁻ _, ENNReal.ofReal α ∂ν := lintegral_mono fun ω => le_trans (le_of_eq (by rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; ring)) (acc ω)
      _ = ENNReal.ofReal α := by rw [lintegral_const, measure_univ, mul_one]
  have At : ∀ i j, A i j ≠ ⊤ := by
    have k := ne_top_of_le_ne_top ENNReal.ofReal_ne_top As
    simp only [ENNReal.add_ne_top] at k
    intro i j; fin_cases i <;> fin_cases j
    exacts [k.1.1.1, k.1.1.2, k.1.2, k.2]
  have As' : (A 0 0).toReal + (A 0 1).toReal + (A 1 0).toReal + (A 1 1).toReal ≤ α := by
    rw [← ENNReal.toReal_add (At _ _) (At _ _), ← ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨At _ _, At _ _⟩) (At _ _),
      ← ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨At _ _, At _ _⟩, At _ _⟩) (At _ _)]
    exact ENNReal.toReal_le_of_le_ofReal α0 As
  obtain ⟨c, hc⟩ : ∃ c, c = (meanPairs ρ).toReal * (e₁ * e₂).toReal / Z := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; positivity
  obtain ⟨N', hN'⟩ : ∃ N' : Fin 2 → Fin 2 → ℝ, N' = fun i j => q i j + (meanOthers ρ).toReal / (meanPairs ρ).toReal * Z * (A i j).toReal := ⟨_, rfl⟩
  have e : ∀ i j, (trialCount ν ρ e₁ e₂ μ (O i j)).toReal = c * N' i j := fun i j => by
    have k := trialCount_eq hm ho' h₁' h₂' pμ (mO i j) (meas i j)
    have he : e₁ * e₂ ≠ ⊤ := ENNReal.mul_ne_top h₁' h₂'
    rw [hq, show ∫⁻ ω, ((μ ω).fst.prod (μ ω).snd) (O i j) ∂ν = A i j by rw [hA]] at k
    rw [k, hc, hN']
    generalize e₁ * e₂ = E at he
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (ENNReal.mul_ne_top hm he) ENNReal.ofReal_ne_top) (ENNReal.mul_ne_top (ENNReal.mul_ne_top ho' he) (At i j)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg (q0 i j) Z0.le)]
    field_simp
  have few : (meanOthers ρ).toReal / (meanPairs ρ).toReal ≤ g := by
    rw [div_le_iff₀ k0]
    have h8 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm) ho
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal g0] at h8
  have eC : countCorr (fun i j => trialCount ν ρ e₁ e₂ μ (O i j)) = corr N' / (N' 0 0 + N' 0 1 + N' 1 0 + N' 1 1) := by
    simp only [countCorr, corr, e, ← mul_add, ← mul_sub]
    exact mul_div_mul_left _ _ c0.ne'
  have add0 : ∀ i j, 0 ≤ (meanOthers ρ).toReal / (meanPairs ρ).toReal * Z * (A i j).toReal := fun i j => by positivity
  rw [eC]
  have one : ∀ i j, |N' i j - P i j| ≤ x + g * Z * (A i j).toReal := fun i j => by
    have e3 : N' i j - P i j = (q i j - P i j) + (meanOthers ρ).toReal / (meanPairs ρ).toReal * Z * (A i j).toReal := by rw [hN']; ring
    rw [e3]
    refine (abs_add_le _ _).trans (add_le_add (hx i j) ?_)
    rw [abs_of_nonneg (add0 i j)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right few Z0.le) ENNReal.toReal_nonneg
  refine corr_near hT h (fun i j => by rw [hN']; exact add_nonneg (q0 i j) (add0 i j)) ?_
  have := one 0 0; have := one 0 1; have := one 1 0; have := one 1 1
  have := mul_le_mul_of_nonneg_left As' (mul_nonneg g0 Z0.le)
  linarith

end PhyslibColdAtoms.Scattering
