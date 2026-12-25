/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.PulsedLaw
import PhyslibColdAtoms.Scattering.SeveralPairs

/-!
# `S` from whole trials, with several pairs and detectors that miss atoms

## Overview

In `CrossedCollision` each trial holds one pair and `S` counts the pairs that both detectors see. An experiment counts coincidences: one
atom of each kind with fitting momenta, whatever pairs they come from. Here a trial holds any number of independent pairs, and each
detector registers an atom with some probability.

## Key results

* `measurePreserving_split`, `setLIntegral_selected` : from the momenta of the two atoms to the total momentum and the offset.
* `IsWaveOfPair` : the wave of a pair as one function of the two momenta.
* `trialCHSH` : `S` from the mean numbers of coincidences.
* `trialCHSH_ge` : **`S ≥ (S₁ - 4r)/(1 + r)`**, with `S₁` for one pair in each trial and `r` accidental coincidences for each true one.
  The efficiencies of the detectors drop out, because true and accidental coincidences lose the same part.

## Hypotheses

Those of `CrossedCollision` without the one pair in each trial. The laser beams are the same in every trial. The pairs are independent and have the same state, the efficiency of a
detector is the same for all momenta, and the two selected regions of an atom don't overlap. Only coincidences are counted, so the
result assumes that the atoms that are missed are like the others.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Bragg
open scoped ENNReal Topology

/-! ## A. From the momenta of the atoms to the total momentum and the offset -/

variable (M : TwoMasses) (B : BraggBeams)

/-- The momenta of both atoms, up to `±p` or `±p'`, for the total momentum `P` and the offset `x`. -/
noncomputable def TwoMasses.split (y : Space3 × Space3) : Space3 × Space3 := (M.μ₁ • y.1 + y.2, M.μ₂ • y.1 - y.2)

/-- The momenta of the two atoms with a total momentum in `W` and an offset in `V`. -/
def TwoMasses.selected (W V : Set Space3) : Set (Space3 × Space3) := {κ | κ.1 + κ.2 ∈ W ∧ M.μ₂ • κ.1 - M.μ₁ • κ.2 ∈ V}

lemma measurableSet_selected {W V : Set Space3} (hW : MeasurableSet W) (hV : MeasurableSet V) : MeasurableSet (M.selected W V) :=
  (hW.preimage (by fun_prop : Measurable fun κ : Space3 × Space3 => κ.1 + κ.2)).inter
    (hV.preimage (by fun_prop : Measurable fun κ : Space3 × Space3 => M.μ₂ • κ.1 - M.μ₁ • κ.2))

lemma split_mem (W V : Set Space3) (y : Space3 × Space3) : M.split y ∈ M.selected W V ↔ y ∈ W ×ˢ V := by
  have h3 : M.μ₂ = 1 - M.μ₁ := by linarith [M.μ_add]
  have e1 : M.μ₁ • y.1 + y.2 + (M.μ₂ • y.1 - y.2) = y.1 := by rw [h3]; module
  have e2 : M.μ₂ • (M.μ₁ • y.1 + y.2) - M.μ₁ • (M.μ₂ • y.1 - y.2) = y.2 := by rw [h3]; module
  simp only [TwoMasses.split, TwoMasses.selected, mem_ofPred_eq, e1, e2, mem_prod]

lemma measurePreserving_split : MeasurePreserving M.split (volume : Measure (Space3 × Space3)) volume := by
  have h3 : M.μ₂ = 1 - M.μ₁ := by linarith [M.μ_add]
  have s1 : MeasurePreserving (fun y : Space3 × Space3 => (y.1, M.μ₁ • y.1 + y.2)) (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product (g := fun P x => M.μ₁ • P + x) (by fun_prop)
      (ae_of_all _ fun P => (measurePreserving_add_left (volume : Measure Space3) (M.μ₁ • P)).map_eq)
  have s2 : MeasurePreserving (fun y : Space3 × Space3 => (y.1, y.2 - y.1)) (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product (g := fun κ P => P - κ) (by fun_prop)
      (ae_of_all _ fun κ => (measurePreserving_sub_right (volume : Measure Space3) κ).map_eq)
  have h := s2.comp (Measure.measurePreserving_swap.comp s1)
  have e : ((fun y : Space3 × Space3 => (y.1, y.2 - y.1)) ∘ Prod.swap ∘ fun y : Space3 × Space3 => (y.1, M.μ₁ • y.1 + y.2)) = M.split := by
    funext y
    simp only [Function.comp, Prod.swap, TwoMasses.split, h3]
    congr 1; module
  rw [e] at h
  exact h

lemma setLIntegral_selected {W V : Set Space3} (hW : MeasurableSet W) (hV : MeasurableSet V) {g : Space3 × Space3 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ κ in M.selected W V, g κ = ∫⁻ y in W ×ˢ V, g (M.split y) := by
  have h := (measurePreserving_split M).setLIntegral_comp_preimage (measurableSet_selected M hW hV) hg
  have e : M.split ⁻¹' M.selected W V = W ×ˢ V := Set.ext fun y => split_mem M W V y
  rw [← h, e]

/-- **`Φ` is the wave of the pair in the momenta of both atoms**, as a function that can be measured in both together. For each total
momentum it agrees with the relative wave `Ψ P` at almost every relative momentum. -/
structure IsWaveOfPair (t : ℝ) (Ψ : Space3 → Space3 → ℂ) (Φ : Space3 → Space3 → ℂ) : Prop where
  measurable : Measurable (Function.uncurry Φ)
  ae : ∀ P, ∀ᵐ K : Space3, Φ (M.μ₁ • P + K) (M.μ₂ • P - K) = atomWave M t Ψ (M.μ₁ • P + K) (M.μ₂ • P - K)

variable {M} in
/-- The four amplitudes for almost every offset. -/
lemma IsWaveOfPair.four {t : ℝ} {Ψ Φ : Space3 → Space3 → ℂ} (h : IsWaveOfPair M t Ψ Φ) (p p' P : Space3) :
    ∀ᵐ x : Space3, fourPair (Φ (p + (M.split (P, x)).1) (-p + (M.split (P, x)).2)) (Φ (p + (M.split (P, x)).1) (-p' + (M.split (P, x)).2))
      (Φ (p' + (M.split (P, x)).1) (-p + (M.split (P, x)).2)) (Φ (p' + (M.split (P, x)).1) (-p' + (M.split (P, x)).2)) = fourState M t Ψ p p' P x := by
  have h3 : M.μ₂ = 1 - M.μ₁ := by linarith [M.μ_add]
  have one : ∀ a b : Space3, ∀ᵐ x : Space3, Φ (a + (M.split (P, x)).1) (-b + (M.split (P, x)).2) =
      atomWave M t Ψ (M.μ₁ • P + (a + x)) (M.μ₂ • P - (b + x)) := fun a b => by
    have h1 := (measurePreserving_add_left (volume : Measure Space3) (a - M.μ₁ • (a - b))).quasiMeasurePreserving.ae
      (h.ae (P + (a - b)))
    filter_upwards [h1] with x hx
    have e1 : M.μ₁ • (P + (a - b)) + (a - M.μ₁ • (a - b) + x) = M.μ₁ • P + (a + x) := by module
    have e2 : M.μ₂ • (P + (a - b)) - (a - M.μ₁ • (a - b) + x) = M.μ₂ • P - (b + x) := by rw [h3]; module
    have e3 : a + (M.split (P, x)).1 = M.μ₁ • P + (a + x) := by simp only [TwoMasses.split]; abel
    have e4 : -b + (M.split (P, x)).2 = M.μ₂ • P - (b + x) := by simp only [TwoMasses.split]; abel
    rw [e1, e2] at hx
    rw [e3, e4, hx]
  filter_upwards [one p p, one p p', one p' p, one p' p'] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4, fourState]

/-- The number of pairs of such a wave. -/
lemma IsWaveOfPair.lintegral_eq {t : ℝ} {Ψ Φ : Space3 → Space3 → ℂ} (h : IsWaveOfPair M t Ψ Φ) :
    ∫⁻ y : Space3 × Space3, ‖Φ y.1 y.2‖ₑ ^ 2 = ∫⁻ P, ∫⁻ K, ‖momenta (Ψ P) K‖ₑ ^ 2 := by
  have h3 : M.μ₂ = 1 - M.μ₁ := by linarith [M.μ_add]
  have m : Measurable fun y : Space3 × Space3 => ‖Φ y.1 y.2‖ₑ ^ 2 := h.measurable.eNorm.pow_const 2
  have mS := (measurePreserving_split M).measurable
  have m2 : Measurable fun y : Space3 × Space3 => ‖Φ (M.split y).1 (M.split y).2‖ₑ ^ 2 := m.comp mS
  rw [← (measurePreserving_split M).lintegral_comp m, Measure.volume_eq_prod, lintegral_prod _ m2.aemeasurable]
  refine lintegral_congr fun P => lintegral_congr_ae ?_
  filter_upwards [h.ae P] with K hK
  have e := atomWave_eq M t Ψ P K K
  have e4 : M.μ₂ • K + M.μ₁ • K = K := by rw [h3]; module
  simp only [TwoMasses.split]
  rw [hK, e, e4, eNorm_mul, ← ofReal_norm (energyPhase _ _ _), norm_energyPhase, ENNReal.ofReal_one, one_mul, sub_self, add_zero]

/-! ## B. The pulses in terms of each atom's own momentum -/

/-- The pulses of the first atom at the momentum `κ` up to `p` or `p'`, with the strength of the beams that it sees. -/
noncomputable def firstPulses (P₀ p p' : Space3) (t φ : ℝ) (κ : Space3) : Matrix (Fin 2) (Fin 2) ℂ :=
  pulses₁ M (B.seen κ κ) P₀ p p' t φ 0 κ

/-- The pulses of the second atom at the momentum `κ` up to `-p` or `-p'`. -/
noncomputable def secondPulses (P₀ p p' : Space3) (t φ : ℝ) (κ : Space3) : Matrix (Fin 2) (Fin 2) ℂ :=
  pulses₂ M (B.seen κ κ) P₀ p p' t φ 0 (-κ)

lemma firstPulses_split (P₀ p p' : Space3) (t φ : ℝ) (P x : Space3) : firstPulses M B P₀ p p' t φ (M.split (P, x)).1 =
    pulses₁ M (B.at M P x) P₀ p p' t φ P x := by
  have e : ∀ a : Space3, M.μ₁ • (0 : Space3) + (a + (M.μ₁ • P + x)) = M.μ₁ • P + (a + x) := fun a => by module
  have e1 : M.μ₁ • ((0 : Space3) - P₀) + (M.μ₁ • P + x) = M.μ₁ • (P - P₀) + x := by module
  simp only [firstPulses, pulses₁, BraggBeams.at, BraggBeams.seen, BraggLasers.scale, TwoMasses.split, e, TwoMasses.doppler₁, e1]

lemma secondPulses_split (P₀ p p' : Space3) (t φ : ℝ) (P x : Space3) :
    secondPulses M B P₀ p p' t φ (M.split (P, x)).2 = pulses₂ M (B.at M P x) P₀ p p' t φ P x := by
  have e : ∀ a : Space3, M.μ₂ • (0 : Space3) - (a + -(M.μ₂ • P - x)) = M.μ₂ • P - (a + x) := fun a => by module
  have e1 : M.μ₂ • ((0 : Space3) - P₀) - -(M.μ₂ • P - x) = M.μ₂ • (P - P₀) - x := by module
  simp only [secondPulses, pulses₂, BraggBeams.at, BraggBeams.seen, BraggLasers.scale, TwoMasses.split, e, TwoMasses.doppler₂, e1]

lemma pulses_facts (P₀ p p' : Space3) (t φ : ℝ) : (∀ κ, firstPulses M B P₀ p p' t φ κ ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
    (∀ κ, secondPulses M B P₀ p p' t φ κ ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧ (∀ i j, Measurable fun κ => firstPulses M B P₀ p p' t φ κ i j) ∧
      ∀ i j, Measurable fun κ => secondPulses M B P₀ p p' t φ κ i j := by
  have e₁ : ∀ κ, firstPulses M B P₀ p p' t φ κ = pulses₁ M (B.at M 0 κ) P₀ p p' t φ 0 κ := fun κ => by
    simp only [firstPulses, pulses₁, BraggBeams.at, BraggBeams.seen, BraggLasers.scale, smul_zero, zero_add]
  have e₂ : ∀ κ, secondPulses M B P₀ p p' t φ κ = pulses₂ M (B.at M 0 (-κ)) P₀ p p' t φ 0 (-κ) := fun κ => by
    simp only [secondPulses, pulses₂, BraggBeams.at, BraggBeams.seen, BraggLasers.scale, smul_zero, zero_sub, neg_neg]
  refine ⟨fun κ => (pulses_mem M (B.seen κ κ) P₀ p p' t φ 0 κ).1, fun κ => (pulses_mem M (B.seen κ κ) P₀ p p' t φ 0 (-κ)).2, fun i j => ?_, fun i j => ?_⟩
  · simp only [e₁]
    exact (continuous_beamPulses M B P₀ p p' t φ (continuous_const (y := (0 : Space3))) continuous_id i j).1.measurable
  · simp only [e₂]
    exact (continuous_beamPulses M B P₀ p p' t φ (continuous_const (y := (0 : Space3))) continuous_neg i j).2.measurable

/-! ## C. `S` from the counts of whole trials -/

/-- The correlation from four mean counts. -/
noncomputable def countCorr (N : Fin 2 → Fin 2 → ℝ≥0∞) : ℝ :=
  corr (fun i j => (N i j).toReal) / ((N 0 0).toReal + (N 0 1).toReal + (N 1 0).toReal + (N 1 1).toReal)

/-- Counts that are a sum of true and accidental ones. -/
lemma countCorr_add {N P A : Fin 2 → Fin 2 → ℝ≥0∞} {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hP : ∀ i j, P i j ≠ ⊤) (hA : ∀ i j, A i j ≠ ⊤)
    (h : ∀ i j, N i j = a * P i j + b * A i j) : countCorr N = (a.toReal * corr (fun i j => (P i j).toReal) + b.toReal * corr (fun i j => (A i j).toReal)) /
      (a.toReal * (∑ i, ∑ j, P i j).toReal + b.toReal * (∑ i, ∑ j, A i j).toReal) := by
  have e : ∀ i j, (N i j).toReal = a.toReal * (P i j).toReal + b.toReal * (A i j).toReal := fun i j => by
    rw [h, ENNReal.toReal_add (ENNReal.mul_ne_top ha (hP i j)) (ENNReal.mul_ne_top hb (hA i j)), ENNReal.toReal_mul, ENNReal.toReal_mul]
  have s : ∀ Q : Fin 2 → Fin 2 → ℝ≥0∞, (∀ i j, Q i j ≠ ⊤) → (∑ i, ∑ j, Q i j).toReal =
      (Q 0 0).toReal + (Q 0 1).toReal + ((Q 1 0).toReal + (Q 1 1).toReal) := fun Q hQ => by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hQ _ _, hQ _ _⟩)
      (ENNReal.add_ne_top.2 ⟨hQ _ _, hQ _ _⟩), ENNReal.toReal_add (hQ _ _) (hQ _ _), ENNReal.toReal_add (hQ _ _) (hQ _ _)]
  rw [countCorr, s P hP, s A hA]
  simp only [corr, e]
  congr 1 <;> ring

lemma abs_corr_toReal_le {A : Fin 2 → Fin 2 → ℝ≥0∞} (hA : ∀ i j, A i j ≠ ⊤) :
    |corr fun i j => (A i j).toReal| ≤ (∑ i, ∑ j, A i j).toReal := by
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hA _ _, hA _ _⟩)
      (ENNReal.add_ne_top.2 ⟨hA _ _, hA _ _⟩), ENNReal.toReal_add (hA _ _) (hA _ _), ENNReal.toReal_add (hA _ _) (hA _ _), abs_le]
  have h := fun i j => ENNReal.toReal_nonneg (a := A i j)
  have h1 := h 0 0
  have h2 := h 0 1
  have h3 := h 1 0
  have h4 := h 1 1
  simp only [corr]
  constructor <;> linarith

/-- **`S` from the mean counts of trials with several pairs.** The number of pairs in a trial has the distribution `ρ`, the detectors
register an atom of the first kind with the probability `e₁` and one of the second with `e₂`. The pair has the wave `Φ` when the
mirror pulses come. A coincidence is one atom of each kind with a total momentum closer than `w` to `P₀` and an offset below `η`. -/
noncomputable def trialCHSH (ρ : Measure ℕ) (e₁ e₂ : ℝ≥0∞) (P₀ : Space3) (w η t T₁ T₂ : ℝ) (Φ : Space3 → Space3 → ℂ) (p p' : Space3)
    (a₀ a₁ b₀ b₁ : ℝ) : ℝ :=
  bellS (fun φ₁ φ₂ => countCorr fun i j => meanCount ρ (momentumLaw (pairAfter (firstPulses M B P₀ p p' (t + T₁) φ₁)
      (secondPulses M B P₀ p p' (t + T₂) φ₂) p p' (Metric.ball (M.μ₁ • P₀) (M.μ₁ * w + η)) (Metric.ball (M.μ₂ • P₀) (M.μ₂ * w + η)) Φ))
    ((outcomeSet p p' (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) i j).indicator fun _ => e₁ * e₂)) a₀ a₁ b₀ b₁

/-- The regions of the two atoms hold every selected pair. -/
lemma selected_subset (P₀ : Space3) (w η : ℝ) : M.selected (Metric.ball P₀ w) (Metric.ball 0 η) ⊆
    Metric.ball (M.μ₁ • P₀) (M.μ₁ * w + η) ×ˢ Metric.ball (M.μ₂ • P₀) (M.μ₂ * w + η) := by
  have h3 : M.μ₂ = 1 - M.μ₁ := by linarith [M.μ_add]
  have h1 : 0 < M.μ₁ := div_pos M.m₁_pos M.total_pos
  have h2 : 0 < M.μ₂ := div_pos M.m₂_pos M.total_pos
  intro κ hκ
  have a1 : ‖κ.1 + κ.2 - P₀‖ < w := by rw [← dist_eq_norm]; exact hκ.1
  have a2 : ‖M.μ₂ • κ.1 - M.μ₁ • κ.2‖ < η := by rw [← dist_zero_right]; exact hκ.2
  constructor
  · rw [Metric.mem_ball, dist_eq_norm]
    have e : κ.1 - M.μ₁ • P₀ = M.μ₁ • (κ.1 + κ.2 - P₀) + (M.μ₂ • κ.1 - M.μ₁ • κ.2) := by rw [h3]; module
    rw [e]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, Real.norm_of_nonneg h1.le]
    exact add_lt_add (mul_lt_mul_of_pos_left a1 h1) a2
  · rw [Metric.mem_ball, dist_eq_norm]
    have e : κ.2 - M.μ₂ • P₀ = M.μ₂ • (κ.1 + κ.2 - P₀) - (M.μ₂ • κ.1 - M.μ₁ • κ.2) := by rw [h3]; module
    rw [e]
    refine (norm_sub_le _ _).trans_lt ?_
    rw [norm_smul, Real.norm_of_nonneg h2.le]
    exact add_lt_add (mul_lt_mul_of_pos_left a1 h2) a2

/-- Two balls that are far enough apart. -/
lemma apart_ball {p p' c : Space3} {R : ℝ} (h : 2 * R ≤ ‖p' - p‖) : Apart p p' (Metric.ball c R) := fun κ hκ h' => by
  rw [Metric.mem_ball, dist_eq_norm] at hκ h'
  have e : p' - p = (p' + κ - p - c) - (κ - c) := by abel
  have := norm_sub_le (p' + κ - p - c) (κ - c)
  rw [← e] at this
  linarith

/-- Outcomes of one pair: from the probabilities to the integrals over the total momentum and the offset. -/
lemma toReal_outcome {U V : Space3 → Matrix (Fin 2) (Fin 2) ℂ} (mU : ∀ i j, Measurable fun κ => U κ i j) (mV : ∀ i j, Measurable fun κ => V κ i j)
    {Φ : Space3 → Space3 → ℂ} (mΦ : Measurable (Function.uncurry Φ)) (p p' : Space3) {W O : Set Space3} (hW : MeasurableSet W) (hO : MeasurableSet O)
    (i j : Fin 2) (fin : ∫⁻ κ in M.selected W O, ENNReal.ofReal (outProb (U κ.1) (V κ.2) (fourPair (Φ (p + κ.1) (-p + κ.2)) (Φ (p + κ.1) (-p' + κ.2))
      (Φ (p' + κ.1) (-p + κ.2)) (Φ (p' + κ.1) (-p' + κ.2))) i j) ≠ ⊤) :
    IntegrableOn (fun y : Space3 × Space3 => outProb (U (M.split y).1) (V (M.split y).2) (fourPair (Φ (p + (M.split y).1) (-p + (M.split y).2))
        (Φ (p + (M.split y).1) (-p' + (M.split y).2)) (Φ (p' + (M.split y).1) (-p + (M.split y).2)) (Φ (p' + (M.split y).1) (-p' + (M.split y).2))) i j)
        (W ×ˢ O) ∧
      (∫⁻ κ in M.selected W O, ENNReal.ofReal (outProb (U κ.1) (V κ.2) (fourPair (Φ (p + κ.1) (-p + κ.2)) (Φ (p + κ.1) (-p' + κ.2))
        (Φ (p' + κ.1) (-p + κ.2)) (Φ (p' + κ.1) (-p' + κ.2))) i j)).toReal =
        ∫ y in W ×ˢ O, outProb (U (M.split y).1) (V (M.split y).2) (fourPair (Φ (p + (M.split y).1) (-p + (M.split y).2))
          (Φ (p + (M.split y).1) (-p' + (M.split y).2)) (Φ (p' + (M.split y).1) (-p + (M.split y).2)) (Φ (p' + (M.split y).1) (-p' + (M.split y).2))) i j := by
  obtain ⟨o, ho⟩ : ∃ o : Space3 × Space3 → ℝ, o = fun κ => outProb (U κ.1) (V κ.2) (fourPair (Φ (p + κ.1) (-p + κ.2)) (Φ (p + κ.1) (-p' + κ.2))
      (Φ (p' + κ.1) (-p + κ.2)) (Φ (p' + κ.1) (-p' + κ.2))) i j := ⟨_, rfl⟩
  have o0 : ∀ κ, 0 ≤ o κ := fun κ => by rw [ho]; exact Complex.normSq_nonneg _
  have mo : Measurable o := by
    have a : ∀ r r' : Space3, Measurable fun κ : Space3 × Space3 => Φ (r + κ.1) (r' + κ.2) := fun r r' =>
      mΦ.comp (by fun_prop : Measurable fun κ : Space3 × Space3 => (r + κ.1, r' + κ.2))
    have u : ∀ a b, Measurable fun κ : Space3 × Space3 => U κ.1 a b := fun a b => (mU a b).comp measurable_fst
    have v : ∀ a b, Measurable fun κ : Space3 × Space3 => V κ.2 a b := fun a b => (mV a b).comp measurable_snd
    rw [ho]
    simp only [outProb_fourPair]
    exact Complex.continuous_normSq.measurable.comp (((((u i 0).mul (v j 0)).mul (a p (-p))).add (((u i 0).mul (v j 1)).mul (a p (-p')))).add
      (((u i 1).mul (v j 0)).mul (a p' (-p))) |>.add (((u i 1).mul (v j 1)).mul (a p' (-p'))))
  have e : ∀ κ, outProb (U κ.1) (V κ.2) (fourPair (Φ (p + κ.1) (-p + κ.2)) (Φ (p + κ.1) (-p' + κ.2)) (Φ (p' + κ.1) (-p + κ.2))
      (Φ (p' + κ.1) (-p' + κ.2))) i j = o κ := fun κ => by rw [ho]
  simp only [e] at fin ⊢
  have ms : Measurable fun y => o (M.split y) := mo.comp (measurePreserving_split M).measurable
  rw [setLIntegral_selected M hW hO mo.ennreal_ofReal] at fin ⊢
  refine ⟨⟨ms.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => o0 _)]
    exact lt_top_iff_ne_top.2 fin
  · exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => o0 _) ms.aestronglyMeasurable).symm

/-- Sums of four integrals. -/
lemma integral_four {α : Type*} [MeasurableSpace α] {ν : Measure α} {a b c d : α → ℝ} (ha : Integrable a ν) (hb : Integrable b ν) (hc : Integrable c ν)
    (hd : Integrable d ν) : ∫ y, (a y + b y + c y + d y) ∂ν = (∫ y, a y ∂ν) + (∫ y, b y ∂ν) + (∫ y, c y ∂ν) + ∫ y, d y ∂ν ∧
      ∫ y, (a y + d y - b y - c y) ∂ν = (∫ y, a y ∂ν) + (∫ y, d y ∂ν) - (∫ y, b y ∂ν) - ∫ y, c y ∂ν := by
  have i1 : Integrable (fun y => a y + b y) ν := ha.add hb
  have i2 : Integrable (fun y => a y + b y + c y) ν := i1.add hc
  have i3 : Integrable (fun y => a y + d y) ν := ha.add hd
  have i4 : Integrable (fun y => a y + d y - b y) ν := i3.sub hb
  exact ⟨by rw [integral_add i2 hd, integral_add i1 hc, integral_add ha hb], by rw [integral_sub i4 hc, integral_sub i3 hb, integral_add ha hd]⟩

variable {M B}

/-- **From one pair in each trial to several.** `r` is the ratio of accidental to true coincidences, `⟨n(n - 1)⟩/⟨n⟩` times the ratio of
the two chances. The efficiencies of the detectors drop out. -/
theorem trialCHSH_ge {ρ : Measure ℕ} (hm : meanPairs ρ ≠ 0) (hm1 : meanPairs ρ ≠ ⊤) (ho : meanOthers ρ ≠ ⊤) {e₁ e₂ : ℝ≥0∞} (h₁ : e₁ ≠ 0) (h₁' : e₁ ≠ ⊤)
    (h₂ : e₂ ≠ 0) (h₂' : e₂ ≠ ⊤) {P₀ p p' : Space3} {w η : ℝ} (hq₁ : 2 * (M.μ₁ * w + η) ≤ ‖p' - p‖) (hq₂ : 2 * (M.μ₂ * w + η) ≤ ‖p' - p‖) {t T₁ T₂ : ℝ}
    {Ψ Φ : Space3 → Space3 → ℂ} (hΦ : IsWaveOfPair M t Ψ Φ) (h0 : ∫⁻ y : Space3 × Space3, ‖Φ y.1 y.2‖ₑ ^ 2 ≠ 0)
    (h1 : ∫⁻ y : Space3 × Space3, ‖Φ y.1 y.2‖ₑ ^ 2 ≠ ⊤) (hs : trueShare Φ p p' (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) ≠ 0) {r : ℝ}
    (hr : r = (meanOthers ρ).toReal / (meanPairs ρ).toReal * ((accidentalShare Φ p p' (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))).toReal /
      (trueShare Φ p p' (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))).toReal)) (a₀ a₁ b₀ b₁ : ℝ) :
    (windowCHSH M B (Metric.ball P₀ w) P₀ t T₁ T₂ Ψ p p' (Metric.ball 0 η) a₀ a₁ b₀ b₁ - 4 * r) / (1 + r) ≤
      trialCHSH M B ρ e₁ e₂ P₀ w η t T₁ T₂ Φ p p' a₀ a₁ b₀ b₁ := by
  obtain ⟨W, hW⟩ : ∃ W, W = Metric.ball P₀ w := ⟨_, rfl⟩
  obtain ⟨O, hO⟩ : ∃ O, O = Metric.ball (0 : Space3) η := ⟨_, rfl⟩
  obtain ⟨A₁, hA₁⟩ : ∃ A, A = Metric.ball (M.μ₁ • P₀) (M.μ₁ * w + η) := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A, A = Metric.ball (M.μ₂ • P₀) (M.μ₂ * w + η) := ⟨_, rfl⟩
  have mW : MeasurableSet W := by rw [hW]; exact Metric.isOpen_ball.measurableSet
  have mO : MeasurableSet O := by rw [hO]; exact Metric.isOpen_ball.measurableSet
  have m₁ : MeasurableSet A₁ := by rw [hA₁]; exact Metric.isOpen_ball.measurableSet
  have m₂ : MeasurableSet A₂ := by rw [hA₂]; exact Metric.isOpen_ball.measurableSet
  have ap₁ : Apart p p' A₁ := by rw [hA₁]; exact apart_ball hq₁
  have ap₂ : Apart (-p) (-p') A₂ := by rw [hA₂]; exact apart_ball (by rwa [neg_sub_neg, norm_sub_rev])
  have sub : M.selected W O ⊆ A₁ ×ˢ A₂ := by rw [hW, hO, hA₁, hA₂]; exact selected_subset M P₀ w η
  have mD := measurableSet_selected M mW mO
  have mΦ := hΦ.measurable
  rw [← hW, ← hO] at hs hr ⊢
  obtain ⟨D, hD⟩ : ∃ D, D = M.selected W O := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ∫⁻ y : Space3 × Space3, ‖Φ y.1 y.2‖ₑ ^ 2 := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℝ → Space3 → Matrix (Fin 2) (Fin 2) ℂ, U = fun φ => firstPulses M B P₀ p p' (t + T₁) φ := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ℝ → Space3 → Matrix (Fin 2) (Fin 2) ℂ, V = fun φ => secondPulses M B P₀ p p' (t + T₂) φ := ⟨_, rfl⟩
  have uU : ∀ φ κ, U φ κ ∈ Matrix.unitaryGroup (Fin 2) ℂ := fun φ κ => by rw [hU]; exact (pulses_facts M B P₀ p p' (t + T₁) φ).1 κ
  have uV : ∀ φ κ, V φ κ ∈ Matrix.unitaryGroup (Fin 2) ℂ := fun φ κ => by rw [hV]; exact (pulses_facts M B P₀ p p' (t + T₂) φ).2.1 κ
  have mU : ∀ φ i j, Measurable fun κ => U φ κ i j := fun φ i j => by rw [hU]; exact (pulses_facts M B P₀ p p' (t + T₁) φ).2.2.1 i j
  have mV : ∀ φ i j, Measurable fun κ => V φ κ i j := fun φ i j => by rw [hV]; exact (pulses_facts M B P₀ p p' (t + T₂) φ).2.2.2 i j
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ → ℝ → Measure (Space3 × Space3), μ = fun φ₁ φ₂ => momentumLaw (pairAfter (U φ₁) (V φ₂) p p' A₁ A₂ Φ) := ⟨_, rfl⟩
  have eZ : ∀ φ₁ φ₂, ∫⁻ y : Space3 × Space3, ‖pairAfter (U φ₁) (V φ₂) p p' A₁ A₂ Φ y.1 y.2‖ₑ ^ 2 = Z := fun φ₁ φ₂ => by
    rw [hZ]; exact lintegral_pairAfter (uU φ₁) (uV φ₂) (mU φ₁) (mV φ₂) m₁ m₂ ap₁ ap₂ mΦ
  rw [← hZ] at h0 h1
  have pμ : ∀ φ₁ φ₂, IsProbabilityMeasure (μ φ₁ φ₂) := fun φ₁ φ₂ => by
    rw [hμ]; exact isProbabilityMeasure_law (by rwa [eZ]) (by rwa [eZ])
  -- the counts
  have cnt : ∀ φ₁ φ₂ i j, meanCount ρ (μ φ₁ φ₂) ((outcomeSet p p' D i j).indicator fun _ => e₁ * e₂) =
      meanPairs ρ * (e₁ * e₂) * μ φ₁ φ₂ (outcomeSet p p' D i j) + meanOthers ρ * (e₁ * e₂) * ((μ φ₁ φ₂).fst.prod (μ φ₁ φ₂).snd) (outcomeSet p p' D i j) :=
    fun φ₁ φ₂ i j => by
      have mS := measurableSet_outcome p p' (hD ▸ mD) i j
      have := pμ φ₁ φ₂
      rw [meanCount_eq _ _ (measurable_const.indicator mS), lintegral_indicator_const mS, lintegral_indicator_const mS]
      ring
  have he : e₁ * e₂ ≠ ⊤ := ENNReal.mul_ne_top h₁' h₂'
  have sT : ∀ φ₁ φ₂, ∑ i, ∑ j, μ φ₁ φ₂ (outcomeSet p p' D i j) = trueShare Φ p p' D := fun φ₁ φ₂ => by
    have one : ∀ _ : Space3, (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.unitaryGroup (Fin 2) ℂ := fun _ => one_mem _
    have h2 := trueShare_eq (uU φ₁) (uV φ₂) (mU φ₁) (mV φ₂) m₁ m₂ ap₁ ap₂ mΦ mD sub
    have h3 := trueShare_eq (U := fun _ => 1) (V := fun _ => 1) one one (fun _ _ => measurable_const) (fun _ _ => measurable_const) m₁ m₂ ap₁ ap₂ mΦ mD sub
    rw [pairAfter_one] at h3
    rw [hD, h3, ← h2, hμ]; rfl
  have sA : ∀ φ₁ φ₂, ∑ i, ∑ j, ((μ φ₁ φ₂).fst.prod (μ φ₁ φ₂).snd) (outcomeSet p p' D i j) = accidentalShare Φ p p' D := fun φ₁ φ₂ => by
    have h2 := accidentalShare_pairAfter (uU φ₁) (uV φ₂) (mU φ₁) (mV φ₂) m₁ m₂ ap₁ ap₂ mΦ mD sub
    rw [hD, ← h2, hμ]; rfl
  have finP : ∀ φ₁ φ₂ i j, μ φ₁ φ₂ (outcomeSet p p' D i j) ≠ ⊤ := fun φ₁ φ₂ i j => by have := pμ φ₁ φ₂; exact measure_ne_top _ _
  have finA : ∀ φ₁ φ₂ i j, ((μ φ₁ φ₂).fst.prod (μ φ₁ φ₂).snd) (outcomeSet p p' D i j) ≠ ⊤ := fun φ₁ φ₂ i j => by
    have := pμ φ₁ φ₂; exact measure_ne_top _ _
  have cc : ∀ φ₁ φ₂, countCorr (fun i j => meanCount ρ (μ φ₁ φ₂) ((outcomeSet p p' D i j).indicator fun _ => e₁ * e₂)) = _ := fun φ₁ φ₂ =>
    countCorr_add (ENNReal.mul_ne_top hm1 he) (ENNReal.mul_ne_top ho he) (finP φ₁ φ₂) (finA φ₁ φ₂) (cnt φ₁ φ₂)
  -- the correlation of one pair
  have cP : ∀ φ₁ φ₂, corr (fun i j => (μ φ₁ φ₂ (outcomeSet p p' D i j)).toReal) / (trueShare Φ p p' D).toReal =
      (∫ P in W, ∫ x in O, corr (outProb (pulses₁ M (B.at M P x) P₀ p p' (t + T₁) φ₁ P x) (pulses₂ M (B.at M P x) P₀ p p' (t + T₂) φ₂ P x) (fourState M t Ψ p p' P x))) /
        ∫ P in W, ∫ x in O, (outProb (pulses₁ M (B.at M P x) P₀ p p' (t + T₁) φ₁ P x) (pulses₂ M (B.at M P x) P₀ p p' (t + T₂) φ₂ P x) (fourState M t Ψ p p' P x) 0 0 +
          outProb (pulses₁ M (B.at M P x) P₀ p p' (t + T₁) φ₁ P x) (pulses₂ M (B.at M P x) P₀ p p' (t + T₂) φ₂ P x) (fourState M t Ψ p p' P x) 0 1 +
          outProb (pulses₁ M (B.at M P x) P₀ p p' (t + T₁) φ₁ P x) (pulses₂ M (B.at M P x) P₀ p p' (t + T₂) φ₂ P x) (fourState M t Ψ p p' P x) 1 0 +
          outProb (pulses₁ M (B.at M P x) P₀ p p' (t + T₁) φ₁ P x) (pulses₂ M (B.at M P x) P₀ p p' (t + T₂) φ₂ P x) (fourState M t Ψ p p' P x) 1 1) := fun φ₁ φ₂ => by
    obtain ⟨o, hoo⟩ : ∃ o : Fin 2 → Fin 2 → Space3 × Space3 → ℝ, o = fun i j y => outProb (U φ₁ (M.split y).1) (V φ₂ (M.split y).2)
      (fourPair (Φ (p + (M.split y).1) (-p + (M.split y).2)) (Φ (p + (M.split y).1) (-p' + (M.split y).2)) (Φ (p' + (M.split y).1) (-p + (M.split y).2))
        (Φ (p' + (M.split y).1) (-p' + (M.split y).2))) i j := ⟨_, rfl⟩
    have law := fun i j => law_outcome (uU φ₁) (uV φ₂) (mU φ₁) (mV φ₂) m₁ m₂ ap₁ ap₂ mΦ mD sub i j
    rw [← hZ] at law
    have fin := fun i j => toReal_outcome M (mU φ₁) (mV φ₂) mΦ p p' mW mO i j fun h => by
      have h2 := law i j
      rw [h, ENNReal.mul_top (ENNReal.inv_ne_zero.2 h1)] at h2
      refine finP φ₁ φ₂ i j ?_
      rw [hμ, hD]; exact h2
    have io : ∀ i j, IntegrableOn (o i j) (W ×ˢ O) := fun i j => by rw [hoo]; exact (fin i j).1
    have eo : ∀ i j, (μ φ₁ φ₂ (outcomeSet p p' D i j)).toReal = Z⁻¹.toReal * ∫ y in W ×ˢ O, o i j y := fun i j => by
      rw [hoo, ← (fin i j).2, ← ENNReal.toReal_mul, hμ, hD]
      exact congrArg ENNReal.toReal (law i j)
    have ae : ∀ P, ∀ᵐ x : Space3, ∀ i j, o i j (P, x) = outProb (pulses₁ M (B.at M P x) P₀ p p' (t + T₁) φ₁ P x) (pulses₂ M (B.at M P x) P₀ p p' (t + T₂) φ₂ P x)
        (fourState M t Ψ p p' P x) i j := fun P => by
      filter_upwards [hΦ.four p p' P] with x hx i j
      rw [hoo, ← hx, ← firstPulses_split, ← secondPulses_split, hU, hV]
    have it : ∀ {g : Space3 × Space3 → ℝ} {f : Space3 → Space3 → ℝ}, IntegrableOn g (W ×ˢ O) → (∀ P, ∀ᵐ x : Space3, g (P, x) = f P x) →
        ∫ P in W, ∫ x in O, f P x = ∫ y in W ×ˢ O, g y := fun {g f} hg hf => by
      rw [Measure.volume_eq_prod, setIntegral_prod _ hg]
      exact integral_congr_ae (ae_of_all _ fun P => integral_congr_ae ((ae_restrict_of_ae (hf P)).mono fun x hx => hx.symm))
    have i1 := (((io 0 0).add (io 1 1)).sub (io 0 1)).sub (io 1 0)
    have i2 := (((io 0 0).add (io 0 1)).add (io 1 0)).add (io 1 1)
    rw [it (g := fun y => o 0 0 y + o 1 1 y - o 0 1 y - o 1 0 y) i1 fun P => (ae P).mono fun x hx => by simp only [corr, hx],
      it (g := fun y => o 0 0 y + o 0 1 y + o 1 0 y + o 1 1 y) i2 fun P => (ae P).mono fun x hx => by simp only [hx]]
    have z0 : Z⁻¹.toReal ≠ 0 := (ENNReal.toReal_pos (ENNReal.inv_ne_zero.2 h1) (ENNReal.inv_ne_top.2 h0)).ne'
    have s : (trueShare Φ p p' D).toReal = Z⁻¹.toReal * ∫ y in W ×ˢ O, (o 0 0 y + o 0 1 y + o 1 0 y + o 1 1 y) := by
      rw [← sT φ₁ φ₂, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨finP _ _ _ _, finP _ _ _ _⟩)
        (ENNReal.add_ne_top.2 ⟨finP _ _ _ _, finP _ _ _ _⟩), ENNReal.toReal_add (finP _ _ _ _) (finP _ _ _ _),
        ENNReal.toReal_add (finP _ _ _ _) (finP _ _ _ _), eo, eo, eo, eo, (integral_four (io 0 0) (io 0 1) (io 1 0) (io 1 1)).1]
      ring
    have c : corr (fun i j => (μ φ₁ φ₂ (outcomeSet p p' D i j)).toReal) = Z⁻¹.toReal * ∫ y in W ×ˢ O, (o 0 0 y + o 1 1 y - o 0 1 y - o 1 0 y) := by
      rw [(integral_four (io 0 0) (io 0 1) (io 1 0) (io 1 1)).2]
      simp only [corr, eo]; ring
    rw [s, c, mul_div_mul_left _ _ z0]
  -- the numbers
  have a0 : 0 < (meanPairs ρ * (e₁ * e₂)).toReal := ENNReal.toReal_pos (mul_ne_zero hm (mul_ne_zero h₁ h₂)) (ENNReal.mul_ne_top hm1 he)
  have g0 : 0 < (e₁ * e₂).toReal := ENNReal.toReal_pos (mul_ne_zero h₁ h₂) he
  have k0 : 0 < (meanPairs ρ).toReal := ENNReal.toReal_pos hm hm1
  have finT : trueShare Φ p p' D ≠ ⊤ := by
    rw [← sT 0 0]; exact ENNReal.sum_ne_top.2 fun i _ => ENNReal.sum_ne_top.2 fun j _ => finP 0 0 i j
  rw [← hD] at hs hr
  have t0 : 0 < (trueShare Φ p p' D).toReal := ENNReal.toReal_pos hs finT
  have key := accidental_bellS (C := fun φ₁ φ₂ => (meanPairs ρ * (e₁ * e₂)).toReal * corr fun i j => (μ φ₁ φ₂ (outcomeSet p p' D i j)).toReal)
    (C' := fun φ₁ φ₂ => (meanOthers ρ * (e₁ * e₂)).toReal * corr fun i j => (((μ φ₁ φ₂).fst.prod (μ φ₁ φ₂).snd) (outcomeSet p p' D i j)).toReal)
    (T := (meanPairs ρ * (e₁ * e₂)).toReal * (trueShare Φ p p' D).toReal) (T' := (meanOthers ρ * (e₁ * e₂)).toReal * (accidentalShare Φ p p' D).toReal)
    (r := r) (by positivity) (by
      have k1 : 0 < e₁.toReal * e₂.toReal := by rwa [ENNReal.toReal_mul] at g0
      rw [hr]; simp only [ENNReal.toReal_mul]; field_simp) (by rw [hr]; positivity) (fun φ₁ φ₂ => by
      rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, ← sA φ₁ φ₂]
      exact mul_le_mul_of_nonneg_left (abs_corr_toReal_le (finA φ₁ φ₂)) ENNReal.toReal_nonneg) a₀ a₁ b₀ b₁
  simp only [mul_div_mul_left _ _ a0.ne', cP] at key
  refine key.trans (le_of_eq ?_)
  rw [trialCHSH, ← hW, ← hO, ← hA₁, ← hA₂, ← hD]
  congr 1
  funext φ₁ φ₂
  have h2 := cc φ₁ φ₂
  rw [sT, sA] at h2
  rw [← h2, hμ, hU, hV]

end PhyslibColdAtoms.Scattering
