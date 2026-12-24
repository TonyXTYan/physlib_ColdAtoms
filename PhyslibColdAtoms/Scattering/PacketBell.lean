/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Function.L2Space
import PhyslibColdAtoms.Scattering.HaloPairs

/-!
# A Bell test with wave packets instead of sharp momenta

## Overview

In `HaloPairs` each atom has one of two sharp momenta. Here every momentum has a spread. A Bragg
pulse moves an atom from `p` to `p + ħq` and leaves alone the offset `x` of its momentum from the
centre of the packet. So the two branches of the pair, "atom one in the first direction, atom two
opposite" and the same with the second direction, are two functions `u x` and `w x` of the offsets
`x` of both atoms. The detectors do not record `x`, so its values add up as probabilities. The
variable `x` can stand for anything else that nobody records: the total momentum, the time of the
collision, or the label of a mixed initial state.

## Key results

* `packetTable_splitter`, `packetCorr_splitter` : with ideal `π/2` pulses the correlation is
  `-𝒱 cos(φ_A + φ_B - α)`, where **the contrast is the overlap of the two branches**,
  `𝒱 = 2|⟨u, w⟩|/(⟨u, u⟩ + ⟨w, w⟩)`.
* `visibility_le_one`, `one_sub_le_visibility` : `1 - ∫|u - e^{iθ}w|²/(⟨u,u⟩ + ⟨w,w⟩) ≤ 𝒱 ≤ 1`.
* `packet_chsh`, `packet_violation_iff` : the CHSH value is `2√2 𝒱`, and there is a violation for
  some laser phases iff `𝒱 > 1/√2`.
* `visibility_ge_of_slices` : the same for a mixture, or for any number of total momenta together.
* `visibility_flight`, `visibility_echo`, `visibility_dephased_ge` : **a mirror pulse half way makes
  the time of flight drop out** for every packet, and what unequal times cost.
* `packetCorr_pulses` : the correlation for any pulses, also when they depend on the momentum;
  `abs_packetCorr_sub_le` : how far it can be from the ideal one; `abs_bias_pulse_le`,
  `norm_turn_pulse_sub_le` and `abs_packetCorr_detuned_le` : the bound for square Bragg pulses with
  a detuning `Δ` (Doppler shift) in terms of `Δ/Ω`.
* `corr_with_floor`, `violation_with_extra_pairs_iff`, `violation_with_loss_iff` : extra pairs and
  loss on top of the momentum spread.

## Hypotheses

A pulse couples each momentum of an atom only to one other momentum, and the momenta are read out
without error.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Bragg
open PhyslibQuantumMechanics.Rabi
open scoped ComplexConjugate

/-! ## A. One value of the offset -/

/-- How much more often than not an atom from the first momentum leaves the pulse in it. -/
noncomputable def pulseBias (U : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  Complex.normSq (U 0 0) - Complex.normSq (U 1 0)

/-- How the pulse turns the coherence of the two momenta into a difference of the outcomes. -/
noncomputable def pulseTurn (U : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  conj (U 0 0) * U 0 1 - conj (U 1 0) * U 1 1

lemma outProb_selectedPair (U V : Matrix (Fin 2) (Fin 2) ℂ) (u w : ℂ) (i j : Fin 2) :
    outProb U V (selectedPair u w) i j =
      Complex.normSq (U i 0 * V j 0 * u + U i 1 * V j 1 * w) := by
  rw [outProb]
  congr 1
  simp [Matrix.mulVec, dotProduct, selectedPair, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.kroneckerMap_apply]

lemma normSq_two (a b : ℂ) :
    Complex.normSq (a + b) = Complex.normSq a + Complex.normSq b + 2 * (conj a * b).re := by
  rw [Complex.normSq_add, ← Complex.conj_re (a * conj b)]
  simp

section Unitary

variable {U V : Matrix (Fin 2) (Fin 2) ℂ}

lemma column_facts (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    Complex.normSq (U 0 0) + Complex.normSq (U 1 0) = 1 ∧
      Complex.normSq (U 0 1) + Complex.normSq (U 1 1) = 1 ∧
      Complex.normSq (U 0 0) + Complex.normSq (U 0 1) = 1 ∧
      conj (U 0 0) * U 0 1 + conj (U 1 0) * U 1 1 = 0 := by
  have h1 := Matrix.mem_unitaryGroup_iff'.1 hU
  have h2 := Matrix.mem_unitaryGroup_iff.1 hU
  have e : ∀ i j, (star U * U) i j = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j := fun i j => by rw [h1]
  have e' : ∀ i j, (U * star U) i j = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j := fun i j => by rw [h2]
  have a := e 0 0
  have b := e 1 1
  have c := e' 0 0
  have d := e 0 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.one_apply_eq,
    RCLike.star_def] at a b c
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, RCLike.star_def] at d
  refine ⟨?_, ?_, ?_, by simpa using d⟩ <;> rw [← Complex.ofReal_inj] <;> push_cast <;>
    simp only [← Complex.mul_conj]
  · rw [← a]; ring
  · rw [← b]; ring
  · rw [← c]

/-- The outcomes of one offset add up to its weight. -/
lemma sum_outProb (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (u w : ℂ) : ∑ i, ∑ j, outProb U V (selectedPair u w) i j =
      Complex.normSq u + Complex.normSq w := by
  obtain ⟨a1, a2, -, a4⟩ := column_facts hU
  obtain ⟨b1, b2, -, -⟩ := column_facts hV
  simp only [outProb_selectedPair, normSq_two, Fin.sum_univ_two, Complex.normSq_mul]
  have h : (conj (U 0 0 * V 0 0 * u) * (U 0 1 * V 0 1 * w)).re +
      (conj (U 0 0 * V 1 0 * u) * (U 0 1 * V 1 1 * w)).re +
      ((conj (U 1 0 * V 0 0 * u) * (U 1 1 * V 0 1 * w)).re +
      (conj (U 1 0 * V 1 0 * u) * (U 1 1 * V 1 1 * w)).re) = 0 := by
    simp only [← Complex.add_re]
    rw [← Complex.zero_re]
    congr 1
    simp only [map_mul]
    linear_combination (conj u * w * (conj (V 0 0) * V 0 1 + conj (V 1 0) * V 1 1)) * a4
  linear_combination 2 * h + Complex.normSq u * (Complex.normSq (V 0 0) + Complex.normSq (V 1 0)) * a1
    + Complex.normSq u * b1 +
    Complex.normSq w * (Complex.normSq (V 0 1) + Complex.normSq (V 1 1)) * a2 + Complex.normSq w * b2

/-- The correlation of one offset, times its weight. -/
lemma corr_outProb (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (u w : ℂ) : corr (outProb U V (selectedPair u w)) =
      pulseBias U * pulseBias V * (Complex.normSq u + Complex.normSq w) +
        2 * (pulseTurn U * pulseTurn V * (conj u * w)).re := by
  obtain ⟨a1, a2, a3, -⟩ := column_facts hU
  obtain ⟨b1, b2, b3, -⟩ := column_facts hV
  have hA : Complex.normSq (U 0 1) - Complex.normSq (U 1 1) = -pulseBias U := by rw [pulseBias]; linarith
  have hB : Complex.normSq (V 0 1) - Complex.normSq (V 1 1) = -pulseBias V := by rw [pulseBias]; linarith
  simp only [corr, outProb_selectedPair, normSq_two, Complex.normSq_mul]
  have h : (conj (U 0 0 * V 0 0 * u) * (U 0 1 * V 0 1 * w)).re +
      (conj (U 1 0 * V 1 0 * u) * (U 1 1 * V 1 1 * w)).re -
      (conj (U 0 0 * V 1 0 * u) * (U 0 1 * V 1 1 * w)).re -
      (conj (U 1 0 * V 0 0 * u) * (U 1 1 * V 0 1 * w)).re = (pulseTurn U * pulseTurn V * (conj u * w)).re := by
    simp only [← Complex.add_re, ← Complex.sub_re]
    congr 1
    simp only [map_mul, pulseTurn]
    ring
  have h' : (Complex.normSq (U 0 1) - Complex.normSq (U 1 1)) *
      (Complex.normSq (V 0 1) - Complex.normSq (V 1 1)) = pulseBias U * pulseBias V := by rw [hA, hB]; ring
  rw [← h]
  simp only [pulseBias] at h' ⊢
  linear_combination Complex.normSq w * h'

/-- `|turn|² + bias² = 1`: what a pulse does not turn into a difference it leaves as a bias. -/
lemma normSq_turn_add (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    Complex.normSq (pulseTurn U) + pulseBias U ^ 2 = 1 := by
  obtain ⟨a1, a2, a3, a4⟩ := column_facts hU
  have e : pulseTurn U = 2 * (conj (U 0 0) * U 0 1) := by rw [pulseTurn]; linear_combination -a4
  rw [e, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_conj, pulseBias]
  have h2 : Complex.normSq 2 = 4 := by norm_num [Complex.normSq_apply]
  have h3 : Complex.normSq (U 0 1) = 1 - Complex.normSq (U 0 0) := by linarith
  have h4 : Complex.normSq (U 1 0) = 1 - Complex.normSq (U 0 0) := by linarith
  rw [h2, h3, h4]
  ring

lemma abs_bias_le (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) : |pulseBias U| ≤ 1 := by
  have := normSq_turn_add hU
  exact (sq_le_one_iff_abs_le_one _).1 (by nlinarith [Complex.normSq_nonneg (pulseTurn U)])

lemma norm_turn_le (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) : ‖pulseTurn U‖ ≤ 1 := by
  have := normSq_turn_add hU
  rw [Complex.normSq_eq_norm_sq] at this
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 (by nlinarith [sq_nonneg (pulseBias U)])

end Unitary

lemma conj_ph' (φ : ℝ) : conj (ph φ) = ph (-φ) := conj_ph φ

/-- An ideal `π/2` pulse has no bias. -/
@[simp] lemma bias_splitter (φ : ℝ) : pulseBias (splitter φ) = 0 := by
  simp [pulseBias, splitter, Complex.normSq_mul, normSq_ph]

/-- An ideal `π/2` pulse turns the whole coherence into a difference of the outcomes. -/
@[simp] lemma turn_splitter (φ : ℝ) : pulseTurn (splitter φ) = -(Complex.I * ph (-φ)) := by
  have h2 : ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, half_sq]; norm_num
  simp only [pulseTurn, splitter, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val', Matrix.cons_val_fin_one, map_neg, map_mul, Complex.conj_ofReal, conj_ph',
    Complex.conj_I]
  linear_combination (-(2 * Complex.I * ph (-φ))) * h2

lemma turn_splitter_mul (φA φB : ℝ) :
    pulseTurn (splitter φA) * pulseTurn (splitter φB) = -ph (-(φA + φB)) := by
  rw [turn_splitter, turn_splitter, neg_add, ph_add]
  linear_combination (ph (-φA) * ph (-φB)) * Complex.I_sq

/-! ## B. All offsets together -/

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {u w : X → ℂ}
  {U V : X → Matrix (Fin 2) (Fin 2) ℂ}

/-- The weight of the two branches, the probability to find a pair in the selected packets. -/
noncomputable def branchWeight (ν : Measure X) (u w : X → ℂ) : ℝ :=
  ∫ x, (‖u x‖ ^ 2 + ‖w x‖ ^ 2) ∂ν

/-- The overlap `⟨u, w⟩` of the two branches. -/
noncomputable def branchOverlap (ν : Measure X) (u w : X → ℂ) : ℂ := ∫ x, conj (u x) * w x ∂ν

/-- The contrast `𝒱 = 2|⟨u, w⟩|/(⟨u, u⟩ + ⟨w, w⟩)` of the two branches. -/
noncomputable def visibility (ν : Measure X) (u w : X → ℂ) : ℝ :=
  2 * ‖branchOverlap ν u w‖ / branchWeight ν u w

/-- Probability of the outcome `(i, j)` among the pairs in the selected packets, with a pulse that
may act differently on each offset. -/
noncomputable def packetTable (ν : Measure X) (U V : X → Matrix (Fin 2) (Fin 2) ℂ) (u w : X → ℂ)
    (i j : Fin 2) : ℝ :=
  (∫ x, outProb (U x) (V x) (selectedPair (u x) (w x)) i j ∂ν) / branchWeight ν u w

/-- The correlation of the outcomes. -/
noncomputable def packetCorr (ν : Measure X) (U V : X → Matrix (Fin 2) (Fin 2) ℂ) (u w : X → ℂ) :
    ℝ := corr (packetTable ν U V u w)

lemma integrable_weight (hu : MemLp u 2 ν) (hw : MemLp w 2 ν) :
    Integrable (fun x => ‖u x‖ ^ 2 + ‖w x‖ ^ 2) ν :=
  (hu.integrable_norm_pow (by norm_num)).add (hw.integrable_norm_pow (by norm_num))

lemma integrable_overlap (hu : MemLp u 2 ν) (hw : MemLp w 2 ν) :
    Integrable (fun x => conj (u x) * w x) ν := by
  refine (integrable_weight hu hw).mono'
    ((Complex.continuous_conj.comp_aestronglyMeasurable hu.aestronglyMeasurable).mul
      hw.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  rw [norm_mul, RCLike.norm_conj]
  nlinarith [sq_nonneg (‖u x‖ - ‖w x‖), sq_nonneg (‖u x‖), sq_nonneg (‖w x‖)]

lemma branchWeight_nonneg (ν : Measure X) (u w : X → ℂ) : 0 ≤ branchWeight ν u w :=
  integral_nonneg fun x => by positivity

lemma integrable_outProb (hU : ∀ x, U x ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hV : ∀ x, V x ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (mU : ∀ i j, AEStronglyMeasurable (fun x => U x i j) ν)
    (mV : ∀ i j, AEStronglyMeasurable (fun x => V x i j) ν) (hu : MemLp u 2 ν) (hw : MemLp w 2 ν)
    (i j : Fin 2) :
    Integrable (fun x => outProb (U x) (V x) (selectedPair (u x) (w x)) i j) ν := by
  refine (integrable_weight hu hw).mono' ?_ (ae_of_all _ fun x => ?_)
  · simp only [outProb_selectedPair]
    exact Complex.continuous_normSq.comp_aestronglyMeasurable
      ((((mU i 0).mul (mV j 0)).mul hu.aestronglyMeasurable).add
        (((mU i 1).mul (mV j 1)).mul hw.aestronglyMeasurable))
  · have h := sum_outProb (hU x) (hV x) (u x) (w x)
    have h0 : ∀ i j, 0 ≤ outProb (U x) (V x) (selectedPair (u x) (w x)) i j := fun i j =>
      Complex.normSq_nonneg _
    rw [Real.norm_of_nonneg (h0 i j), ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← h]
    exact (Finset.single_le_sum (f := fun j => outProb (U x) (V x) (selectedPair (u x) (w x)) i j)
      (fun j _ => h0 i j) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, outProb (U x) (V x) (selectedPair (u x) (w x)) i j)
        (fun i _ => Finset.sum_nonneg fun j _ => h0 i j) (Finset.mem_univ i))

/-- **The correlation for any pulses**, which may depend on the momentum of the atoms. -/
theorem packetCorr_pulses (hU : ∀ x, U x ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hV : ∀ x, V x ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (mU : ∀ i j, AEStronglyMeasurable (fun x => U x i j) ν)
    (mV : ∀ i j, AEStronglyMeasurable (fun x => V x i j) ν) (hu : MemLp u 2 ν)
    (hw : MemLp w 2 ν) : packetCorr ν U V u w =
      (∫ x, (pulseBias (U x) * pulseBias (V x) * (‖u x‖ ^ 2 + ‖w x‖ ^ 2) +
        2 * (pulseTurn (U x) * pulseTurn (V x) * (conj (u x) * w x)).re) ∂ν) / branchWeight ν u w := by
  have hi := integrable_outProb hU hV mU mV hu hw
  simp only [packetCorr, corr, packetTable, ← add_div, ← sub_div]
  have i1 : Integrable (fun x => outProb (U x) (V x) (selectedPair (u x) (w x)) 0 0 +
      outProb (U x) (V x) (selectedPair (u x) (w x)) 1 1) ν := (hi 0 0).add (hi 1 1)
  have i2 : Integrable (fun x => outProb (U x) (V x) (selectedPair (u x) (w x)) 0 0 +
      outProb (U x) (V x) (selectedPair (u x) (w x)) 1 1 -
      outProb (U x) (V x) (selectedPair (u x) (w x)) 0 1) ν := i1.sub (hi 0 1)
  rw [← integral_add (hi 0 0) (hi 1 1), ← integral_sub i1 (hi 0 1), ← integral_sub i2 (hi 1 0)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have := corr_outProb (hU x) (hV x) (u x) (w x)
  simp only [corr] at this
  simpa only [Complex.normSq_eq_norm_sq] using this

/-- The phase of the overlap. -/
noncomputable def branchPhase (ν : Measure X) (u w : X → ℂ) : ℝ := (branchOverlap ν u w).arg

lemma branchOverlap_eq (ν : Measure X) (u w : X → ℂ) :
    branchOverlap ν u w = ‖branchOverlap ν u w‖ * ph (branchPhase ν u w) := by
  rw [ph, branchPhase, Complex.norm_mul_exp_arg_mul_I]

/-- **The four outcomes with ideal pulses**: `(1 ∓ 𝒱 cos(φ_A + φ_B - α))/4`. -/
theorem packetTable_splitter (hu : MemLp u 2 ν) (hw : MemLp w 2 ν) (h0 : 0 < branchWeight ν u w)
    (φA φB : ℝ) (i j : Fin 2) :
    packetTable ν (fun _ => splitter φA) (fun _ => splitter φB) u w i j =
      (1 - (if i = j then 1 else -1) *
        (visibility ν u w * Real.cos (φA + φB - branchPhase ν u w))) / 4 := by
  set σ : ℝ := if i = j then 1 else -1 with hσ
  have hs : ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, half_sq]; norm_num
  have e : ∀ x, outProb (splitter φA) (splitter φB) (selectedPair (u x) (w x)) i j =
      1 / 4 * (‖u x‖ ^ 2 + ‖w x‖ ^ 2) - σ / 2 * (ph (-(φA + φB)) * (conj (u x) * w x)).re := by
    intro x
    have n1 : ∀ φ i k, Complex.normSq (splitter φ i k) = 1 / 2 := fun φ i k => by
      fin_cases i <;> fin_cases k <;>
        simp [splitter, Complex.normSq_mul, normSq_ph, -Complex.ofReal_div, Complex.normSq_ofReal,
          half_sq]
    have c1 : conj (splitter φA i 0 * splitter φB j 0) * (splitter φA i 1 * splitter φB j 1) =
        ((-(σ / 4) : ℝ) : ℂ) * ph (-(φA + φB)) := by
      have hc : ∀ φ i, conj (splitter φ i 0) * splitter φ i 1 =
          ((if i = 0 then (-1 : ℝ) else 1 : ℝ) : ℂ) * (Complex.I * ph (-φ)) * (1 / 2) := by
        intro φ i
        fin_cases i <;> simp only [splitter, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one, map_neg, map_mul,
          Complex.conj_ofReal, conj_ph', Complex.conj_I, Fin.zero_eta, Fin.mk_one, ite_true,
          Fin.isValue, one_ne_zero, ite_false, Complex.ofReal_neg, Complex.ofReal_one]
        · linear_combination (-(Complex.I * ph (-φ))) * hs
        · linear_combination (Complex.I * ph (-φ)) * hs
      have e1 : conj (splitter φA i 0 * splitter φB j 0) * (splitter φA i 1 * splitter φB j 1) =
          (conj (splitter φA i 0) * splitter φA i 1) * (conj (splitter φB j 0) * splitter φB j 1) := by
        rw [map_mul]; ring
      rw [e1, hc, hc, neg_add, ph_add, hσ]
      fin_cases i <;> fin_cases j <;> norm_num <;>
        first
          | linear_combination (ph (-φA) * ph (-φB) / 4) * Complex.I_sq
          | linear_combination (-(ph (-φA) * ph (-φB)) / 4) * Complex.I_sq
    rw [outProb_selectedPair, normSq_two, Complex.normSq_mul, Complex.normSq_mul,
      Complex.normSq_mul, Complex.normSq_mul, n1, n1, n1, n1, map_mul,
      show conj (splitter φA i 0 * splitter φB j 0) * conj (u x) *
        (splitter φA i 1 * splitter φB j 1 * w x) =
        conj (splitter φA i 0 * splitter φB j 0) * (splitter φA i 1 * splitter φB j 1) *
          (conj (u x) * w x) by ring, c1, mul_assoc ((-(σ / 4) : ℝ) : ℂ), Complex.re_ofReal_mul,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    ring
  have i1 := (integrable_weight hu hw).const_mul (1 / 4)
  have i2 := ((integrable_overlap hu hw).const_mul (ph (-(φA + φB))))
  have h3 : ∫ x, (ph (-(φA + φB)) * (conj (u x) * w x)).re ∂ν =
      ‖branchOverlap ν u w‖ * Real.cos (φA + φB - branchPhase ν u w) := by
    have := integral_re i2
    simp only [RCLike.re_eq_complex_re] at this
    rw [this, integral_const_mul]
    change (ph (-(φA + φB)) * branchOverlap ν u w).re = _
    rw [branchOverlap_eq, mul_left_comm, ← ph_add, Complex.re_ofReal_mul, ph_re, norm_mul, norm_ph,
      mul_one, Complex.norm_real, norm_norm, ← Real.cos_neg]
    congr 2
    ring
  have i2' : Integrable (fun x => (ph (-(φA + φB)) * (conj (u x) * w x)).re) ν := i2.re
  rw [packetTable]
  simp only [e]
  rw [integral_sub i1 (i2'.const_mul _), integral_const_mul, integral_const_mul, h3, visibility]
  change (1 / 4 * branchWeight ν u w - _) / _ = _
  field_simp
  ring

/-- **The correlation with ideal pulses** is a fringe with the contrast `𝒱`. -/
theorem packetCorr_splitter (hu : MemLp u 2 ν) (hw : MemLp w 2 ν) (h0 : 0 < branchWeight ν u w)
    (φA φB : ℝ) : packetCorr ν (fun _ => splitter φA) (fun _ => splitter φB) u w =
      visibility ν u w * -Real.cos (φA + φB - branchPhase ν u w) := by
  simp only [packetCorr, corr, packetTable_splitter hu hw h0]
  norm_num
  ring

/-! ## C. The contrast -/

lemma visibility_nonneg (ν : Measure X) (u w : X → ℂ) : 0 ≤ visibility ν u w :=
  div_nonneg (by positivity) (branchWeight_nonneg _ _ _)

/-- The contrast is at most one. -/
theorem visibility_le_one (hu : MemLp u 2 ν) (hw : MemLp w 2 ν) : visibility ν u w ≤ 1 := by
  refine div_le_one_of_le₀ ?_ (branchWeight_nonneg _ _ _)
  have h1 : ‖branchOverlap ν u w‖ ≤ ∫ x, 1 / 2 * (‖u x‖ ^ 2 + ‖w x‖ ^ 2) ∂ν :=
    norm_integral_le_of_norm_le ((integrable_weight hu hw).const_mul _) (ae_of_all _ fun x => by
      rw [norm_mul, RCLike.norm_conj]
      nlinarith [sq_nonneg (‖u x‖ - ‖w x‖)])
  rw [integral_const_mul] at h1
  change _ ≤ 1 / 2 * branchWeight ν u w at h1
  linarith

lemma integral_normSq_sub (hu : MemLp u 2 ν) (hw : MemLp w 2 ν) (θ : ℝ) :
    ∫ x, ‖u x - ph θ * w x‖ ^ 2 ∂ν =
      branchWeight ν u w - 2 * (ph θ * branchOverlap ν u w).re := by
  have e : ∀ x, ‖u x - ph θ * w x‖ ^ 2 =
      (‖u x‖ ^ 2 + ‖w x‖ ^ 2) - 2 * (ph θ * (conj (u x) * w x)).re := fun x => by
    rw [← Complex.normSq_eq_norm_sq, sub_eq_add_neg, normSq_two, Complex.normSq_neg,
      Complex.normSq_mul, normSq_ph, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      show conj (u x) * -(ph θ * w x) = -(ph θ * (conj (u x) * w x)) by ring, Complex.neg_re]
    ring
  have i2 := (integrable_overlap hu hw).const_mul (ph θ)
  have i2' : Integrable (fun x => (ph θ * (conj (u x) * w x)).re) ν := i2.re
  have h3 := integral_re i2
  simp only [RCLike.re_eq_complex_re] at h3
  simp only [e]
  rw [integral_sub (integrable_weight hu hw) (i2'.const_mul 2), integral_const_mul, h3,
    integral_const_mul]
  rfl

/-- **How little contrast a mismatch of the branches costs**: up to a phase `e^{iθ}`, which only
shifts the fringe, the loss is at most their squared distance over their weight. -/
theorem one_sub_le_visibility (hu : MemLp u 2 ν) (hw : MemLp w 2 ν) (h0 : 0 < branchWeight ν u w)
    (θ : ℝ) :
    1 - (∫ x, ‖u x - ph θ * w x‖ ^ 2 ∂ν) / branchWeight ν u w ≤ visibility ν u w := by
  have h1 : (ph θ * branchOverlap ν u w).re ≤ ‖branchOverlap ν u w‖ := by
    refine (Complex.re_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul, norm_ph, one_mul]
  rw [integral_normSq_sub hu hw, visibility, one_sub_div h0.ne']
  gcongr
  linarith

/-- Two equal branches have full contrast. -/
theorem visibility_eq_one_of_ae_eq (hu : MemLp u 2 ν) (h : w =ᵐ[ν] u)
    (h0 : 0 < branchWeight ν u w) : visibility ν u w = 1 := by
  have hw : MemLp w 2 ν := (memLp_congr_ae h).2 hu
  refine le_antisymm (visibility_le_one hu hw) ?_
  have h1 := one_sub_le_visibility hu hw h0 0
  have h2 : ∫ x, ‖u x - ph 0 * w x‖ ^ 2 ∂ν = 0 := by
    rw [integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x => by positivity) ?_]
    · filter_upwards [h] with x hx
      simp [hx]
    · have := ((hu.sub (hw.const_mul (ph 0))).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0))
      simpa using this
  rwa [h2, zero_div, sub_zero] at h1

/-- **The CHSH value with wave packets** is `2√2 𝒱`. -/
theorem packet_chsh (hu : MemLp u 2 ν) (hw : MemLp w 2 ν) (h0 : 0 < branchWeight ν u w) :
    bellS (fun φA φB => packetCorr ν (fun _ => splitter φA) (fun _ => splitter φB) u w)
      (branchPhase ν u w) (branchPhase ν u w + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) =
      2 * Real.sqrt 2 * visibility ν u w := by
  simp only [packetCorr_splitter hu hw h0]
  have h1 := bellS_affine (visibility ν u w) 0 (branchPhase ν u w) (branchPhase ν u w)
    (branchPhase ν u w + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4)
  simp only [add_zero, mul_zero] at h1
  rw [h1, bellS_cos_max]
  ring

/-- **Wave packets violate the CHSH inequality** for some laser phases iff `𝒱 > 1/√2`. -/
theorem packet_violation_iff (hu : MemLp u 2 ν) (hw : MemLp w 2 ν)
    (h0 : 0 < branchWeight ν u w) :
    (∃ a₀ a₁ b₀ b₁, 2 < |bellS (fun φA φB =>
      packetCorr ν (fun _ => splitter φA) (fun _ => splitter φB) u w) a₀ a₁ b₀ b₁|) ↔
      1 / Real.sqrt 2 < visibility ν u w := by
  simp only [packetCorr_splitter hu hw h0]
  exact exists_violation_iff (visibility_nonneg _ _ _) _

/-- **Mixtures and other labels.** If the branches differ by at most the fraction `ε` of their
weight for each value `l` of a label, then the contrast of all of them together is at least `1 - ε`.
The label can be the total momentum, or a random initial state. -/
theorem visibility_ge_of_slices {Λ : Type*} [MeasurableSpace Λ] {ρ : Measure Λ} [SFinite ρ]
    [SFinite ν] {u w : Λ × X → ℂ} (hu : MemLp u 2 (ρ.prod ν)) (hw : MemLp w 2 (ρ.prod ν))
    (h0 : 0 < branchWeight (ρ.prod ν) u w) {ε : ℝ}
    (h : ∀ᵐ l ∂ρ, ∫ x, ‖u (l, x) - w (l, x)‖ ^ 2 ∂ν ≤
      ε * branchWeight ν (fun x => u (l, x)) fun x => w (l, x)) :
    1 - ε ≤ visibility (ρ.prod ν) u w := by
  have h1 := one_sub_le_visibility hu hw h0 0
  simp only [ph_zero, one_mul] at h1
  refine le_trans ?_ h1
  have i1 : Integrable (fun y => ‖u y - w y‖ ^ 2) (ρ.prod ν) :=
    (hu.sub hw).integrable_norm_pow (by norm_num)
  have i2 := integrable_weight hu hw
  rw [sub_le_sub_iff_left, div_le_iff₀ h0, branchWeight, integral_prod _ i1, integral_prod _ i2,
    ← integral_const_mul]
  exact integral_mono_ae i1.integral_prod_left (i2.integral_prod_left.const_mul ε) h

/-! ### Free flight between the collision and the pulses -/

/-- A phase that both branches share does not matter. -/
lemma visibility_common_phase (ν : Measure X) (u w : X → ℂ) (θ θ' : X → ℝ) :
    visibility ν (fun x => ph (θ x) * u x) (fun x => ph (θ' x) * w x) =
      visibility ν u fun x => ph (θ' x - θ x) * w x := by
  have h1 : branchOverlap ν (fun x => ph (θ x) * u x) (fun x => ph (θ' x) * w x) =
      branchOverlap ν u fun x => ph (θ' x - θ x) * w x := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [map_mul, conj_ph', sub_eq_add_neg, ph_add]
    ring
  have h2 : branchWeight ν (fun x => ph (θ x) * u x) (fun x => ph (θ' x) * w x) =
      branchWeight ν u fun x => ph (θ' x - θ x) * w x := by
    simp only [branchWeight, norm_mul, norm_ph, one_mul]
  rw [visibility, visibility, h1, h2]

/-- **A mirror pulse in the middle removes the phase of the flight.** The atoms fly for the time
`T₁` with the frequencies `ω x` in the first branch and `ω' x` in the second, a mirror pulse
exchanges the momenta, and they fly for the time `T₂`. For every packet only the difference
`T₂ - T₁` is left. -/
theorem visibility_flight (ν : Measure X) (u w : X → ℂ) (ω ω' : X → ℝ) (T₁ T₂ : ℝ) :
    visibility ν (fun x => ph (-(ω x * T₁ + ω' x * T₂)) * u x)
        (fun x => ph (-(ω' x * T₁ + ω x * T₂)) * w x) =
      visibility ν u fun x => ph ((T₂ - T₁) * (ω' x - ω x)) * w x := by
  refine (visibility_common_phase ν u w (fun x => -(ω x * T₁ + ω' x * T₂))
    fun x => -(ω' x * T₁ + ω x * T₂)).trans (congrArg (visibility ν u) (funext fun x => ?_))
  have e : -(ω' x * T₁ + ω x * T₂) - -(ω x * T₁ + ω' x * T₂) = (T₂ - T₁) * (ω' x - ω x) := by ring
  simp only [e]

/-- With equal times the flight costs no contrast at all. -/
theorem visibility_echo (ν : Measure X) (u w : X → ℂ) (ω ω' : X → ℝ) (T : ℝ) :
    visibility ν (fun x => ph (-(ω x * T + ω' x * T)) * u x)
        (fun x => ph (-(ω' x * T + ω x * T)) * w x) = visibility ν u w := by
  refine (visibility_flight ν u w ω ω' T T).trans (congrArg (visibility ν u) (funext fun x => ?_))
  rw [sub_self, zero_mul, ph_zero, one_mul]

/-- A phase between the branches of at most `η` costs at most the contrast `η`. -/
theorem visibility_dephased_ge (hu : MemLp u 2 ν) (hw : MemLp w 2 ν) {θ : X → ℝ}
    (mθ : Measurable θ) {η : ℝ} (hη : 0 ≤ η) (hθ : ∀ x, |θ x| ≤ η) :
    visibility ν u w - η ≤ visibility ν u fun x => ph (θ x) * w x := by
  have mp : Measurable fun x => ph (θ x) := by unfold ph; fun_prop
  have hw' : MemLp (fun x => ph (θ x) * w x) 2 ν :=
    hw.of_le (mp.aestronglyMeasurable.mul hw.aestronglyMeasurable) (ae_of_all _ fun x => by
      rw [norm_mul, norm_ph, one_mul])
  have eN : branchWeight ν u (fun x => ph (θ x) * w x) = branchWeight ν u w := by
    simp only [branchWeight, norm_mul, norm_ph, one_mul]
  have h1 : ‖branchOverlap ν u w - branchOverlap ν u fun x => ph (θ x) * w x‖ ≤
      η / 2 * branchWeight ν u w := by
    rw [branchOverlap, branchOverlap,
      ← integral_sub (integrable_overlap hu hw) (integrable_overlap hu hw'), branchWeight,
      ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((integrable_weight hu hw).const_mul _)
      (ae_of_all _ fun x => ?_)
    have e : conj (u x) * w x - conj (u x) * (ph (θ x) * w x) =
        -(ph (θ x) - 1) * (conj (u x) * w x) := by ring
    have h2 : ‖ph (θ x) - 1‖ ≤ η := by
      have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ x)
      rw [mul_comm] at this
      exact this.trans (hθ x)
    rw [e, norm_mul, norm_neg, norm_mul, RCLike.norm_conj]
    have h3 : ‖u x‖ * ‖w x‖ ≤ 1 / 2 * (‖u x‖ ^ 2 + ‖w x‖ ^ 2) := by
      nlinarith [sq_nonneg (‖u x‖ - ‖w x‖)]
    calc _ ≤ η * (1 / 2 * (‖u x‖ ^ 2 + ‖w x‖ ^ 2)) := by gcongr
      _ = _ := by ring
  rcases (branchWeight_nonneg ν u w).eq_or_lt with h0 | h0
  · rw [visibility, visibility, eN, ← h0, div_zero, div_zero]; linarith
  · have h2 := (norm_sub_norm_le _ _).trans h1
    rw [visibility, visibility, eN, sub_le_iff_le_add, div_add' _ _ _ h0.ne']
    gcongr
    linarith

/-! ## D. Pulses that are not ideal -/

/-- **The correlation moves by at most the error of the pulses.** Suppose that for every offset the
product of the biases is at most `ζ` and that the product of the turns differs from the ideal one by
at most `δ`. Then the correlation differs from the one with ideal pulses by at most `ζ + δ`. -/
theorem abs_packetCorr_sub_le (hU : ∀ x, U x ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hV : ∀ x, V x ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (mU : ∀ i j, AEStronglyMeasurable (fun x => U x i j) ν)
    (mV : ∀ i j, AEStronglyMeasurable (fun x => V x i j) ν) (hu : MemLp u 2 ν)
    (hw : MemLp w 2 ν) (h0 : 0 < branchWeight ν u w) {φA φB ζ δ : ℝ}
    (hζ : ∀ x, |pulseBias (U x) * pulseBias (V x)| ≤ ζ)
    (hδ : ∀ x, ‖pulseTurn (U x) * pulseTurn (V x) - pulseTurn (splitter φA) * pulseTurn (splitter φB)‖ ≤ δ) :
    |packetCorr ν U V u w - packetCorr ν (fun _ => splitter φA) (fun _ => splitter φB) u w| ≤
      ζ + δ := by
  have hi := integrable_outProb hU hV mU mV hu hw
  have hs : ∀ φ : ℝ, ∀ _x : X, splitter φ ∈ Matrix.unitaryGroup (Fin 2) ℂ := fun φ _ =>
    splitter_mem_unitaryGroup φ
  have ms : ∀ φ i j, AEStronglyMeasurable (fun _ : X => splitter φ i j) ν := fun φ i j =>
    aestronglyMeasurable_const
  have int : ∀ {U V : X → Matrix (Fin 2) (Fin 2) ℂ}, (∀ x, U x ∈ Matrix.unitaryGroup (Fin 2) ℂ) →
      (∀ x, V x ∈ Matrix.unitaryGroup (Fin 2) ℂ) →
      (∀ i j, Integrable (fun x => outProb (U x) (V x) (selectedPair (u x) (w x)) i j) ν) →
      Integrable (fun x => pulseBias (U x) * pulseBias (V x) * (‖u x‖ ^ 2 + ‖w x‖ ^ 2) +
        2 * (pulseTurn (U x) * pulseTurn (V x) * (conj (u x) * w x)).re) ν := fun {U V} hU hV hi => by
    refine ((((hi 0 0).add (hi 1 1)).sub (hi 0 1)).sub (hi 1 0)).congr (ae_of_all _ fun x => ?_)
    have := corr_outProb (hU x) (hV x) (u x) (w x)
    simp only [corr, Complex.normSq_eq_norm_sq] at this
    exact this
  rw [packetCorr_pulses hU hV mU mV hu hw,
    packetCorr_pulses (hs φA) (hs φB) (ms φA) (ms φB) hu hw, ← sub_div,
    ← integral_sub (int hU hV hi) (int (hs φA) (hs φB)
      (integrable_outProb (hs φA) (hs φB) (ms φA) (ms φB) hu hw)), abs_div,
    abs_of_pos h0, div_le_iff₀ h0, ← Real.norm_eq_abs, branchWeight, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((integrable_weight hu hw).const_mul _) (ae_of_all _ fun x => ?_)
  set N := ‖u x‖ ^ 2 + ‖w x‖ ^ 2 with hN
  have hN0 : 0 ≤ N := by positivity
  have e : pulseBias (U x) * pulseBias (V x) * N + 2 * (pulseTurn (U x) * pulseTurn (V x) * (conj (u x) * w x)).re -
      (pulseBias (splitter φA) * pulseBias (splitter φB) * N +
        2 * (pulseTurn (splitter φA) * pulseTurn (splitter φB) * (conj (u x) * w x)).re) =
      pulseBias (U x) * pulseBias (V x) * N + 2 * ((pulseTurn (U x) * pulseTurn (V x) -
        pulseTurn (splitter φA) * pulseTurn (splitter φB)) * (conj (u x) * w x)).re := by
    rw [sub_mul, Complex.sub_re, bias_splitter]; ring
  rw [e, Real.norm_eq_abs]
  refine (abs_add_le _ _).trans ?_
  rw [add_mul, abs_mul _ N, abs_of_nonneg hN0]
  refine add_le_add (mul_le_mul_of_nonneg_right (hζ x) hN0) ?_
  rw [abs_mul, abs_two]
  have h1 := (Complex.abs_re_le_norm ((pulseTurn (U x) * pulseTurn (V x) -
        pulseTurn (splitter φA) * pulseTurn (splitter φB)) * (conj (u x) * w x)))
  rw [norm_mul, norm_mul, RCLike.norm_conj] at h1
  have h2 : 2 * (‖u x‖ * ‖w x‖) ≤ N := by nlinarith [sq_nonneg (‖u x‖ - ‖w x‖)]
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hδ x)
  calc _ ≤ 2 * (‖pulseTurn (U x) * pulseTurn (V x) - pulseTurn (splitter φA) * pulseTurn (splitter φB)‖ *
        (‖u x‖ * ‖w x‖)) := by linarith
    _ ≤ 2 * (δ * (‖u x‖ * ‖w x‖)) := by have := hδ x; gcongr
    _ = δ * (2 * (‖u x‖ * ‖w x‖)) := by ring
    _ ≤ δ * N := mul_le_mul_of_nonneg_left h2 hδ0

/-- `bellS` changes by at most four times the largest change of the correlation. -/
lemma abs_bellS_sub_le {E E' : ℝ → ℝ → ℝ} {η : ℝ} (h : ∀ a b, |E a b - E' a b| ≤ η)
    (a₀ a₁ b₀ b₁ : ℝ) : |bellS E a₀ a₁ b₀ b₁ - bellS E' a₀ a₁ b₀ b₁| ≤ 4 * η := by
  have h1 := abs_le.1 (h a₀ b₀)
  have h2 := abs_le.1 (h a₀ b₁)
  have h3 := abs_le.1 (h a₁ b₀)
  have h4 := abs_le.1 (h a₁ b₁)
  rw [bellS, bellS, abs_le]
  constructor <;> linarith

section Detuned

variable {Ω Δ φ t : ℝ}

/-- `W - Ω ≤ Δ²/2Ω` for `W = √(Ω² + Δ²)`. -/
lemma rabiFreq_bounds (hΩ : 0 < Ω) (Δ : ℝ) :
    Ω ≤ rabiFreq Ω Δ ∧ rabiFreq Ω Δ ≤ Ω + Δ ^ 2 / (2 * Ω) := by
  have h1 := rabiFreq_sq Ω Δ
  have h2 : 0 ≤ rabiFreq Ω Δ := Real.sqrt_nonneg _
  constructor
  · exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg Δ])
  · refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [h1]
    have : (Ω + Δ ^ 2 / (2 * Ω)) ^ 2 = Ω ^ 2 + Δ ^ 2 + (Δ ^ 2 / (2 * Ω)) ^ 2 := by
      field_simp; ring
    rw [this]
    nlinarith [sq_nonneg (Δ ^ 2 / (2 * Ω))]

/-- The bias of a square pulse. -/
lemma bias_pulse (hΩ : 0 < Ω) (Δ φ t : ℝ) : pulseBias (pulse Ω Δ φ t) =
    Real.cos (rabiFreq Ω Δ * t) + 2 * (Δ / rabiFreq Ω Δ) ^ 2 *
      Real.sin (rabiFreq Ω Δ * t / 2) ^ 2 := by
  have hW : Ω ^ 2 + Δ ^ 2 ≠ 0 := by positivity
  have hr : (Ω / rabiFreq Ω Δ) ^ 2 + (Δ / rabiFreq Ω Δ) ^ 2 = 1 := by exact_mod_cast ratio_sq hW
  have e : Real.cos (rabiFreq Ω Δ * t) = 1 - 2 * Real.sin (rabiFreq Ω Δ * t / 2) ^ 2 := by
    have := Real.cos_two_mul' (rabiFreq Ω Δ * t / 2)
    rw [show 2 * (rabiFreq Ω Δ * t / 2) = rabiFreq Ω Δ * t by ring] at this
    rw [this, Real.cos_sq']; ring
  have h1 : Complex.normSq (pulse Ω Δ φ t 1 0) =
      (Ω / rabiFreq Ω Δ) ^ 2 * Real.sin (rabiFreq Ω Δ * t / 2) ^ 2 := by
    simp only [pulse, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val', Matrix.cons_val_fin_one, ps, Complex.normSq_neg, Complex.normSq_mul,
      Complex.normSq_I, normSq_ph, Complex.normSq_ofReal]
    ring
  have h2 := (column_facts (pulse_mem_unitaryGroup φ t hW)).1
  rw [pulseBias, e]
  have h3 : Complex.normSq (pulse Ω Δ φ t 0 0) = 1 - Complex.normSq (pulse Ω Δ φ t 1 0) := by
    linarith
  rw [h3, h1]
  linear_combination -2 * Real.sin (rabiFreq Ω Δ * t / 2) ^ 2 * hr

/-- The turn of a square pulse. The second term is a shift of the laser phase by the detuning. -/
lemma turn_pulse (Ω Δ φ t : ℝ) : pulseTurn (pulse Ω Δ φ t) =
    pulseTurn (splitter φ) * (((Ω / rabiFreq Ω Δ * Real.sin (rabiFreq Ω Δ * t) : ℝ) : ℂ) +
      ((2 * (Ω / rabiFreq Ω Δ) * (Δ / rabiFreq Ω Δ) * Real.sin (rabiFreq Ω Δ * t / 2) ^ 2 : ℝ) : ℂ) *
        Complex.I) := by
  have e : Real.sin (rabiFreq Ω Δ * t) =
      2 * Real.sin (rabiFreq Ω Δ * t / 2) * Real.cos (rabiFreq Ω Δ * t / 2) := by
    rw [← Real.sin_two_mul]; congr 1; ring
  rw [e, turn_splitter]
  simp only [pulseTurn, pulse, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val', Matrix.cons_val_fin_one, pc, ps, map_neg, map_mul, map_sub, Complex.conj_I,
    Complex.conj_ofReal, conj_ph']
  push_cast
  ring

/-- **A detuned `π/2` pulse has a small bias**, of second order in `Δ/Ω`. -/
theorem abs_bias_pulse_le (hΩ : 0 < Ω) (ht : Ω * t = Real.pi / 2) (Δ φ : ℝ) :
    |pulseBias (pulse Ω Δ φ t)| ≤ 3 * (Δ / Ω) ^ 2 := by
  obtain ⟨h1, h2⟩ := rabiFreq_bounds hΩ Δ
  have hW : 0 < rabiFreq Ω Δ := hΩ.trans_le h1
  have ht0 : 0 < t := by by_contra h; nlinarith [Real.pi_pos]
  rw [bias_pulse hΩ]
  have a1 : |Real.cos (rabiFreq Ω Δ * t)| ≤ (Δ / Ω) ^ 2 := by
    have h3 := Real.abs_cos_sub_cos_le (rabiFreq Ω Δ * t) (Real.pi / 2)
    rw [Real.cos_pi_div_two, sub_zero] at h3
    refine h3.trans ?_
    rw [← ht, ← sub_mul, abs_of_nonneg (mul_nonneg (by linarith) ht0.le)]
    calc (rabiFreq Ω Δ - Ω) * t ≤ Δ ^ 2 / (2 * Ω) * t := by gcongr; linarith
      _ = (Δ / Ω) ^ 2 / 2 * (Ω * t) := by field_simp
      _ ≤ (Δ / Ω) ^ 2 / 2 * 2 := by rw [ht]; gcongr; linarith [Real.pi_le_four]
      _ = _ := by ring
  have a2 : (Δ / rabiFreq Ω Δ) ^ 2 ≤ (Δ / Ω) ^ 2 := by
    rw [div_pow, div_pow]; gcongr
  have a3 := Real.sin_sq_le_one (rabiFreq Ω Δ * t / 2)
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ 2 * (Δ / rabiFreq Ω Δ) ^ 2 *
    Real.sin (rabiFreq Ω Δ * t / 2) ^ 2)]
  have a4 : (Δ / rabiFreq Ω Δ) ^ 2 * Real.sin (rabiFreq Ω Δ * t / 2) ^ 2 ≤ (Δ / Ω) ^ 2 * 1 :=
    mul_le_mul a2 a3 (sq_nonneg _) (sq_nonneg _)
  linarith

/-- **A detuned `π/2` pulse turns the coherence almost like the ideal one**: the difference is of
first order in `Δ/Ω`. -/
theorem norm_turn_pulse_sub_le (hΩ : 0 < Ω) (ht : Ω * t = Real.pi / 2) (Δ φ : ℝ) :
    ‖pulseTurn (pulse Ω Δ φ t) - pulseTurn (splitter φ)‖ ≤ 2 * |Δ / Ω| + 2 * (Δ / Ω) ^ 2 := by
  obtain ⟨h1, h2⟩ := rabiFreq_bounds hΩ Δ
  set W := rabiFreq Ω Δ with hWdef
  have hW : 0 < W := hΩ.trans_le h1
  have ht0 : 0 < t := by by_contra h; nlinarith [Real.pi_pos]
  have n1 : ‖pulseTurn (splitter φ)‖ = 1 := by
    rw [turn_splitter, norm_neg, norm_mul, Complex.norm_I, norm_ph, one_mul]
  have hx : W - Ω ≤ Δ ^ 2 / (2 * Ω) := by linarith
  have b1 : 1 - Ω / W ≤ (Δ / Ω) ^ 2 / 2 := by
    have : 1 - Ω / W = (W - Ω) / W := by field_simp
    rw [this]
    calc (W - Ω) / W ≤ (W - Ω) / Ω := div_le_div_of_nonneg_left (by linarith) hΩ h1
      _ ≤ Δ ^ 2 / (2 * Ω) / Ω := by gcongr
      _ = _ := by field_simp
  have b0 : Ω / W ≤ 1 := (div_le_one hW).2 h1
  have b0' : 0 ≤ Ω / W := by positivity
  have b2 : |Real.sin (W * t) - 1| ≤ (Δ / Ω) ^ 2 := by
    have h3 := Real.abs_sin_sub_sin_le (W * t) (Real.pi / 2)
    rw [Real.sin_pi_div_two] at h3
    refine h3.trans ?_
    rw [← ht, ← sub_mul, abs_of_nonneg (mul_nonneg (by linarith) ht0.le)]
    calc (W - Ω) * t ≤ Δ ^ 2 / (2 * Ω) * t := by gcongr
      _ = (Δ / Ω) ^ 2 / 2 * (Ω * t) := by field_simp
      _ ≤ (Δ / Ω) ^ 2 / 2 * 2 := by rw [ht]; gcongr; linarith [Real.pi_le_four]
      _ = _ := by ring
  have c1 : |Ω / W * Real.sin (W * t) - 1| ≤ 2 * (Δ / Ω) ^ 2 := by
    have e : Ω / W * Real.sin (W * t) - 1 = Ω / W * (Real.sin (W * t) - 1) - (1 - Ω / W) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg b0', abs_of_nonneg (by linarith : 0 ≤ 1 - Ω / W)]
    have := mul_le_mul b0 b2 (abs_nonneg _) zero_le_one
    nlinarith [sq_nonneg (Δ / Ω)]
  have c2 : |2 * (Ω / W) * (Δ / W) * Real.sin (W * t / 2) ^ 2| ≤ 2 * |Δ / Ω| := by
    rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg b0',
      abs_of_nonneg (sq_nonneg (Real.sin (W * t / 2)))]
    have d1 : |Δ / W| ≤ |Δ / Ω| := by
      rw [abs_div, abs_div, abs_of_pos hW, abs_of_pos hΩ]; gcongr
    calc 2 * (Ω / W) * |Δ / W| * Real.sin (W * t / 2) ^ 2
        ≤ 2 * 1 * |Δ / Ω| * 1 := by
          have := Real.sin_sq_le_one (W * t / 2)
          gcongr
      _ = _ := by ring
  rw [turn_pulse, ← hWdef]
  rw [show ∀ a b : ℂ, a * b - a = a * (b - 1) from fun a b => by ring, norm_mul, n1, one_mul]
  have e2 : ∀ a b : ℝ, ((a : ℂ) + (b : ℂ) * Complex.I - 1) = ((a - 1 : ℝ) : ℂ) + (b : ℂ) * Complex.I :=
    fun a b => by push_cast; ring
  rw [e2]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
  linarith

/-- **The Doppler shift in a Bell test with wave packets.** Square `π/2` pulses with the Rabi
frequencies `ΩA`, `ΩB` act on atoms whose detunings `ΔA x`, `ΔB x` depend on the momentum, with
`|ΔA| ≤ rA ΩA` and `|ΔB| ≤ rB ΩB`. The correlation differs from the one with ideal pulses by at most
`2(rA + rB) + 2(rA² + rB²) + 9rA²rB²`. -/
theorem abs_packetCorr_detuned_le (hu : MemLp u 2 ν) (hw : MemLp w 2 ν)
    (h0 : 0 < branchWeight ν u w) {ΩA ΩB tA tB rA rB : ℝ} (hA : 0 < ΩA) (hB : 0 < ΩB)
    (hAt : ΩA * tA = Real.pi / 2) (hBt : ΩB * tB = Real.pi / 2) {ΔA ΔB : X → ℝ}
    (mA : Measurable ΔA) (mB : Measurable ΔB) (dA : ∀ x, |ΔA x| ≤ rA * ΩA)
    (dB : ∀ x, |ΔB x| ≤ rB * ΩB) (φA φB : ℝ) :
    |packetCorr ν (fun x => pulse ΩA (ΔA x) φA tA) (fun x => pulse ΩB (ΔB x) φB tB) u w -
        packetCorr ν (fun _ => splitter φA) (fun _ => splitter φB) u w| ≤
      2 * (rA + rB) + 2 * (rA ^ 2 + rB ^ 2) + 9 * (rA ^ 2 * rB ^ 2) := by
  have uni : ∀ {Ω : ℝ}, 0 < Ω → ∀ Δ φ t, pulse Ω Δ φ t ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    fun hΩ Δ φ t => pulse_mem_unitaryGroup φ t (by positivity)
  have mes : ∀ {Δ : X → ℝ}, Measurable Δ → ∀ Ω φ t i j,
      AEStronglyMeasurable (fun x => pulse Ω (Δ x) φ t i j) ν := fun {Δ} hΔ Ω φ t i j => by
    refine Measurable.aestronglyMeasurable ?_
    fin_cases i <;> fin_cases j <;> simp only [pulse, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one, pc, ps, rabiFreq,
      Fin.zero_eta, Fin.mk_one] <;> fun_prop
  have ratio : ∀ {Ω r Δ : ℝ}, 0 < Ω → |Δ| ≤ r * Ω → |Δ / Ω| ≤ r := fun hΩ h => by
    rw [abs_div, abs_of_pos hΩ, div_le_iff₀ hΩ]; exact h
  have rsq : ∀ {Ω r Δ : ℝ}, 0 < Ω → |Δ| ≤ r * Ω → (Δ / Ω) ^ 2 ≤ r ^ 2 := fun hΩ h => by
    rw [← sq_abs]; have := ratio hΩ h; gcongr
  refine (abs_packetCorr_sub_le (ζ := 9 * (rA ^ 2 * rB ^ 2))
    (δ := 2 * (rA + rB) + 2 * (rA ^ 2 + rB ^ 2)) (fun x => uni hA _ _ _) (fun x => uni hB _ _ _)
    (mes mA _ _ _) (mes mB _ _ _) hu hw h0 (fun x => ?_) fun x => ?_).trans (le_of_eq (by ring))
  · rw [abs_mul]
    have h1 := (abs_bias_pulse_le hA hAt (ΔA x) φA).trans
      (mul_le_mul_of_nonneg_left (rsq hA (dA x)) (by norm_num))
    have h2 := (abs_bias_pulse_le hB hBt (ΔB x) φB).trans
      (mul_le_mul_of_nonneg_left (rsq hB (dB x)) (by norm_num))
    calc _ ≤ 3 * rA ^ 2 * (3 * rB ^ 2) := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  · set a := pulseTurn (pulse ΩA (ΔA x) φA tA)
    set b := pulseTurn (pulse ΩB (ΔB x) φB tB)
    have h1 : ‖a - pulseTurn (splitter φA)‖ ≤ 2 * rA + 2 * rA ^ 2 :=
      (norm_turn_pulse_sub_le hA hAt (ΔA x) φA).trans
        (add_le_add (mul_le_mul_of_nonneg_left (ratio hA (dA x)) two_pos.le)
          (mul_le_mul_of_nonneg_left (rsq hA (dA x)) two_pos.le))
    have h2 : ‖b - pulseTurn (splitter φB)‖ ≤ 2 * rB + 2 * rB ^ 2 :=
      (norm_turn_pulse_sub_le hB hBt (ΔB x) φB).trans
        (add_le_add (mul_le_mul_of_nonneg_left (ratio hB (dB x)) two_pos.le)
          (mul_le_mul_of_nonneg_left (rsq hB (dB x)) two_pos.le))
    have n1 : ‖pulseTurn (splitter φA)‖ ≤ 1 := norm_turn_le (splitter_mem_unitaryGroup φA)
    have n2 : ‖b‖ ≤ 1 := norm_turn_le (uni hB _ _ _)
    have e : a * b - pulseTurn (splitter φA) * pulseTurn (splitter φB) =
        (a - pulseTurn (splitter φA)) * b + pulseTurn (splitter φA) * (b - pulseTurn (splitter φB)) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have k1 := mul_le_mul h1 n2 (norm_nonneg _) ((norm_nonneg _).trans h1)
    have k2 := mul_le_mul n1 h2 (norm_nonneg _) zero_le_one
    linarith

/-- The detuning that a momentum offset `ħx` along the pulse causes: the kinetic energies of the two
coupled momenta differ by `ħ²q·x/m` more than for the centre of the packet. -/
theorem doppler_detuning {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ħ : ℝ}
    (m : ℝ) (p q x : F) :
    (ħ ^ 2 * ‖p + q + x‖ ^ 2 / (2 * m) - ħ ^ 2 * ‖p + x‖ ^ 2 / (2 * m)) -
      (ħ ^ 2 * ‖p + q‖ ^ 2 / (2 * m) - ħ ^ 2 * ‖p‖ ^ 2 / (2 * m)) = ħ ^ 2 * inner ℝ q x / m := by
  rw [norm_add_sq_real (p + q), norm_add_sq_real p x, inner_add_left]
  by_cases hm : m = 0
  · simp [hm]
  · field_simp
    ring

end Detuned

/-! ## E. Extra pairs and loss -/

/-- The normalised correlation of outcomes that come with a flat floor: with the weight `s` from one
pair, with the weight `f` for each of the four outcomes from atoms of different pairs. -/
theorem corr_with_floor {P : Fin 2 → Fin 2 → ℝ} (hP : ∑ i, ∑ j, P i j = 1) (s f : ℝ) :
    corr (fun i j => s * P i j + f) / ∑ i, ∑ j, (s * P i j + f) = s / (s + 4 * f) * corr P := by
  have h1 : ∑ i, ∑ j, (s * P i j + f) = s + 4 * f := by
    simp only [Fin.sum_univ_two] at hP ⊢
    linear_combination s * hP
  rw [h1]
  simp only [corr]
  ring

/-- The four outcomes add up to one. -/
lemma sum_packetTable (hu : MemLp u 2 ν) (hw : MemLp w 2 ν) (h0 : 0 < branchWeight ν u w)
    (φA φB : ℝ) :
    ∑ i, ∑ j, packetTable ν (fun _ => splitter φA) (fun _ => splitter φB) u w i j = 1 := by
  simp only [packetTable_splitter hu hw h0, Fin.sum_univ_two]
  norm_num
  ring

/-- **Extra pairs and momentum spread together.** A source with thermal pair numbers and `μ` pairs
per mode gives the weights `s = 2μ(1 + μ)` and `f = μ²` (`coincRate_equal_gain` in
`physlib_QuantumOptics`). The contrast is then `𝒱(1 + μ)/(1 + 3μ)`, and there is a violation iff
this exceeds `1/√2`. -/
theorem violation_with_extra_pairs_iff (hu : MemLp u 2 ν) (hw : MemLp w 2 ν)
    (h0 : 0 < branchWeight ν u w) {μ : ℝ} (hμ : 0 < μ) :
    (∃ a₀ a₁ b₀ b₁, 2 < |bellS (fun φA φB =>
      corr (fun i j => 2 * μ * (1 + μ) *
        packetTable ν (fun _ => splitter φA) (fun _ => splitter φB) u w i j + μ ^ 2) /
      ∑ i, ∑ j, (2 * μ * (1 + μ) *
        packetTable ν (fun _ => splitter φA) (fun _ => splitter φB) u w i j + μ ^ 2)) a₀ a₁ b₀ b₁|) ↔
      1 / Real.sqrt 2 < visibility ν u w * ((1 + μ) / (1 + 3 * μ)) := by
  have hV : 0 ≤ visibility ν u w * ((1 + μ) / (1 + 3 * μ)) :=
    mul_nonneg (visibility_nonneg _ _ _) (by positivity)
  rw [← exists_violation_iff hV (branchPhase ν u w)]
  have e : ∀ φA φB : ℝ, corr (fun i j => 2 * μ * (1 + μ) *
        packetTable ν (fun _ => splitter φA) (fun _ => splitter φB) u w i j + μ ^ 2) /
      ∑ i, ∑ j, (2 * μ * (1 + μ) *
        packetTable ν (fun _ => splitter φA) (fun _ => splitter φB) u w i j + μ ^ 2) =
      visibility ν u w * ((1 + μ) / (1 + 3 * μ)) *
        -Real.cos (φA + φB - branchPhase ν u w) := fun φA φB => by
    rw [corr_with_floor (sum_packetTable hu hw h0 φA φB)]
    have := packetCorr_splitter hu hw h0 φA φB
    rw [packetCorr] at this
    rw [this]
    have : 2 * μ * (1 + μ) / (2 * μ * (1 + μ) + 4 * μ ^ 2) = (1 + μ) / (1 + 3 * μ) := by
      rw [div_eq_div_iff (by positivity) (by positivity)]; ring
    rw [this]
    ring
  simp only [e]

/-- **Loss and momentum spread together, with every trial kept.** Each atom is detected with the
probability `η` and a missing atom counts as `c = ±1`. There is a violation for some laser phases
iff `η > 2/(1 + √2 𝒱)`. -/
theorem violation_with_loss_iff (hu : MemLp u 2 ν) (hw : MemLp w 2 ν)
    (h0 : 0 < branchWeight ν u w) {η c : ℝ} (hη : 0 < η) (hc : c ^ 2 = 1) :
    (∃ a₀ a₁ b₀ b₁, 2 < |bellS (fun φA φB => trialCorr η η c
      (packetTable ν (fun _ => splitter φA) (fun _ => splitter φB) u w)) a₀ a₁ b₀ b₁|) ↔
      2 / (1 + Real.sqrt 2 * visibility ν u w) < η := by
  rw [← exists_violation_one_iff (visibility_nonneg ν u w) hη hc (branchPhase ν u w)]
  have e : ∀ φA φB : ℝ, trialCorr η η c
      (packetTable ν (fun _ => splitter φA) (fun _ => splitter φB) u w) =
      η * η * (visibility ν u w * -Real.cos (φA + φB - branchPhase ν u w)) +
        c ^ 2 * ((1 - η) * (1 - η)) := fun φA φB => by
    have h1 := packetCorr_splitter hu hw h0 φA φB
    rw [packetCorr] at h1
    rw [trialCorr_eq, h1, sum_packetTable hu hw h0]
    simp only [packetTable_splitter hu hw h0, Fin.sum_univ_two, Fin.isValue, ite_true, zero_ne_one,
      one_ne_zero, ite_false]
    ring
  simp only [e]

end PhyslibColdAtoms.Scattering
