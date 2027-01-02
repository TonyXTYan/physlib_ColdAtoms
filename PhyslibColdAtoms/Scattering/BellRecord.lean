/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.WholePairTable
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# One recorded pair in a four-setting Bell test

## Overview

Each setting pair has probability one quarter. The two records each say
which port clicked or that neither did. A miss and a positive port score
+1. Only the negative port scores −1. A trial wins when the scores agree
at the first three setting pairs or disagree at the fourth.

Compare the win with the result of always returning two positive scores
on the same settings. Their difference vanishes whenever the scores
agree. This matters when almost all trials are double misses.

## Key results

* `BellLaw.local_chsh_le` bounds the expectation for local responses.
* `BellLaw.win_probability` expresses the win probability in terms of CHSH.
* `BellLaw.change_mean` gives the mean change from two positive scores.
* `BellLaw.change_sq_le` bounds its second moment using a uniform upper
  bound on the chance of at least one click.
* `BellLaw.ControlsErrors` asks for both errors to be at most 5% with
  the same fixed rejection event.
* `BellLaw.change_moments` gives a sharper identity using the fourth
  correlation alone.

## Hypotheses

The setting bits are uniform and independent. The local bound assumes
a common distribution of hidden variables independent of both settings,
and a factorisation of the conditional mean product into local responses.
No trials are discarded. Repeated records use the independent product
of one fixed law.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell
open scoped ENNReal
noncomputable section

/-- Nine probabilities for each of the four setting pairs.
The two Boolean indices select the first (`false`) or second (`true`) pulse. -/
structure BellLaw where
  /-- Conditional probabilities of the two records given the settings. -/
  cell : Bool → Bool → Click → Click → ℝ
  /-- Every recorded probability is nonnegative. -/
  nonneg : ∀ a b i j, 0 ≤ cell a b i j
  /-- Conditional normalisation includes both single misses and the double miss. -/
  total : ∀ a b, ∑ i, ∑ j, cell a b i j = 1

namespace BellLaw

/-- Alice's setting, Bob's setting, Alice's record and Bob's record. -/
def Shot := Bool × Bool × Click × Click

/-- Form a record from the two settings and the two detector outputs. -/
def Shot.mk (a b : Bool) (i j : Click) : Shot := (a, b, i, j)

/-- There are four settings and nine outcome pairs. -/
instance : Fintype Shot := inferInstanceAs (Fintype (Bool × Bool × Click × Click))

/-- Every event on the finite record space is measurable. -/
instance : MeasurableSpace Shot := ⊤

/-- In particular, observing any single record is measurable. -/
instance : MeasurableSingletonClass Shot := ⟨fun _ => trivial⟩

/-- Target product of the local scores. Only the fourth setting pair needs −1. -/
def target (a b : Bool) : ℝ := if a && b then -1 else 1

/-- One on a win and zero otherwise, with every miss scoring +1. -/
def win (s : Shot) : ℝ :=
  if value 1 s.2.2.1 * value 1 s.2.2.2 = target s.1 s.2.1 then 1 else 0

/-- Change in the win indicator relative to always recording two misses. -/
def change (s : Shot) : ℝ := win s - if s.1 && s.2.1 then 0 else 1

/-- Every win indicator belongs to the unit interval. -/
theorem win_mem (s : Shot) : win s ∈ Set.Icc (0 : ℝ) 1 := by
  unfold win
  split <;> norm_num

/-- The change is zero or one of the two signs. -/
theorem change_values (s : Shot) : change s = -1 ∨ change s = 0 ∨ change s = 1 := by
  unfold change win
  split <;> split <;> norm_num

variable (Q : BellLaw)

/-- The signed CHSH combination of the four recorded correlations. -/
def chsh : ℝ :=
  clickProduct (Q.cell false false) + clickProduct (Q.cell false true) +
    clickProduct (Q.cell true false) - clickProduct (Q.cell true true)

/-- The local null hypothesis. A common hidden variable has the same law
at all four settings. Each response in [−1,1] depends only on the local
setting and that variable. The mean product factors conditionally. -/
def IsLocal (Q : BellLaw) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (A B : Bool → Ω → ℝ),
    (∀ a, AEStronglyMeasurable (A a) μ) ∧ (∀ b, AEStronglyMeasurable (B b) μ) ∧
    (∀ a ω, |A a ω| ≤ 1) ∧ (∀ b ω, |B b ω| ≤ 1) ∧
    ∀ a b, clickProduct (Q.cell a b) = ∫ ω, A a ω * B b ω ∂μ

/-- Independence of the settings from the local hidden variable gives CHSH at most two. -/
theorem local_chsh_le (h : Q.IsLocal) : Q.chsh ≤ 2 := by
  obtain ⟨Ω, m, μ, hμ, A, B, ma, mb, ha, hb, hc⟩ := h
  simp only [chsh, hc]
  exact le_of_abs_le (CHSH.abs_chsh_correlations_le_two μ
    (ma false) (ma true) (mb false) (mb true) (ha false) (ha true) (hb false) (hb true))

/-- The source in which every pair is rejected. -/
def silent : BellLaw where
  cell _ _ i j := if i = none ∧ j = none then 1 else 0
  nonneg _ _ _ _ := by split <;> norm_num
  total _ _ := by simp only [Fintype.sum_option, Fin.sum_univ_two]; norm_num

/-- With two certain misses the deterministic local model attains the null boundary. -/
theorem silent_local : silent.IsLocal ∧ silent.chsh = 2 := by
  have h (a b : Bool) : clickProduct (silent.cell a b) = 1 := by
    simp [clickProduct, silent, Fintype.sum_option, value]
  constructor
  · refine ⟨Unit, inferInstance, Measure.dirac (), inferInstance, fun _ _ => 1,
      fun _ _ => 1, fun _ => aestronglyMeasurable_const, fun _ => aestronglyMeasurable_const,
      fun _ _ => by simp, fun _ _ => by simp, fun a b => ?_⟩
    simp [h]
  · norm_num [chsh, h]

private def mass (s : Shot) : ℝ := Q.cell s.1 s.2.1 s.2.2.1 s.2.2.2 / 4

private lemma mass_nonneg (s : Shot) : 0 ≤ Q.mass s :=
  div_nonneg (Q.nonneg ..) (by norm_num)

private lemma mass_sum : ∑ s, ENNReal.ofReal (Q.mass s) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => Q.mass_nonneg s)]
  change ENNReal.ofReal (∑ s : Bool × Bool × Click × Click,
    Q.cell s.1 s.2.1 s.2.2.1 s.2.2.2 / 4) = 1
  simp only [Fintype.sum_prod_type, ← Finset.sum_div, Q.total, Fintype.sum_bool]
  norm_num

/-- The probability measure of a single record, with independent fair setting bits. -/
def shot : Measure Shot :=
  (PMF.ofFintype (fun s => ENNReal.ofReal (Q.mass s)) Q.mass_sum).toMeasure

/-- Sampling produces a normalised probability law. -/
instance : IsProbabilityMeasure Q.shot := by unfold shot; infer_instance

/-- The full record probability is a quarter of the probability conditional on its settings. -/
theorem shot_singleton (s : Shot) :
    Q.shot.real {s} = Q.cell s.1 s.2.1 s.2.2.1 s.2.2.2 / 4 := by
  rw [Measure.real, shot, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.ofFintype_apply, ENNReal.toReal_ofReal (Q.mass_nonneg _)]
  rfl

/-- Each setting pair occurs with probability one quarter after summing over all records. -/
theorem setting_mass (a b : Bool) :
    (∑ i : Click, ∑ j : Click, Q.shot.real {Shot.mk a b i j}) = 1 / 4 := by
  simp only [shot_singleton, ← Finset.sum_div]
  exact congrArg (· / 4) (Q.total a b)

/-- A fixed number of independent records from the same source and detector law. -/
def trials (n : ℕ) : Measure (Fin n → Shot) := Measure.pi fun _ => Q.shot

/-- False alarm under the local law L and miss under the alternative Q
each have probability at most 5%, with the same rejection region R. -/
def ControlsErrors (L Q : BellLaw) {n : ℕ} (R : Set (Fin n → Shot)) : Prop :=
  (L.trials n).real R ≤ 1/20 ∧ (Q.trials n).real Rᶜ ≤ 1/20

/-- The product measure also has total probability one. -/
instance (n : ℕ) : IsProbabilityMeasure (Q.trials n) := by unfold trials; infer_instance

/-- Average over the four settings and all nine cells, including missed detections. -/
theorem mean (f : Shot → ℝ) :
    ∫ s, f s ∂Q.shot = (∑ a, ∑ b, ∑ i, ∑ j, Q.cell a b i j * f (a, b, i, j)) / 4 := by
  rw [integral_fintype Integrable.of_finite]
  simp only [shot_singleton, smul_eq_mul, div_mul_eq_mul_div, ← Finset.sum_div]
  change (∑ s : Bool × Bool × Click × Click, Q.cell s.1 s.2.1 s.2.2.1 s.2.2.2 * f s) / 4 = _
  simp only [Fintype.sum_prod_type]

private lemma win_eq (a b : Bool) (i j : Click) :
    win (a, b, i, j) = (1 + target a b * (value 1 i * value 1 j)) / 2 := by
  have sign (x : Click) : value 1 x = 1 ∨ value 1 x = -1 := by
    match x with
    | none | some 0 | some 1 => simp [value]
  have desired : target a b = 1 ∨ target a b = -1 := by unfold target; split <;> simp
  rcases sign i with h|h <;> rcases sign j with k|k <;> rcases desired with u|u <;>
    norm_num [win, h, k, u]

private lemma win_at (a b : Bool) :
    (∑ i, ∑ j, Q.cell a b i j * win (a, b, i, j)) =
      (1 + target a b * clickProduct (Q.cell a b)) / 2 := by
  calc
    _ = ∑ i, ∑ j, (Q.cell a b i j + target a b *
          (value 1 i * value 1 j * Q.cell a b i j)) / 2 := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [win_eq]
      ring
    _ = _ := by
      simp only [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
        Q.total, clickProduct]

/-- For fair setting choices the win probability is one half plus one eighth of CHSH. -/
theorem win_mean : (∫ s, win s ∂Q.shot) = 1 / 2 + Q.chsh / 8 := by
  rw [mean]
  simp only [win_at, Fintype.sum_bool, target, chsh]
  norm_num
  ring

/-- Probability of the event that a recorded trial wins the CHSH game. -/
theorem win_probability : Q.shot.real {s | win s = 1} = 1 / 2 + Q.chsh / 8 := by
  rw [← integral_indicator_one (show MeasurableSet {s | win s = 1} from trivial), ← win_mean]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  simp only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply, win]
  split <;> norm_num

/-- A local source wins at most three quarters of the trials in expectation. -/
theorem local_win_le (h : Q.IsLocal) : (∫ s, win s ∂Q.shot) ≤ 3 / 4 := by
  rw [win_mean]
  linarith only [Q.local_chsh_le h]

/-- Subtracting the win for two missed detections removes the local benchmark. -/
theorem change_mean : (∫ s, change s ∂Q.shot) = (Q.chsh - 2) / 8 := by
  unfold change
  rw [integral_sub Integrable.of_finite Integrable.of_finite, win_mean, mean]
  change 1/2 + Q.chsh/8 - (∑ a, ∑ b, ∑ i, ∑ j,
    Q.cell a b i j * (if a && b then 0 else 1)) / 4 = _
  simp only [← Finset.sum_mul, Q.total, Fintype.sum_bool]
  norm_num
  ring

private lemma change_sq (a b : Bool) (i j : Click) :
    change (a, b, i, j) ^ 2 ≤ 1 - (if i = none ∧ j = none then 1 else 0) := by
  split
  · rename_i h
    obtain ⟨rfl, rfl⟩ := h
    cases a <;> cases b <;> norm_num [change, win, target, value]
  · rcases change_values (a, b, i, j) with h|h|h <;> norm_num [h]

private lemma change_sq_at {f : ℝ} (a b : Bool) (h : 1 - f ≤ Q.cell a b none none) :
    (∑ i, ∑ j, Q.cell a b i j * change (a, b, i, j) ^ 2) ≤ f := by
  calc
    _ ≤ ∑ i, ∑ j, (Q.cell a b i j -
          (if i = none ∧ j = none then Q.cell a b i j else 0)) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      simpa only [mul_sub, mul_one, mul_ite, mul_zero] using
        mul_le_mul_of_nonneg_left (change_sq a b i j) (Q.nonneg a b i j)
    _ = 1 - Q.cell a b none none := by
      simp only [Finset.sum_sub_distrib, Q.total]
      simp [Fintype.sum_option]
    _ ≤ f := by linarith only [h]

/-- If a double miss has probability at least `1 − f` at every setting pair,
the second moment of the change is at most `f`. The bound includes one-sided misses. -/
theorem change_sq_le {f : ℝ} (hd : ∀ a b, 1 - f ≤ Q.cell a b none none) :
    (∫ s, change s ^ 2 ∂Q.shot) ≤ f := by
  rw [mean]
  refine le_trans (div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ =>
    Finset.sum_le_sum fun b _ => Q.change_sq_at a b (hd a b)) (by norm_num)) ?_
  rw [Fintype.sum_bool, Fintype.sum_bool]
  linarith

private lemma change_sum (a b : Bool) (i j : Click) :
    change (a, b, i, j) ^ 2 + change (a, b, i, j) =
      if a && b then 2 * win (a, b, i, j) else 0 := by
  have h : win (a, b, i, j) = 0 ∨ win (a, b, i, j) = 1 := by
    unfold win
    split <;> simp
  change (win (a, b, i, j) - if a && b then 0 else 1)^2 +
    (win (a, b, i, j) - if a && b then 0 else 1) = _
  rcases h with h|h <;> rw [h] <;> split <;> norm_num

/-- Since X² + X vanishes except on wins at the fourth setting pair, its
expectation depends only on that setting's correlation. -/
theorem change_moments :
    (∫ s, change s ^ 2 ∂Q.shot) + (∫ s, change s ∂Q.shot) =
      (1 - clickProduct (Q.cell true true)) / 4 := by
  rw [← integral_add Integrable.of_finite Integrable.of_finite, mean]
  simp only [change_sum, Fintype.sum_bool, Bool.true_and, Bool.false_and, Bool.false_eq_true,
    ite_false, ite_true, mul_zero, Finset.sum_const_zero, add_zero, mul_left_comm _ (2 : ℝ),
    ← Finset.mul_sum, win_at]
  norm_num [target]
  ring

end BellLaw
end

end PhyslibColdAtoms.Scattering
