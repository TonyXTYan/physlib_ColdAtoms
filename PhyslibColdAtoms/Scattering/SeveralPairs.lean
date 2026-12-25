/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.CrossedCollision
import Mathlib.Probability.Independence.Basic

/-!
# Coincidences in a trial with several pairs

## Overview

One trial holds `n` independent pairs. A detector doesn't know which atoms belong together, so a coincidence can join two atoms of
different pairs. The number `n` changes from trial to trial.

## Key results

* `lintegral_coincidences` : **the mean number of coincidences for `n` pairs** is `n` times the chance of a true one, plus `n(n - 1)` times
  the chance for two atoms that don't know of each other.
* `meanCount_eq` : the same for any distribution of `n`.
* `means_poisson` : for a Poisson distribution with the mean `m`, `⟨n(n - 1)⟩ = m⟨n⟩`.
* `accidental_bellS` : with `r` accidental coincidences for each true one, `S` is at least `(S₁ - 4r)/(1 + r)`.

## Hypotheses

The pairs are independent of each other and all have the same state.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter ProbabilityTheory
open PhyslibQuantumMechanics.Bell
open scoped ENNReal

section Count

variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Two atoms from different pairs are independent of each other. -/
lemma map_two_pairs (μ : Measure (X × Y)) [IsProbabilityMeasure μ] {a b : ι} (hab : a ≠ b) :
    (Measure.pi fun _ : ι => μ).map (fun z => ((z a).1, (z b).2)) = μ.fst.prod μ.snd := by
  have h1 : iIndepFun (fun (i : ι) (z : ι → X × Y) => z i) (Measure.pi fun _ : ι => μ) := iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have h2 := (h1.indepFun hab).comp measurable_fst measurable_snd
  have h3 := (indepFun_iff_map_prod_eq_prod_map_map (measurable_fst.comp (measurable_pi_apply a)).aemeasurable
    (measurable_snd.comp (measurable_pi_apply b)).aemeasurable).1 h2
  have e : ∀ i, (Measure.pi fun _ : ι => μ).map (fun z => z i) = μ := fun i => (measurePreserving_eval (fun _ : ι => μ) i).map_eq
  have e1 : (Measure.pi fun _ : ι => μ).map (Prod.fst ∘ fun z => z a) = μ.fst := by
    rw [← Measure.map_map measurable_fst (by fun_prop), e]; rfl
  have e2 : (Measure.pi fun _ : ι => μ).map (Prod.snd ∘ fun z => z b) = μ.snd := by
    rw [← Measure.map_map measurable_snd (by fun_prop), e]; rfl
  rw [e1, e2] at h3
  exact h3

/-- **The coincidences in a trial with several independent pairs.** `μ` says where the two atoms of one pair are found, and `w` how likely
two atoms found at `x` and `y` are counted together. Each pair gives its true coincidences. Two atoms of different pairs give the
accidental ones, which only know where each atom is found by itself. -/
theorem lintegral_coincidences (μ : Measure (X × Y)) [IsProbabilityMeasure μ] {w : X × Y → ℝ≥0∞} (hw : Measurable w) :
    ∫⁻ z, ∑ a : ι, ∑ b : ι, w ((z a).1, (z b).2) ∂(Measure.pi fun _ : ι => μ) =
      Fintype.card ι * ∫⁻ y, w y ∂μ + (Fintype.card ι * (Fintype.card ι - 1) : ℕ) * ∫⁻ y, w y ∂(μ.fst.prod μ.snd) := by
  have m : ∀ a b : ι, Measurable fun z : ι → X × Y => w ((z a).1, (z b).2) := fun a b => hw.comp (by fun_prop)
  have one : ∀ a b : ι, ∫⁻ z, w ((z a).1, (z b).2) ∂(Measure.pi fun _ : ι => μ) =
      if a = b then ∫⁻ y, w y ∂μ else ∫⁻ y, w y ∂(μ.fst.prod μ.snd) := fun a b => by
    split_ifs with h
    · subst h
      exact (measurePreserving_eval (fun _ : ι => μ) a).lintegral_comp hw
    · rw [← map_two_pairs μ h, lintegral_map hw (by fun_prop)]
  rw [lintegral_finsetSum _ fun a _ => Finset.measurable_sum _ fun b _ => m a b]
  have s : ∀ a : ι, ∫⁻ z, ∑ b : ι, w ((z a).1, (z b).2) ∂(Measure.pi fun _ : ι => μ) =
      ∫⁻ y, w y ∂μ + (Fintype.card ι - 1 : ℕ) * ∫⁻ y, w y ∂(μ.fst.prod μ.snd) := fun a => by
    rw [lintegral_finsetSum _ fun b _ => m a b, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), one, ite_eq_left rfl,
      Finset.sum_congr rfl fun b hb => (one a b).trans (ite_eq_right (Finset.ne_of_mem_erase hb).symm), Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, nsmul_eq_mul]
  simp only [s, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add, Nat.cast_mul, mul_assoc]

end Count

/-- The mean number of pairs in a trial, if `ρ` is the distribution of their number. -/
noncomputable def meanPairs (ρ : Measure ℕ) : ℝ≥0∞ := ∫⁻ n, n ∂ρ

/-- The mean of `n(n - 1)`, the number of ways to take one atom each from two different pairs. -/
noncomputable def meanOthers (ρ : Measure ℕ) : ℝ≥0∞ := ∫⁻ n, (n * (n - 1) : ℕ) ∂ρ

/-- **The mean number of coincidences in a trial** with a random number of independent pairs. -/
noncomputable def meanCount {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (ρ : Measure ℕ) (μ : Measure (X × Y)) (w : X × Y → ℝ≥0∞) :
    ℝ≥0∞ := ∫⁻ n, ∫⁻ z, ∑ a : Fin n, ∑ b : Fin n, w ((z a).1, (z b).2) ∂(Measure.pi fun _ : Fin n => μ) ∂ρ

/-- True and accidental coincidences for any distribution of the number of pairs. -/
theorem meanCount_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (ρ : Measure ℕ) (μ : Measure (X × Y)) [IsProbabilityMeasure μ]
    {w : X × Y → ℝ≥0∞} (hw : Measurable w) :
    meanCount ρ μ w = meanPairs ρ * ∫⁻ y, w y ∂μ + meanOthers ρ * ∫⁻ y, w y ∂(μ.fst.prod μ.snd) := by
  simp only [meanCount, lintegral_coincidences μ hw, Fintype.card_fin]
  rw [lintegral_add_left (measurable_of_countable _), lintegral_mul_const _ (measurable_of_countable _),
    lintegral_mul_const _ (measurable_of_countable _)]; rfl

/-- The factorial moments of a Poisson distribution. -/
private lemma hasSum_poisson (m : ℝ) : HasSum (fun n : ℕ => (n : ℝ) * (Real.exp (-m) * m ^ n / n.factorial)) m ∧
    HasSum (fun n : ℕ => ((n * (n - 1) : ℕ) : ℝ) * (Real.exp (-m) * m ^ n / n.factorial)) (m ^ 2) := by
  have h : HasSum (fun n : ℕ => m ^ n / n.factorial) (Real.exp m) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp m
  have e : Real.exp (-m) * Real.exp m = 1 := by rw [← Real.exp_add]; simp
  constructor
  · rw [← hasSum_nat_add_iff' 1]
    have h1 := h.mul_left (m * Real.exp (-m))
    rw [mul_assoc, e, mul_one] at h1
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
    refine h1.congr_fun fun n => ?_
    rw [Nat.factorial_succ, pow_succ]; push_cast; field_simp
  · rw [← hasSum_nat_add_iff' 2]
    have h1 := h.mul_left (m ^ 2 * Real.exp (-m))
    rw [mul_assoc, e, mul_one] at h1
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_mul, Nat.cast_zero, Nat.sub_self, mul_zero, add_zero, sub_zero]
    refine h1.congr_fun fun n => ?_
    rw [Nat.factorial_succ, Nat.factorial_succ, show n + 2 - 1 = n + 1 from rfl, pow_add]; push_cast; field_simp; ring

/-- **For a Poisson distribution with the mean `m` the mean of `n(n - 1)` is `m²`**, so each pair meets `m` others on average. -/
theorem means_poisson {ρ : Measure ℕ} {m : ℝ} (hm : 0 ≤ m) (h : ∀ n, ρ {n} = ENNReal.ofReal (Real.exp (-m) * m ^ n / n.factorial)) :
    meanPairs ρ = ENNReal.ofReal m ∧ meanOthers ρ = ENNReal.ofReal m * meanPairs ρ := by
  obtain ⟨h1, h2⟩ := hasSum_poisson m
  have p : ∀ n : ℕ, 0 ≤ Real.exp (-m) * m ^ n / n.factorial := fun n => by positivity
  have gen : ∀ {f : ℕ → ℕ} {s : ℝ}, HasSum (fun n : ℕ => (f n : ℝ) * (Real.exp (-m) * m ^ n / n.factorial)) s →
      ∫⁻ n, (f n : ℝ≥0∞) ∂ρ = ENNReal.ofReal s := fun {f s} hs => by
    rw [lintegral_countable', ← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (Nat.cast_nonneg _) (p n)) hs.summable]
    refine tsum_congr fun n => ?_
    rw [h, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have e1 : meanPairs ρ = ENNReal.ofReal m := gen (f := fun n => n) h1
  have e2 : meanOthers ρ = ENNReal.ofReal (m ^ 2) := gen (f := fun n => n * (n - 1)) h2
  exact ⟨e1, by rw [e1, e2, sq, ENNReal.ofReal_mul hm]⟩

/-- The accidental coincidences in the numbers of `S`: `r` accidental ones for each true one. -/
lemma accidental_bellS {C C' : ℝ → ℝ → ℝ} {T T' r : ℝ} (hT : 0 < T) (hr : T' = r * T) (hr0 : 0 ≤ r) (h : ∀ φ₁ φ₂, |C' φ₁ φ₂| ≤ T') (a₀ a₁ b₀ b₁ : ℝ) :
    (bellS (fun φ₁ φ₂ => C φ₁ φ₂ / T) a₀ a₁ b₀ b₁ - 4 * r) / (1 + r) ≤ bellS (fun φ₁ φ₂ => (C φ₁ φ₂ + C' φ₁ φ₂) / (T + T')) a₀ a₁ b₀ b₁ := by
  have e : T + T' = T * (1 + r) := by rw [hr]; ring
  have b : ∀ x y, |C' x y / T| ≤ r := fun x y => by
    rw [abs_div, abs_of_pos hT, div_le_iff₀ hT, ← hr]; exact h x y
  have h1 : 0 < 1 + r := by positivity
  have e2 : bellS (fun φ₁ φ₂ => (C φ₁ φ₂ + C' φ₁ φ₂) / (T + T')) a₀ a₁ b₀ b₁ =
      (bellS (fun φ₁ φ₂ => C φ₁ φ₂ / T) a₀ a₁ b₀ b₁ + (C' a₀ b₀ / T + C' a₀ b₁ / T + C' a₁ b₀ / T - C' a₁ b₁ / T)) / (1 + r) := by
    rw [e]; simp only [bellS]; field_simp; ring
  rw [e2]
  gcongr
  linarith [(abs_le.1 (b a₀ b₀)).1, (abs_le.1 (b a₀ b₁)).1, (abs_le.1 (b a₁ b₀)).1, (abs_le.1 (b a₁ b₁)).2]

end PhyslibColdAtoms.Scattering
