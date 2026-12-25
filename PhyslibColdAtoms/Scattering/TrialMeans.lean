/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.TrialLaw
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# `S` of whole trials from the counts of one pair

## Overview

`S` from the coincidences of whole trials is close to `S` from the counts of the selected part of one pair, when few pairs are in a trial and the rest of the pair adds little to the counts. The lasers may differ from trial to trial,
and nothing is asked of the way in which the selected part depends on them: a mean over all trials is as close as we like to a mean over finitely many of them.

## Key results

* `exists_few_trials` : finitely many trials have nearly the same means.
* `trialS` : **`S` from the mean numbers of coincidences** in trials with several pairs.
* `trialS_gt` : **the accidental coincidences cost `S` at most `8r`**, where `r` is their number for each true one.

## Hypotheses

Those of `TrialLaw`.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics.Bell
open scoped ENNReal

/-- **Finitely many trials have nearly the same means** as all of them. -/
theorem exists_few_trials {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] {J : Type} [Fintype J] {q : J → Ω → ℝ} (hq : ∀ j, Integrable (q j) ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : MeasurableSpace ι) (ν' : Measure ι) (z : ι → Ω), IsProbabilityMeasure ν' ∧ (∀ s : Set ι, MeasurableSet s) ∧ ∀ j, |∫ i, q j (z i) ∂ν' - ∫ ω, q j ω ∂ν| < ε := by
  obtain ⟨F, hF⟩ : ∃ F : Ω → J → ℝ, F = fun ω j => q j ω := ⟨_, rfl⟩
  have iF : Integrable F ν := by rw [hF]; exact Integrable.of_eval hq
  have mem : ∫ ω, F ω ∂ν ∈ closure (convexHull ℝ (range F)) :=
    (convex_convexHull ℝ _).closure.integral_mem isClosed_closure (ae_of_all _ fun ω => subset_closure (subset_convexHull ℝ _ ⟨ω, rfl⟩)) iF
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.1 mem ε hε
  obtain ⟨ι, _, w, x, w0, w1, hx, hs⟩ := mem_convexHull_iff_exists_fintype.1 hy
  choose z hz using hx
  let _ : MeasurableSpace ι := ⊤
  have w1' : ∑ i, ENNReal.ofReal (w i) = 1 := by rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => w0 i, w1, ENNReal.ofReal_one]
  refine ⟨ι, inferInstance, ⊤, (PMF.ofFintype (fun i => ENNReal.ofReal (w i)) w1').toMeasure, z, PMF.toMeasure.isProbabilityMeasure _, fun _ => trivial, fun j => ?_⟩
  have e1 : ∫ i, q j (z i) ∂(PMF.ofFintype (fun i => ENNReal.ofReal (w i)) w1').toMeasure = y j := by
    have : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
    rw [PMF.integral_eq_sum, ← hs, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (w0 i), Pi.smul_apply, ← hz i, hF]
  have e2 : ∫ ω, q j ω ∂ν = (∫ ω, F ω ∂ν) j := by rw [eval_integral fun j => by rw [hF]; exact hq j]; rw [hF]
  rw [e1, e2, ← Real.dist_eq, dist_comm]
  exact (dist_le_pi_dist _ _ j).trans_lt hd

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- **`S` from the mean numbers of coincidences** in trials with several pairs. `μ φ₁ φ₂ ω` is the law of a pair for the laser phases `φ₁`, `φ₂` in the trials with the wander `ω`. -/
noncomputable def trialS {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (ρ : Measure ℕ) (e₁ e₂ : ℝ≥0∞) (μ : ℝ → ℝ → Ω → Measure (X × Y)) (O : Fin 2 → Fin 2 → Set (X × Y)) (a₀ a₁ b₀ b₁ : ℝ) : ℝ :=
  bellS (fun φ₁ φ₂ => countCorr fun i j => trialCount ν ρ e₁ e₂ (μ φ₁ φ₂) (O i j)) a₀ a₁ b₀ b₁

/-- **The accidental coincidences and the rest of the pair cost `S` at most `8r`.** `c` are the counts of the whole pair, of size `Z`, `p` those of its selected part, and `α` bounds the chance that two atoms of
different pairs are counted. -/
theorem trialS_gt {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] {ρ : Measure ℕ} (hm0 : meanPairs ρ ≠ 0) (hm : meanPairs ρ ≠ ⊤) {g : ℝ} (g0 : 0 ≤ g)
    (ho : meanOthers ρ ≤ ENNReal.ofReal g * meanPairs ρ) {e₁ e₂ : ℝ≥0∞} (h₁ : e₁ ≠ 0) (h₁' : e₁ ≠ ⊤) (h₂ : e₂ ≠ 0) (h₂' : e₂ ≠ ⊤) {μ : ℝ → ℝ → Ω → Measure (X × Y)} {O : Fin 2 → Fin 2 → Set (X × Y)}
    (mO : ∀ i j, MeasurableSet (O i j)) {a₀ a₁ b₀ b₁ : ℝ} {c p : ℝ → ℝ → Ω → Fin 2 → Fin 2 → ℝ} {Z T r x S : ℝ} (Z0 : 0 < Z) (hT : 0 < T) (x0 : 0 < x)
    (pμ : ∀ φ₁ φ₂ ω, IsProbabilityMeasure (μ φ₁ φ₂ ω)) (hμ : ∀ φ₁ φ₂ ω i j, μ φ₁ φ₂ ω (O i j) = ENNReal.ofReal (c φ₁ φ₂ ω i j / Z)) (c0 : ∀ φ₁ φ₂ ω i j, 0 ≤ c φ₁ φ₂ ω i j)
    (cZ : ∀ φ₁ φ₂ ω i j, c φ₁ φ₂ ω i j ≤ Z) (meas : ∀ φ₁ φ₂ i j, AEStronglyMeasurable (fun ω => c φ₁ φ₂ ω i j) ν)
    (near : ∀ φ₁ ∈ ({a₀, a₁} : Set ℝ), ∀ φ₂ ∈ ({b₀, b₁} : Set ℝ), ∀ ω i j, |c φ₁ φ₂ ω i j - p φ₁ φ₂ ω i j| ≤ x)
    (tot : ∀ φ₁ ∈ ({a₀, a₁} : Set ℝ), ∀ φ₂ ∈ ({b₀, b₁} : Set ℝ), ∀ ω, T ≤ p φ₁ φ₂ ω 0 0 + p φ₁ φ₂ ω 0 1 + p φ₁ φ₂ ω 1 0 + p φ₁ φ₂ ω 1 1)
    (one : ∀ {ι : Type} [MeasurableSpace ι] (ν' : Measure ι) [IsProbabilityMeasure ν'] (z : ι → Ω), (∀ s : Set ι, MeasurableSet s) →
      S < countCHSH (fun φ₁ φ₂ i j => ∫ k, p φ₁ φ₂ (z k) i j ∂ν') a₀ a₁ b₀ b₁) {α : ℝ} (α0 : 0 ≤ α)
    (acc : ∀ φ₁ ∈ ({a₀, a₁} : Set ℝ), ∀ φ₂ ∈ ({b₀, b₁} : Set ℝ), ∀ ω, ∑ i, ∑ j, ((μ φ₁ φ₂ ω).fst.prod (μ φ₁ φ₂ ω).snd) (O i j) ≤ ENNReal.ofReal α) (hr : 8 * x + g * Z * α ≤ r * T) : S - 8 * r < trialS ν ρ e₁ e₂ μ O a₀ a₁ b₀ b₁ := by
  have int : ∀ φ₁ φ₂ i j, Integrable (fun ω => c φ₁ φ₂ ω i j) ν := fun φ₁ φ₂ i j =>
    Integrable.of_bound (meas φ₁ φ₂ i j) Z (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (c0 _ _ _ _ _)]; exact cZ _ _ _ _ _)
  obtain ⟨ι, _, _, ν', z, pν, all, hz⟩ := exists_few_trials ν (J := (Fin 2 × Fin 2) × Fin 2 × Fin 2) (q := fun k ω => c (![a₀, a₁] k.1.1) (![b₀, b₁] k.1.2) ω k.2.1 k.2.2) (fun k => int _ _ _ _) x0
  have msc : MeasurableSingletonClass ι := ⟨fun _ => all _⟩
  have iι : ∀ f : ι → ℝ, Integrable f ν' := fun f => .of_finite
  -- the correlation for one choice of the phases
  have corr1 : ∀ m n : Fin 2, |countCorr (fun i j => trialCount ν ρ e₁ e₂ (μ (![a₀, a₁] m) (![b₀, b₁] n)) (O i j)) -
      corr (fun i j => ∫ k, p (![a₀, a₁] m) (![b₀, b₁] n) (z k) i j ∂ν') / ((∫ k, p (![a₀, a₁] m) (![b₀, b₁] n) (z k) 0 0 ∂ν') + (∫ k, p (![a₀, a₁] m) (![b₀, b₁] n) (z k) 0 1 ∂ν') +
        (∫ k, p (![a₀, a₁] m) (![b₀, b₁] n) (z k) 1 0 ∂ν') + ∫ k, p (![a₀, a₁] m) (![b₀, b₁] n) (z k) 1 1 ∂ν')| ≤ 2 * r := fun m n => by
    have hz' := fun i j => hz ((m, n), i, j)
    simp only at hz'
    have memA : ![a₀, a₁] m ∈ ({a₀, a₁} : Set ℝ) := by fin_cases m <;> simp
    have memB : ![b₀, b₁] n ∈ ({b₀, b₁} : Set ℝ) := by fin_cases n <;> simp
    generalize ![a₀, a₁] m = φ₁ at *
    generalize ![b₀, b₁] n = φ₂ at *
    refine countCorr_trial_near hm0 hm g0 ho h₁ h₁' h₂ h₂' (pμ φ₁ φ₂) mO (fun i j => ?_) (q := fun i j => ∫ ω, c φ₁ φ₂ ω i j ∂ν) (Z := Z) Z0 (fun i j => integral_nonneg fun _ => c0 _ _ _ _ _) (fun i j => ?_) hT ?_
      (x := 2 * x) (fun i j => ?_) α0 (acc φ₁ memA φ₂ memB) (by linarith)
    · simp only [hμ]; exact ((meas φ₁ φ₂ i j).aemeasurable.div_const Z).ennreal_ofReal
    · simp only [hμ]
      rw [← ofReal_integral_eq_lintegral_ofReal ((int φ₁ φ₂ i j).div_const Z) (ae_of_all _ fun ω => div_nonneg (c0 _ _ _ _ _) Z0.le), integral_div]
    · rw [← integral_add (iι _) (iι _), ← integral_add (iι _) (iι _), ← integral_add (iι _) (iι _)]
      calc T = ∫ _, T ∂ν' := by simp
        _ ≤ _ := integral_mono (integrable_const _) (iι _) fun k => tot φ₁ memA φ₂ memB (z k)
    · have k1 := (hz' i j).le
      have k2 : |∫ k, c φ₁ φ₂ (z k) i j ∂ν' - ∫ k, p φ₁ φ₂ (z k) i j ∂ν'| ≤ x := by
        rw [← integral_sub (iι _) (iι _)]
        refine (abs_integral_le_integral_abs).trans ?_
        calc _ ≤ ∫ _, x ∂ν' := integral_mono (iι _) (integrable_const _) fun k => near φ₁ memA φ₂ memB (z k) i j
          _ = x := by simp
      rw [abs_le] at k1 k2 ⊢
      constructor <;> linarith
  have h := one ν' z all
  have k1 := (abs_le.1 (corr1 0 0)).1
  have k2 := (abs_le.1 (corr1 0 1)).1
  have k3 := (abs_le.1 (corr1 1 0)).1
  have k4 := (abs_le.1 (corr1 1 1)).2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at k1 k2 k3 k4
  simp only [countCHSH, bellS] at h
  simp only [trialS, bellS]
  linarith

end PhyslibColdAtoms.Scattering
