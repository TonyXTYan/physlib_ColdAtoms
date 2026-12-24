/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Finsupp.Encodable
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Physlib.StatisticalMechanics.CanonicalEnsemble.Basic
import PhyslibColdAtoms.BoseGas.CriticalTemperature
import PhyslibColdAtoms.BoseGas.OccupationStates

/-!
# The grand canonical weights of an ideal Bose gas

## Overview

Independent identical bosons in levels `ε i`. A state is a set of occupation numbers `n`, with energy
`E = ∑ nᵢ εᵢ` and `N = ∑ nᵢ` atoms. Suppose only the mean energy and the mean number of atoms are
known. The distribution over states with the largest entropy is `e^{-(βE - αN)}/Z`, and it is the only
one with that entropy. Here `β` and `α` are the numbers for which the two means come out right, with
`β = 1/k_BΘ` and `α = μ/k_BΘ`.

The Bose occupations of `PhyslibColdAtoms.BoseGas.Occupation` and the numbers of atoms used in
`PhyslibColdAtoms.BoseGas.TrapCondensation` are means over these weights.

What remains a principle, and is not derived, is that the gas is described by the distribution of
largest entropy.

## Key results

* `entropy_le_idealGas`, `eq_of_entropy_ge_idealGas` : the maximum, and that it is reached once.
* `HarmonicTrap.summable_bose`, `HarmonicTrap.summable_mul_bose` : in a trap of any dimension, with
  `μ` below the lowest level, the number of atoms and the energy are finite.
* `HarmonicTrap.entropy_le` : the maximum entropy statement in a trap.
* `HarmonicTrap.hasSum_mean_number` : the mean number of atoms is `total`, the number that fixes the
  fugacity in `TrapCondensation`.
* `grandCanonicalEnsemble`, `probability_eq_gibbs` : these are the probabilities of Physlib's
  canonical ensemble for the energy `E - μN`.
-/

namespace PhyslibColdAtoms

open Filter Topology Finset Constants
open Real (exp)

variable {ι : Type*}

/-- The exponent `(ε - μ)/k_BΘ`, written `βε - α`. -/
noncomputable def exponent (ε : ι → ℝ) (β α : ℝ) (i : ι) : ℝ := β * ε i - α

theorem cost_exponent (ε : ι → ℝ) (β α : ℝ) (n : ι →₀ ℕ) :
    cost (exponent ε β α) n = β * cost ε n - α * totalNumber n := by
  have h := cost_linear β (-α) ε (fun _ => 1) n
  rw [cost_one] at h
  rw [sub_eq_add_neg, ← neg_mul, ← h]
  congr 1
  funext i
  rw [exponent]; ring

variable {ε : ι → ℝ} {β α : ℝ}

/-- The mean number of atoms is the sum of the Bose occupations. -/
theorem hasSum_mean_totalNumber {x : ι → ℝ} (hx : ∀ i, 0 < x i)
    (hb : Summable fun i => bose (x i)) :
    HasSum (fun n : ι →₀ ℕ => gibbs (cost x) n * (totalNumber n : ℝ)) (∑' i, bose (x i)) := by
  have h := hasSum_mean_cost hx hb (c := fun _ => 1) (fun _ => zero_le_one)
    (by simpa only [one_mul] using hb)
  simpa only [cost_one, one_mul] using h

private theorem summable_cost (hx : ∀ i, 0 < exponent ε β α i)
    (hb : Summable fun i => bose (exponent ε β α i))
    (hxb : Summable fun i => exponent ε β α i * bose (exponent ε β α i)) :
    Summable fun n : ι →₀ ℕ => gibbs (cost (exponent ε β α)) n * cost (exponent ε β α) n :=
  (hasSum_mean_cost hx hb (fun i => (hx i).le) hxb).summable

private theorem mean_exponent_eq {p : (ι →₀ ℕ) → ℝ}
    (hE : Summable fun n => p n * cost ε n) (hN : Summable fun n => p n * (totalNumber n : ℝ)) :
    HasSum (fun n => p n * cost (exponent ε β α) n)
      (β * ∑' n, p n * cost ε n - α * ∑' n, p n * (totalNumber n : ℝ)) :=
  hasSum_of_eq ((hE.hasSum.mul_left β).sub (hN.hasSum.mul_left α)) fun n => by
    rw [cost_exponent]; ring

/-- With `β ≠ 0` the energy of the gas has a finite mean. -/
theorem summable_energy (hβ : β ≠ 0) (hx : ∀ i, 0 < exponent ε β α i)
    (hb : Summable fun i => bose (exponent ε β α i))
    (hxb : Summable fun i => exponent ε β α i * bose (exponent ε β α i)) :
    Summable fun n : ι →₀ ℕ => gibbs (cost (exponent ε β α)) n * cost ε n := by
  have h := ((summable_cost hx hb hxb).add
    ((hasSum_mean_totalNumber hx hb).summable.mul_left α)).mul_left β⁻¹
  refine h.congr fun n => ?_
  rw [cost_exponent]; field_simp; ring

/-- **The grand canonical weights have the largest entropy** among all distributions over the states
of the gas with the same mean energy and the same mean number of atoms. -/
theorem entropy_le_idealGas (hβ : β ≠ 0) (hx : ∀ i, 0 < exponent ε β α i)
    (hb : Summable fun i => bose (exponent ε β α i))
    (hxb : Summable fun i => exponent ε β α i * bose (exponent ε β α i)) {q : (ι →₀ ℕ) → ℝ}
    (hq : IsProb q) (sE : Summable fun n => q n * cost ε n)
    (sN : Summable fun n => q n * (totalNumber n : ℝ))
    (hE : ∑' n, q n * cost ε n = ∑' n, gibbs (cost (exponent ε β α)) n * cost ε n)
    (hN : ∑' n, q n * (totalNumber n : ℝ) =
      ∑' n, gibbs (cost (exponent ε β α)) n * (totalNumber n : ℝ)) :
    entropy q ≤ entropy (gibbs (cost (exponent ε β α))) := by
  have h1 := mean_exponent_eq (β := β) (α := α) sE sN
  have h2 := mean_exponent_eq (β := β) (α := α) (summable_energy hβ hx hb hxb)
    (hasSum_mean_totalNumber hx hb).summable
  refine entropy_le_gibbs (summable_weight hx hb) (summable_cost hx hb hxb) hq h1.summable ?_
  rw [h1.tsum_eq, h2.tsum_eq, hE, hN]

/-- **No other distribution** with these means has as much entropy. -/
theorem eq_of_entropy_ge_idealGas (hβ : β ≠ 0) (hx : ∀ i, 0 < exponent ε β α i)
    (hb : Summable fun i => bose (exponent ε β α i))
    (hxb : Summable fun i => exponent ε β α i * bose (exponent ε β α i)) {q : (ι →₀ ℕ) → ℝ}
    (hq : IsProb q) (sE : Summable fun n => q n * cost ε n)
    (sN : Summable fun n => q n * (totalNumber n : ℝ))
    (hE : ∑' n, q n * cost ε n = ∑' n, gibbs (cost (exponent ε β α)) n * cost ε n)
    (hN : ∑' n, q n * (totalNumber n : ℝ) =
      ∑' n, gibbs (cost (exponent ε β α)) n * (totalNumber n : ℝ))
    (hS : entropy (gibbs (cost (exponent ε β α))) ≤ entropy q) :
    q = gibbs (cost (exponent ε β α)) := by
  have h1 := mean_exponent_eq (β := β) (α := α) sE sN
  have h2 := mean_exponent_eq (β := β) (α := α) (summable_energy hβ hx hb hxb)
    (hasSum_mean_totalNumber hx hb).summable
  refine eq_gibbs_of_entropy_ge (summable_weight hx hb) (summable_cost hx hb hxb) hq h1.summable
    ?_ hS
  rw [h1.tsum_eq, h2.tsum_eq, hE, hN]

/-! ## B. In a trap -/

/-- `x/(eˣ - 1) ≤ e^{-x/2}`. -/
theorem mul_bose_le {x : ℝ} (hx : 0 < x) : x * bose x ≤ exp (-(x / 2)) := by
  have h1 : x / 2 ≤ Real.sinh (x / 2) := Real.self_le_sinh_iff.2 (by linarith)
  rw [Real.sinh_eq] at h1
  have h2 : exp x = exp (x / 2) * exp (x / 2) := by rw [← Real.exp_add]; ring_nf
  have h3 : exp (-(x / 2)) * exp (x / 2) = 1 := by rw [← Real.exp_add]; simp
  rw [bose, mul_one_div, div_le_iff₀ (exp_sub_one_pos hx), h2]
  nlinarith

namespace HarmonicTrap

variable {d : ℕ} (T : HarmonicTrap d) (kB : BoltzmannConstant) {Θ μ : ℝ}

/-- `(Eₙ - μ)/k_BΘ` for the level `n` of the trap. -/
noncomputable def levelExponent (Θ μ : ℝ) : (Fin d → ℕ) → ℝ :=
  exponent T.energy (1 / (kB.val * Θ)) (μ / (kB.val * Θ))

theorem levelExponent_eq (Θ μ : ℝ) (n : Fin d → ℕ) :
    T.levelExponent kB Θ μ n = (T.energy n - μ) / (kB.val * Θ) := by
  rw [levelExponent, exponent]; ring

theorem levelExponent_eq_add (Θ μ : ℝ) (n : Fin d → ℕ) : T.levelExponent kB Θ μ n =
    excitation (T.spacing kB Θ) n + (T.groundEnergy - μ) / (kB.val * Θ) := by
  rw [levelExponent_eq, excitation_spacing]; ring

theorem levelExponent_pos (hΘ : 0 < Θ) (hμ : μ < T.groundEnergy) (n : Fin d → ℕ) :
    0 < T.levelExponent kB Θ μ n := by
  have h1 := excitation_nonneg (T.spacing_pos kB hΘ) n
  have h2 : 0 < (T.groundEnergy - μ) / (kB.val * Θ) :=
    div_pos (sub_pos.2 hμ) (mul_pos kB.pos hΘ)
  rw [levelExponent_eq_add]; linarith

/-- The Bose occupations of a trap have a finite sum in any dimension. -/
theorem summable_bose (hΘ : 0 < Θ) (hμ : μ < T.groundEnergy) :
    Summable fun n => bose (T.levelExponent kB Θ μ n) := by
  set δ := (T.groundEnergy - μ) / (kB.val * Θ) with hδ
  have hδ0 : 0 < δ := div_pos (sub_pos.2 hμ) (mul_pos kB.pos hΘ)
  have h := (hasSum_boltzmann (T.spacing_pos kB hΘ)).summable.mul_right (1 + bose δ)
  refine Summable.of_nonneg_of_le (fun n => (bose_pos (T.levelExponent_pos kB hΘ hμ n)).le)
    (fun n => ?_) h
  have hx := T.levelExponent_pos kB hΘ hμ n
  have he := excitation_nonneg (T.spacing_pos kB hΘ) n
  have h1 : δ ≤ T.levelExponent kB Θ μ n := by rw [levelExponent_eq_add]; linarith
  have h2 : bose (T.levelExponent kB Θ μ n) ≤ bose δ := by
    rcases h1.eq_or_lt with h3 | h3
    · rw [← h3]
    · exact (bose_lt_bose hδ0 h3).le
  have h3 : bose (T.levelExponent kB Θ μ n) =
      exp (-T.levelExponent kB Θ μ n) * (1 + bose (T.levelExponent kB Θ μ n)) := by
    rw [one_add_bose hx, ← mul_assoc, ← Real.exp_add]; simp
  rw [h3]
  have hb := bose_pos hx
  refine mul_le_mul (Real.exp_le_exp.2 ?_) (by linarith) (by linarith) (Real.exp_pos _).le
  rw [levelExponent_eq_add]; linarith

/-- The energy of a trapped Bose gas has a finite mean in any dimension. -/
theorem summable_mul_bose (hΘ : 0 < Θ) (hμ : μ < T.groundEnergy) :
    Summable fun n => T.levelExponent kB Θ μ n * bose (T.levelExponent kB Θ μ n) := by
  have hδ0 : 0 < (T.groundEnergy - μ) / (kB.val * Θ) :=
    div_pos (sub_pos.2 hμ) (mul_pos kB.pos hΘ)
  have h := (hasSum_boltz (T.spacing_pos kB hΘ) (k := 1 / 2) (by norm_num)).summable
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (T.levelExponent_pos kB hΘ hμ n).le
    (bose_pos (T.levelExponent_pos kB hΘ hμ n)).le) (fun n => ?_) h
  refine (mul_bose_le (T.levelExponent_pos kB hΘ hμ n)).trans (Real.exp_le_exp.2 ?_)
  rw [levelExponent_eq_add]; linarith

/-- **Maximum entropy in a trap.** Among all distributions over the states of the gas with the same
mean energy and mean number of atoms, the weights `e^{-(E - μN)/k_BΘ}/Z` have the largest entropy, and
only they do. -/
theorem entropy_le (hΘ : 0 < Θ) (hμ : μ < T.groundEnergy) {q : ((Fin d → ℕ) →₀ ℕ) → ℝ}
    (hq : IsProb q) (sE : Summable fun n => q n * cost T.energy n)
    (sN : Summable fun n => q n * (totalNumber n : ℝ))
    (hE : ∑' n, q n * cost T.energy n =
      ∑' n, gibbs (cost (T.levelExponent kB Θ μ)) n * cost T.energy n)
    (hN : ∑' n, q n * (totalNumber n : ℝ) =
      ∑' n, gibbs (cost (T.levelExponent kB Θ μ)) n * (totalNumber n : ℝ)) :
    entropy q ≤ entropy (gibbs (cost (T.levelExponent kB Θ μ))) ∧
      (entropy (gibbs (cost (T.levelExponent kB Θ μ))) ≤ entropy q →
        q = gibbs (cost (T.levelExponent kB Θ μ))) := by
  have hβ : 1 / (kB.val * Θ) ≠ 0 := (one_div_pos.2 (mul_pos kB.pos hΘ)).ne'
  have hx := T.levelExponent_pos kB hΘ hμ
  have hb := T.summable_bose kB hΘ hμ
  have hxb := T.summable_mul_bose kB hΘ hμ
  exact ⟨entropy_le_idealGas hβ hx hb hxb hq sE sN hE hN,
    eq_of_entropy_ge_idealGas hβ hx hb hxb hq sE sN hE hN⟩

/-- **The mean number of atoms** over these weights is the number `total` used for condensation in a
trap, at the fugacity `z = e^{(μ - E₀)/k_BΘ}`. -/
theorem hasSum_mean_number (hd : 2 ≤ d) (hΘ : 0 < Θ) (hμ : μ < T.groundEnergy) :
    HasSum (fun n : (Fin d → ℕ) →₀ ℕ =>
        gibbs (cost (T.levelExponent kB Θ μ)) n * (totalNumber n : ℝ))
      (total (T.spacing kB Θ) (exp ((μ - T.groundEnergy) / (kB.val * Θ)))) := by
  have h := hasSum_mean_totalNumber (T.levelExponent_pos kB hΘ hμ) (T.summable_bose kB hΘ hμ)
  have hz : exp ((μ - T.groundEnergy) / (kB.val * Θ)) < 1 :=
    Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos (by linarith) (mul_pos kB.pos hΘ))
  have h1 := hasSum_total hd (T.spacing_pos kB hΘ) (Real.exp_pos _).le hz
  have h2 : ∀ n, occupation (T.spacing kB Θ) (exp ((μ - T.groundEnergy) / (kB.val * Θ))) n =
      bose (T.levelExponent kB Θ μ n) := fun n => by
    rw [occupation_spacing, levelExponent_eq]
  rw [funext h2] at h1
  rwa [h1.tsum_eq] at h

end HarmonicTrap

/-! ## C. Physlib's canonical ensemble -/

section ensemble

open MeasureTheory

/-- Every set of states counts as measurable. -/
local instance occupationMeasurableSpace {κ : Type} : MeasurableSpace (κ →₀ ℕ) := ⊤

local instance {κ : Type} : DiscreteMeasurableSpace (κ →₀ ℕ) := ⟨fun _ => trivial⟩

/-- Physlib's canonical ensemble on the occupation numbers, for the energy `E - μN` and with every
state counted once. -/
noncomputable def grandCanonicalEnsemble {κ : Type} [Countable κ] (ε : κ → ℝ) (μ : ℝ) :
    CanonicalEnsemble (κ →₀ ℕ) where
  energy n := cost ε n - μ * totalNumber n
  dof := 0
  phaseSpaceunit := 1
  hPos := one_pos
  energy_measurable := Measurable.of_discrete
  μ := Measure.count

/-- **Its probabilities are the weights used here.** -/
theorem probability_eq_gibbs {κ : Type} [Countable κ] (kB : BoltzmannConstant) (Θ : Temperature)
    {ε : κ → ℝ} {μ : ℝ} (hx : ∀ i, 0 < exponent ε (Θ.β kB) (Θ.β kB * μ) i)
    (hb : Summable fun i => bose (exponent ε (Θ.β kB) (Θ.β kB * μ) i)) (n : κ →₀ ℕ) :
    (grandCanonicalEnsemble ε μ).probability kB Θ n =
      gibbs (cost (exponent ε (Θ.β kB) (Θ.β kB * μ))) n := by
  have h1 : ∀ n : κ →₀ ℕ, -(Θ.β kB : ℝ) * (grandCanonicalEnsemble ε μ).energy n =
      -cost (exponent ε (Θ.β kB) (Θ.β kB * μ)) n := fun n => by
    rw [cost_exponent]
    change -(Θ.β kB : ℝ) * (cost ε n - μ * totalNumber n) = _
    ring
  have h2 : (grandCanonicalEnsemble ε μ).mathematicalPartitionFunction kB Θ =
      partitionSum (cost (exponent ε (Θ.β kB) (Θ.β kB * μ))) := by
    rw [CanonicalEnsemble.mathematicalPartitionFunction_eq_integral]
    simp only [h1]
    change ∫ n, exp (-cost (exponent ε (Θ.β kB) (Θ.β kB * μ)) n) ∂Measure.count = _
    rw [integral_countable (integrable_count_iff.2 (summable_weight hx hb).norm)]
    simp [partitionSum, measureReal_def]
  rw [CanonicalEnsemble.probability, h1, h2, gibbs]

end ensemble

end PhyslibColdAtoms
