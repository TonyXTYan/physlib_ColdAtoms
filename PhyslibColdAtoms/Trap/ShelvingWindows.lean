/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Trap.ShelvingRecoil

/-!
# A two-gate record with shelving and momentum transfer

## Overview

The gap between live intervals propagates the whole ensemble. No
preparation is repeated between gates. Recoil can alter the detuning
and subsequent excitation after any bright, leakage or return event.

## Key results

* `pair_bound` charges return over the whole observation and background
  only during the two live gates.
* `benchmark_stationary` starts in the internal stationary state at
  the nominal detuning with a specified momentum label. It gives a
  lower bound uniform in the three recoil laws.

## Hypotheses

Only the bright channel is detected. The detector has fixed efficiency
in each live gate with independent Poisson background of constant rate.
The benchmark uses 20, 10 and 20 lifetimes for the three intervals.
It places no stationarity condition on the moving atom after preparation.
-/

namespace PhyslibColdAtoms.Doppler.ShelvingMotion

open Matrix PhyslibQuantumMechanics.AtomicPhysics.Shelving
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
noncomputable section

variable {σ : Type} [Fintype σ]
local notation "E" => σ → Mat

/-- Conditional state for two empty windows of duration T and U
separated by an unobserved gap of duration G. -/
def pair (P : Model σ) (Γ Δ Ω β κ η b T G U : ℝ) (x : E) : E :=
  flow P Γ Δ Ω β κ η b U (flow P Γ Δ Ω β κ 0 0 G (flow P Γ Δ Ω β κ η b T x))

variable (P : Model σ) (Δ Ω : ℝ) {Γ β κ η T U G : ℝ}

/-- Any initially dark population that never returned and saw no
background ensures a silent record, irrespective of subsequent recoil. -/
theorem pair_bound (hΓ : 0 ≤ Γ) (hβ : β ∈ Set.Icc (0:ℝ) 1)
    (hκ : 0 ≤ κ) (hη : η ≤ 1) (b : ℝ)
    (hT : 0 ≤ T) (hG : 0 ≤ G) (hU : 0 ≤ U)
    {x : E} (hx : ∀ i, (x i).PosSemidef) :
    weight x * Real.exp (-κ * (T+G+U) - b * (T+U)) ≤
      mass (pair P Γ Δ Ω β κ η b T G U x) := by
  have hp := flow_positive P Γ Δ Ω β κ b hη hT hx
  have hg := flow_positive P Γ Δ Ω β κ 0 zero_le_one hG hp
  have hl := flow_positive P Γ Δ Ω β κ b hη hU hg
  have h₁ := dark_weight P Δ Ω hΓ hβ hκ hη b hT hx
  have h₂ := dark_weight P Δ Ω hΓ hβ hκ zero_le_one 0 hG hp
  have h₃ := dark_weight P Δ Ω hΓ hβ hκ hη b hU hg
  rw [show -κ * (T+G+U) - b * (T+U) =
    (-(κ+b)*T + -(κ+0)*G) + -(κ+b)*U by ring, Real.exp_add,
    Real.exp_add, ← mul_assoc, ← mul_assoc]
  refine ((mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le).trans h₂)
    (Real.exp_pos _).le).trans h₃).trans ?_
  rw [mass_apply, weight_apply]
  exact Finset.sum_le_sum fun i _ => dark_le_trace (hl i)

/-- Unit linewidth, one per cent leakage, return and background. -/
def empty (P : Model σ) (Δ Ω η : ℝ) (x : E) : E :=
  pair P 1 Δ Ω (1/100) (1/100) η (1/100) 20 10 20 x

/-- Uniform lower bound for all detunings and Rabi frequencies,
provided the initial dark weight is 25/99. -/
theorem benchmark (η : ℝ) (hη : η ≤ 1) {x : E} (hx : ∀ i, (x i).PosSemidef)
    (hd : ∑ i, dark (x i) = 25/99) :
    10261/100000 < mass (empty P Δ Ω η x) := by
  have hb : (1:ℝ)/100 ∈ Set.Icc (0:ℝ) 1 := by norm_num
  refine lt_of_lt_of_le ?_ (pair_bound P Δ Ω zero_le_one hb
    (by norm_num : (0:ℝ) ≤ 1/100) hη (1/100)
    (by norm_num : (0:ℝ) ≤ 20) (by norm_num : (0:ℝ) ≤ 10)
    (by norm_num : (0:ℝ) ≤ 20) hx)
  rw [weight_apply, hd, show -(1/100:ℝ) * (20+10+20) - 1/100 * (20+20) =
    1/10-1 by norm_num, Real.exp_sub, ← mul_div_assoc, lt_div_iff₀ (Real.exp_pos _)]
  rw [show (1:ℝ)/10 = (↑(10 : ℕ) : ℝ)*(1/100) by norm_num, Real.exp_nat_mul]
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/100+1)
    (Real.add_one_le_exp (1/100)) 10
  linarith only [Real.exp_one_lt_d9, he]

variable [DecidableEq σ]

/-- Internal state prepared at the nominal detuning, concentrated at i. -/
def initial (i : σ) (Ω : ℝ) : E := fun j =>
  if j = i then stationary 1 (-1/2) Ω (1/100) (1/100) else 0

omit [Fintype σ] in
/-- Localising the stationary internal state preserves positivity. -/
theorem initial_positive (i : σ) (Ω : ℝ) : ∀ j, (initial i Ω j).PosSemidef := by
  intro j
  unfold initial
  split
  · exact stationary_posSemidef zero_lt_one (by norm_num) (by norm_num) _ _
  · exact PosSemidef.zero

/-- The prepared ensemble has unit trace. -/
theorem initial_mass (i : σ) (Ω : ℝ) : mass (initial i Ω) = 1 := by
  rw [mass_apply]
  simp [initial, apply_ite Matrix.trace, apply_ite Complex.re, stationary_trace]

/-- A stationary internal preparation gives a uniform silence bound over all recoil tables. -/
theorem benchmark_stationary (i : σ) {Ω : ℝ} (hΩ : Ω^2 = 25/12) (hη : η ≤ 1) :
    10261/100000 < mass (empty P (-1/2) Ω η (initial i Ω)) := by
  apply benchmark P (-1/2) Ω η hη (initial_positive i Ω)
  have h := (PhyslibQuantumMechanics.AtomicPhysics.Shelving.benchmark hΩ).2
  simpa [initial, apply_ite dark, show dark 0 = 0 by simp [dark]] using h

/-- The two live gates with the intervening gap give at most unit mass. -/
theorem mass_empty_le_one (i : σ) (hη : η ∈ Set.Icc (0:ℝ) 1) :
    mass (empty P Δ Ω η (initial i Ω)) ≤ 1 := by
  have hb : (1:ℝ)/100 ∈ Set.Icc (0:ℝ) 1 := by norm_num
  have ht : (0:ℝ) ≤ 20 := by norm_num
  have hg : (0:ℝ) ≤ 10 := by norm_num
  have hp := flow_positive P 1 Δ Ω (1/100) (1/100) (1/100) hη.2 ht (initial_positive i Ω)
  have hq := flow_positive P 1 Δ Ω (1/100) (1/100) 0 zero_le_one hg hp
  refine (mass_le P Δ Ω zero_le_one hb hη hb.1 ht (1/100) hq).trans ?_
  rw [mass_flow]
  exact (mass_le P Δ Ω zero_le_one hb hη hb.1 ht (1/100) (initial_positive i Ω)).trans_eq
    (initial_mass i Ω)

end
end PhyslibColdAtoms.Doppler.ShelvingMotion
