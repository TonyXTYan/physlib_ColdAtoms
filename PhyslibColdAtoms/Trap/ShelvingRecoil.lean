/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Trap.ShelvingTransport
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Dark survival under momentum changes

## Overview

Summing the unnormalised populations over all momentum labels leaves
only two direct routes out of the quiet dark population, incoherent
return and independent background. The detuning and the redistribution
of spontaneous emission can change the population that enters the
dark state, but this contribution is always nonnegative.

## Key results

* `mass_flow` gives conservation when both detector rates vanish.
* `dark_weight` bounds the remaining dark population at every time.
* `weight_quiet` identifies both terms of the dark population balance.

## Hypotheses

Start with a classical mixture of positive matrices. Only bright emission
and independent background register. The detector has fixed efficiency
during each live interval. The estimates allow arbitrary initial
momentum weights. No stationarity is assumed for the atom in flight.
-/

namespace PhyslibColdAtoms.Doppler.ShelvingMotion

open Matrix NormedSpace PhyslibQuantumMechanics.Lindblad
  PhyslibQuantumMechanics.AtomicPhysics.Shelving
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
noncomputable section

variable {σ : Type} [Fintype σ]
local notation "E" => σ → Mat
local notation "Op" => (σ → Mat) →L[ℂ] (σ → Mat)

/-- Total probability of the selected subensemble. -/
def mass : (E) →L[ℝ] ℝ :=
  ∑ i, (Complex.reCLM.comp
    ((traceLinearMap (Fin 3) ℂ ℂ).toContinuousLinearMap.restrictScalars ℝ)).comp
      (ContinuousLinearMap.proj i : (E) →L[ℝ] Mat)

/-- The total mass is the sum of the traces of all momentum blocks. -/
theorem mass_apply (x : E) : mass x = ∑ i, (x i).trace.re := by
  rw [mass, _root_.sum_apply]
  rfl

/-- Probability in all dark blocks, before conditioning. -/
def weight : (E) →L[ℝ] ℝ :=
  let entry : Mat →ₗ[ℂ] ℂ :=
    ⟨⟨fun A => A 2 2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  ∑ i, (Complex.reCLM.comp (entry.toContinuousLinearMap.restrictScalars ℝ)).comp
    (ContinuousLinearMap.proj i : (E) →L[ℝ] Mat)

/-- Add the dark populations of all momentum blocks. -/
theorem weight_apply (x : E) : weight x = ∑ i, dark (x i) := by
  unfold weight
  simp only [_root_.sum_apply]
  rfl

variable (P : Model σ) (Γ Δ Ω β κ η b : ℝ)

/-- An empty time interval leaves the ensemble unchanged. -/
@[simp] theorem flow_zero : flow P Γ Δ Ω β κ η b 0 = 1 := by
  have h {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (L : V →L[ℂ] V) :
      exp (((0:ℝ):ℂ) • L) = 1 := by simp
  exact h (quiet P Γ Δ Ω β κ η b)

private theorem evolve_deriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] (L : V →L[ℂ] V) (x : V) (t : ℝ) :
    HasDerivAt (fun s : ℝ => exp ((s : ℂ) • L) x) (L (exp ((t : ℂ) • L) x)) t := by
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℂ) L (t : ℂ)
  have e := (ContinuousLinearMap.apply ℂ V x).hasFDerivAt.comp_hasDerivAt (t : ℂ) h
  exact PhyslibQuantumMechanics.Dynamics.hasDerivAt_comp_ofReal e

/-- The momentum-resolved exponential solves the quiet evolution equation. -/
theorem flow_deriv (x : E) (t : ℝ) :
    HasDerivAt (fun s => flow P Γ Δ Ω β κ η b s x)
      (quiet P Γ Δ Ω β κ η b (flow P Γ Δ Ω β κ η b t x)) t := by
  exact evolve_deriv (quiet P Γ Δ Ω β κ η b) x t

/-- The no-count loss rate contains exactly the two observed channels. -/
theorem mass_quiet (x : E) :
    mass (quiet P Γ Δ Ω β κ η b x) =
      -η * (∑ i, brightRate Γ β (x i)) - b * mass x := by
  rw [mass_apply, ← Complex.re_sum, ← trace_sum, sum_quiet, trace_sum, Complex.re_sum,
    mass_apply, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [trace_sub, trace_sub, trace_generator, trace_smul, trace_smul,
    brightRate_trace Γ β κ]
  simp

private theorem mass_deriv (x : E) (t : ℝ) :
    HasDerivAt (fun s => mass (flow P Γ Δ Ω β κ η b s x))
      (mass (quiet P Γ Δ Ω β κ η b (flow P Γ Δ Ω β κ η b t x))) t := by
  exact mass.hasFDerivAt.comp_hasDerivAt t (flow_deriv P Γ Δ Ω β κ η b x t)

/-- Conservation through an unobserved gap, including all recoils. -/
theorem mass_flow (t : ℝ) (x : E) : mass (flow P Γ Δ Ω β κ 0 0 t x) = mass x := by
  have hd (s : ℝ) : HasDerivAt (fun u => mass (flow P Γ Δ Ω β κ 0 0 u x)) 0 s := by
    simpa only [mass_quiet, neg_zero, zero_mul, sub_zero] using
      mass_deriv P Γ Δ Ω β κ 0 0 x s
  have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simpa only [flow_zero, one_apply_eq_self] using h

variable {Γ β κ η b}

/-- Requiring silence over any nonnegative duration can only reduce the mass. -/
theorem mass_le {t : ℝ} (hΓ : 0 ≤ Γ) (hβ : β ∈ Set.Icc (0:ℝ) 1)
    (hη : η ∈ Set.Icc (0:ℝ) 1) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (κ : ℝ) {x : E} (hx : ∀ i, (x i).PosSemidef) :
    mass (flow P Γ Δ Ω β κ η b t x) ≤ mass x := by
  have hd := mass_deriv P Γ Δ Ω β κ η b x
  have hm := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (0:ℝ))
    (f := fun s => mass (flow P Γ Δ Ω β κ η b s x))
    (fun s _ => (hd s).continuousAt.continuousWithinAt)
    (fun s _ => (hd s).hasDerivWithinAt)
    (fun s hs => by
      have hp := flow_positive P Γ Δ Ω β κ b hη.2 (interior_subset hs) hx
      rw [mass_quiet, neg_mul, mass_apply]
      apply sub_nonpos.mpr
      refine le_trans (neg_nonpos.mpr (mul_nonneg hη.1 ?_)) (mul_nonneg hb ?_)
      · refine Finset.sum_nonneg fun i _ => ?_
        rw [brightRate_eq hΓ hβ]
        exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hβ.2) hΓ)
          ((hp i).diag_nonneg (i := 1)).1
      · exact Finset.sum_nonneg fun i _ => ((hp i).trace_nonneg).1)
  simpa only [flow_zero, one_apply_eq_self] using
    hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht

/-- Summing across labels eliminates recoil transport from the dark
balance. In particular, the direct loss is independent of η. -/
theorem weight_quiet (hΓ : 0 ≤ Γ) (hβ : β ∈ Set.Icc (0:ℝ) 1)
    (hκ : 0 ≤ κ) (η b : ℝ) (x : E) :
    weight (quiet P Γ Δ Ω β κ η b x) =
      β * Γ * (∑ i, (x i 1 1).re) - (κ + b) * weight x := by
  rw [weight_apply, weight_apply]
  unfold dark
  rw [← Complex.re_sum, ← Matrix.sum_apply, sum_quiet, Matrix.sum_apply, Complex.re_sum,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bright_reset hΓ hβ, Matrix.sub_apply, Matrix.sub_apply, generator_dark hΓ hβ hκ]
  simp only [Matrix.smul_apply, single_apply, show (0 : Fin 3) ≠ 2 by decide,
    false_and, ite_false, Complex.zero_re, Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul]
  ring

private theorem weight_deriv (Γ β κ η b : ℝ) (x : E) (t : ℝ) :
    HasDerivAt (fun s => weight (flow P Γ Δ Ω β κ η b s x))
      (weight (quiet P Γ Δ Ω β κ η b (flow P Γ Δ Ω β κ η b t x))) t := by
  exact weight.hasFDerivAt.comp_hasDerivAt t (flow_deriv P Γ Δ Ω β κ η b x t)

/-- A contribution from trajectories initially dark that neither
returned nor produced a background count by time T. -/
theorem dark_weight {T : ℝ} (hΓ : 0 ≤ Γ) (hβ : β ∈ Set.Icc (0:ℝ) 1)
    (hκ : 0 ≤ κ) (hη : η ≤ 1) (b : ℝ) (hT : 0 ≤ T)
    {x : E} (hx : ∀ i, (x i).PosSemidef) :
    weight x * Real.exp (-(κ+b)*T) ≤ weight (flow P Γ Δ Ω β κ η b T x) := by
  let y (t : ℝ) := flow P Γ Δ Ω β κ η b t x
  have hd (t : ℝ) : HasDerivAt (fun u => weight (y u) * Real.exp ((κ+b)*u))
      (β * Γ * (∑ i, (y t i 1 1).re) * Real.exp ((κ+b)*t)) t := by
    have h := weight_deriv P Δ Ω Γ β κ η b x t
    rw [weight_quiet P Δ Ω hΓ hβ hκ] at h
    have he := ((hasDerivAt_id' t).const_mul (κ+b)).exp
    unfold y
    convert h.mul he using 1
    ring
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0:ℝ))
    (f := fun u => weight (y u) * Real.exp ((κ+b)*u))
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).hasDerivWithinAt)
    (fun t ht => mul_nonneg (mul_nonneg (mul_nonneg hβ.1 hΓ)
      (Finset.sum_nonneg fun i _ => ((flow_positive P Γ Δ Ω β κ b hη
        (interior_subset ht) hx i).diag_nonneg (i := 1)).1)) (Real.exp_pos _).le)
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  simpa [y] using hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hT) hT

end
end PhyslibColdAtoms.Doppler.ShelvingMotion
