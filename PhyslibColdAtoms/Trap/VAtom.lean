/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A moving atom between two beams on distinct transitions

## Overview

Consider one ground level and two excited levels. Opposing beams couple
the ground level to a different excited level each. The common decay
rate `Γ` sets the frequency unit, `d = Δ/Γ` is the laser detuning and
`u = kv/Γ` the signed Doppler shift. In the rotating frame the diagonal
energies are `0, -(d-u), -(d+u)` in units of `ħΓ`. Each coupling is
`g = Ω/(2Γ)`. The two decay channels are independent.

The stationary optical Bloch equations determine eight real coordinates.
Eliminating five leaves a three by three system for the total excited
population, the difference of the populations and the imaginary part
of the coherence between the excited states. Its determinant is a sum
of nonnegative terms with a strictly positive first term at all speeds.

## Key results

* `denominator_pos` proves the reduced system is nonsingular.
* `steady_solves` constructs the stationary coordinates.
* `steady_unique` identifies every solution, including the excited-state
  coherence.
* `populations` gives the sum and difference of the excited populations
  of every stationary solution.

## Hypotheses

Assume prescribed velocity, equal positive real couplings, independent
decay only to the common ground state, and the rotating-wave and
stationary approximations. The optical Bloch equations are specified
by `Stationary`. This is a two-beam, three-level model, separate from
the six-beam force model.
-/

namespace PhyslibColdAtoms.Doppler.VAtom

open Matrix
noncomputable section

/-- Real coordinates of the Hermitian, trace-one matrix. The excited
populations are `p,q`. The upper off-diagonal entries in row order are
`x+i y`, `a+i b` and `e+i f`. -/
@[ext] structure Coords where
  p : ℝ
  q : ℝ
  x : ℝ
  y : ℝ
  a : ℝ
  b : ℝ
  e : ℝ
  f : ℝ

/-- Two coordinate records agree when all eight real entries agree. -/
add_decl_doc Coords.ext

/-- Equality of coordinate records is equivalent to equality of their eight entries. -/
add_decl_doc Coords.ext_iff

/-- Population equations and the real parts of the coherence equations. -/
structure RealParts (g d u : ℝ) (ρ : Coords) : Prop where
  popP : ρ.p = 2 * g * ρ.y
  popQ : ρ.q = 2 * g * ρ.b
  geP : ρ.x = 2 * ((d - u) * ρ.y - g * ρ.f)
  geQ : ρ.a = 2 * ((d + u) * ρ.b + g * ρ.f)
  ee : ρ.e = g * (ρ.y + ρ.b) + 2 * u * ρ.f

/-- All eight real optical Bloch equations at stationarity. -/
structure Stationary (g d u : ℝ) (ρ : Coords) : Prop extends RealParts g d u ρ where
  imP : ρ.y = 2 * (g * (1 - 2 * ρ.p - ρ.q - ρ.e) - (d - u) * ρ.x)
  imQ : ρ.b = 2 * (g * (1 - ρ.p - 2 * ρ.q - ρ.e) - (d + u) * ρ.a)
  imE : ρ.f = g * (ρ.x - ρ.a) - 2 * u * ρ.e

/-- `r = 4g²` is half of one beam's saturation parameter. -/
def denominator (r d u : ℝ) : ℝ :=
  (1 + 4 * u ^ 2) * (1 + 4 * (d - u) ^ 2) * (1 + 4 * (d + u) ^ 2) +
  2 * r * (1 + 4 * u ^ 2) * (12 * d ^ 2 + 4 * u ^ 2 + 3) +
  r ^ 2 * (4 * d ^ 2 + 20 * u ^ 2 + 9) + 4 * r ^ 3

/-- The stationary denominator is positive even at coincident resonances. -/
theorem denominator_pos {r : ℝ} (hr : 0 ≤ r) (d u : ℝ) : 0 < denominator r d u := by
  unfold denominator
  positivity

/-- Total stationary excited population. -/
def total (r d u : ℝ) : ℝ :=
  2 * r * ((1 + r + 4 * u ^ 2) ^ 2 + 4 * d ^ 2 * (1 + 4 * u ^ 2)) / denominator r d u

/-- Difference of the stationary excited populations, or dimensionless
radiation force measured in units of `ħkΓ`. -/
def imbalance (r d u : ℝ) : ℝ :=
  16 * d * r * u * (1 + 4 * u ^ 2) / denominator r d u

/-- Imaginary part of the stationary coherence between the excited levels. -/
def coherence (r d u : ℝ) : ℝ :=
  -4 * r * u * (1 + r + 4 * u ^ 2) / denominator r d u

/-- Coefficients in the reduced stationary equations. -/
def reducedMatrix (r d u : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 + 4 * r + 4 * d ^ 2 + 4 * u ^ 2, -8 * d * u, 8 * r * u;
    -8 * d * u, 1 + r + 4 * d ^ 2 + 4 * u ^ 2, -4 * r * d;
    2 * u, -d, 1 + r + 4 * u ^ 2]

/-- The reduced stationary system has the displayed denominator as its determinant. -/
theorem reduced_det (r d u : ℝ) : (reducedMatrix r d u).det = denominator r d u := by
  simp [reducedMatrix, Matrix.det_fin_three, denominator]
  ring

private def Reduced (r d u P Z f : ℝ) : Prop :=
  (1 + 4 * r + 4 * d ^ 2 + 4 * u ^ 2) * P - 8 * d * u * Z + 8 * r * u * f = 2 * r ∧
  -8 * d * u * P + (1 + r + 4 * d ^ 2 + 4 * u ^ 2) * Z - 4 * r * d * f = 0 ∧
  2 * u * P - d * Z + (1 + r + 4 * u ^ 2) * f = 0

private theorem Reduced.matrix {r d u P Z f : ℝ} (h : Reduced r d u P Z f) :
    reducedMatrix r d u *ᵥ ![P, Z, f] = ![2 * r, 0, 0] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, reducedMatrix]
  · linarith [h.1]
  · linarith [h.2.1]
  · linarith [h.2.2]

private theorem reduced_solution {r : ℝ} (hr : 0 ≤ r) (d u : ℝ) :
    Reduced r d u (total r d u) (imbalance r d u) (coherence r d u) := by
  have hd := (denominator_pos hr d u).ne'
  unfold Reduced total imbalance coherence
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    unfold denominator
    ring
  · field_simp
    ring
  · field_simp
    ring

private theorem reduced_iff {g d u : ℝ} (hg : 0 < g) {ρ : Coords} (h : RealParts g d u ρ) :
    Reduced (4 * g ^ 2) d u (ρ.p + ρ.q) (ρ.p - ρ.q) ρ.f ↔ Stationary g d u ρ := by
  let A := ρ.y - 2 * (g * (1 - 2 * ρ.p - ρ.q - ρ.e) - (d - u) * ρ.x)
  let B := ρ.b - 2 * (g * (1 - ρ.p - 2 * ρ.q - ρ.e) - (d + u) * ρ.a)
  have ha :
      (1 + 4 * (4 * g ^ 2) + 4 * d ^ 2 + 4 * u ^ 2) * (ρ.p + ρ.q) -
        8 * d * u * (ρ.p - ρ.q) + 8 * (4 * g ^ 2) * u * ρ.f =
        2 * (4 * g ^ 2) + 2 * g * (A + B) := by
    unfold A B
    rw [h.popP, h.popQ, h.geP, h.geQ, h.ee]
    ring
  have hb :
      -8 * d * u * (ρ.p + ρ.q) + (1 + 4 * g ^ 2 + 4 * d ^ 2 + 4 * u ^ 2) * (ρ.p - ρ.q) -
        4 * (4 * g ^ 2) * d * ρ.f = 2 * g * (A - B) := by
    unfold A B
    rw [h.popP, h.popQ, h.geP, h.geQ, h.ee]
    ring
  have hf : 2 * u * (ρ.p + ρ.q) - d * (ρ.p - ρ.q) + (1 + 4 * g ^ 2 + 4 * u ^ 2) * ρ.f =
      ρ.f - (g * (ρ.x - ρ.a) - 2 * u * ρ.e) := by
    rw [h.popP, h.popQ, h.geP, h.geQ, h.ee]
    ring
  rw [Reduced, ha, hb, hf]
  constructor
  · rintro ⟨hp, hq, he⟩
    have hp' : A + B = 0 := by
      apply (mul_eq_zero.mp (show 2 * g * (A + B) = 0 by linarith)).resolve_left
      positivity
    have hq' := (mul_eq_zero.mp hq).resolve_left (by positivity)
    exact ⟨h, sub_eq_zero.mp (show A = 0 by linarith),
      sub_eq_zero.mp (show B = 0 by linarith), sub_eq_zero.mp he⟩
  · intro H
    have hp : A = 0 := sub_eq_zero.mpr H.imP
    have hq : B = 0 := sub_eq_zero.mpr H.imQ
    simp [hp, hq, H.imE]

/-- Solve for all stationary coordinates from the total and difference
of populations and the excited-state coherence. -/
def steady (g d u : ℝ) : Coords :=
  let r := 4 * g ^ 2
  let p := (total r d u + imbalance r d u) / 2
  let q := (total r d u - imbalance r d u) / 2
  let f := coherence r d u
  let y := p / (2 * g)
  let b := q / (2 * g)
  ⟨p, q, 2 * ((d - u) * y - g * f), y, 2 * ((d + u) * b + g * f), b,
    g * (y + b) + 2 * u * f, f⟩

/-- The proposed coordinates solve all eight real equations. -/
theorem steady_solves {g : ℝ} (hg : 0 < g) (d u : ℝ) :
    Stationary g d u (steady g d u) := by
  have h : RealParts g d u (steady g d u) := by
    refine ⟨?_, ?_, rfl, rfl, rfl⟩ <;> unfold steady <;> dsimp <;> field_simp
  apply (reduced_iff hg h).mp
  simp only [steady]
  rw [show ∀ a b : ℝ, (a + b) / 2 + (a - b) / 2 = a by intros; ring,
      show ∀ a b : ℝ, (a + b) / 2 - (a - b) / 2 = b by intros; ring]
  exact reduced_solution (by positivity) d u

/-- Any stationary solution has the same two count rates and coherence. -/
theorem populations {g d u : ℝ} (hg : 0 < g) {ρ : Coords} (h : Stationary g d u ρ) :
    ρ.p + ρ.q = total (4 * g ^ 2) d u ∧ ρ.p - ρ.q = imbalance (4 * g ^ 2) d u ∧
    ρ.f = coherence (4 * g ^ 2) d u := by
  have h₁ := ((reduced_iff hg h.toRealParts).mpr h).matrix
  have h₂ := (reduced_solution (by positivity : 0 ≤ 4 * g ^ 2) d u).matrix
  have hd : (reducedMatrix (4 * g ^ 2) d u).det ≠ 0 := by
    rw [reduced_det]
    exact (denominator_pos (by positivity) d u).ne'
  have he := Matrix.mulVec_injective_of_det_ne_zero hd (h₁.trans h₂.symm)
  exact ⟨congrFun he 0, congrFun he 1, congrFun he 2⟩

/-- The steady state is unique in the trace-one Hermitian coordinates. -/
theorem steady_unique {g d u : ℝ} (hg : 0 < g) {ρ : Coords} (h : Stationary g d u ρ) :
    ρ = steady g d u := by
  let σ := steady g d u
  have H := steady_solves hg d u
  obtain ⟨h₁, h₂, h₃⟩ := populations hg h
  obtain ⟨H₁, H₂, H₃⟩ := populations hg H
  have hp : ρ.p = σ.p := by unfold σ; linarith
  have hq : ρ.q = σ.q := by unfold σ; linarith
  have hf : ρ.f = σ.f := h₃.trans H₃.symm
  have hy : ρ.y = σ.y := mul_left_cancel₀ (by positivity : 2 * g ≠ 0)
    (h.popP.symm.trans (hp.trans H.popP))
  have hb : ρ.b = σ.b := mul_left_cancel₀ (by positivity : 2 * g ≠ 0)
    (h.popQ.symm.trans (hq.trans H.popQ))
  exact Coords.ext hp hq (by rw [h.geP, H.geP, hy, hf]) hy
    (by rw [h.geQ, H.geQ, hb, hf]) hb (by rw [h.ee, H.ee, hy, hb, hf]) hf

end
end PhyslibColdAtoms.Doppler.VAtom
