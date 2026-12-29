/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Trap.VAtom
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.LinearCombination

/-!
# The stationary density matrix for two distinct transitions

## Overview

The state order is ground, forward excited, backward excited. The
Hamiltonian drives both ground to excited transitions with the same
real coupling. Each excited level decays independently into the ground
level at unit rate. The recycling term puts the sum of the two excited
populations in the ground state. The loss term uses the projection onto
the excited subspace.

To check positivity consider an eigenvector of the stationary matrix.
The Hamiltonian commutator has zero expectation in that vector. If its
eigenvalue were negative, the positive recycling rate and the sign of
the loss term would force all three components of the vector to vanish.

## Key results

* `stationary_iff` relates the matrix equation to the eight real equations.
* `steady_generator` verifies the stationary matrix.
* `stationary_unique` proves uniqueness among Hermitian matrices of trace one.
* `density_trace` and `steady_pos` check trace and positivity.

## Hypotheses

Use the rotating-frame, independent-decay model in `VAtom`. Frequencies
are in units of the common decay rate. This calculation is stationary
and does not assume a particular time of approach to the steady state.
-/

namespace PhyslibColdAtoms.Doppler.VAtom

open Matrix
noncomputable section

/-- Hermitian matrix of trace one, with ground state first. -/
def density (ρ : Coords) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(↑(1 - ρ.p - ρ.q) : ℂ), ⟨ρ.x, ρ.y⟩, ⟨ρ.a, ρ.b⟩;
     ⟨ρ.x, -ρ.y⟩, ↑ρ.p, ⟨ρ.e, ρ.f⟩;
     ⟨ρ.a, -ρ.b⟩, ⟨ρ.e, -ρ.f⟩, ↑ρ.q]

/-- Two drives with equal matrix elements and opposite Doppler shifts. -/
def hamiltonian (g d u : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, ↑g, ↑g;
     ↑g, ↑(-(d - u)), 0;
     ↑g, 0, ↑(-(d + u))]

/-- Ground-state projection. -/
def ground : Matrix (Fin 3) (Fin 3) ℂ := !![1,0,0; 0,0,0; 0,0,0]

/-- Projection onto the two excited levels. -/
def excited : Matrix (Fin 3) (Fin 3) ℂ := !![0,0,0; 0,1,0; 0,0,1]

/-- Master equation with independent jumps from each excited state to
the common ground state. -/
def generator (g d u : ℝ) (A : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (-Complex.I) • (hamiltonian g d u * A - A * hamiltonian g d u) +
    (A 1 1 + A 2 2) • ground - (2 : ℂ)⁻¹ • (excited * A + A * excited)

/-- The ground population complements the two excited populations to unit trace. -/
theorem density_trace (ρ : Coords) : (density ρ).trace = 1 := by
  simp [density, Matrix.trace_fin_three]
  ring

/-- The conjugate entries built from real coordinates make the state Hermitian. -/
theorem density_hermitian (ρ : Coords) : (density ρ).IsHermitian := by
  unfold Matrix.IsHermitian
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [Matrix.conjTranspose_apply, density]

private theorem generation (g d u : ℝ) (ρ : Coords) :
    generator g d u (density ρ) =
    let p := 2 * g * ρ.y - ρ.p
    let q := 2 * g * ρ.b - ρ.q
    let x := (d - u) * ρ.y - g * ρ.f - ρ.x / 2
    let y := g * (1 - 2 * ρ.p - ρ.q - ρ.e) - (d - u) * ρ.x - ρ.y / 2
    let a := (d + u) * ρ.b + g * ρ.f - ρ.a / 2
    let b := g * (1 - ρ.p - 2 * ρ.q - ρ.e) - (d + u) * ρ.a - ρ.b / 2
    let e := g * (ρ.y + ρ.b) + 2 * u * ρ.f - ρ.e
    let f := g * (ρ.x - ρ.a) - 2 * u * ρ.e - ρ.f
    !![↑(-p - q), ⟨x, y⟩, ⟨a, b⟩;
       ⟨x, -y⟩, ↑p, ⟨e, f⟩;
       ⟨a, -b⟩, ⟨e, -f⟩, ↑q] := by
  rw [generator, show (2 : ℂ)⁻¹ = ↑((2 : ℝ)⁻¹) by simp]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [density, ground, excited, hamiltonian] <;> ring

/-- The real optical Bloch equations are precisely stationarity. -/
theorem stationary_iff (g d u : ℝ) (ρ : Coords) :
    Stationary g d u ρ ↔ generator g d u (density ρ) = 0 := by
  rw [generation]
  constructor
  · intro h
    have hx := h.geP
    have ha := h.geQ
    have hy := h.imP
    have hb := h.imQ
    have hp := h.popP
    have hq := h.popQ
    have he := h.ee
    have hf := h.imE
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp <;> linarith
  · intro h
    have entry (i j : Fin 3) := congrFun (congrFun h i) j
    have hp := congrArg Complex.re (entry 1 1)
    have hq := congrArg Complex.re (entry 2 2)
    have hx := congrArg Complex.re (entry 0 1)
    have hy := congrArg Complex.im (entry 0 1)
    have ha := congrArg Complex.re (entry 0 2)
    have hb := congrArg Complex.im (entry 0 2)
    have he := congrArg Complex.re (entry 1 2)
    have hf := congrArg Complex.im (entry 1 2)
    simp at hp hq hx hy ha hb he hf
    exact ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩,
      by linarith, by linarith, by linarith⟩

/-- The explicit matrix solves the stationary master equation. -/
theorem steady_generator {g : ℝ} (hg : 0 < g) (d u : ℝ) :
    generator g d u (density (steady g d u)) = 0 :=
  (stationary_iff g d u _).mp (steady_solves hg d u)

open scoped ComplexOrder

private theorem eigen_balance {A : Matrix (Fin 3) (Fin 3) ℂ} {g d u θ : ℝ}
    (ha : A.IsHermitian) (hs : generator g d u A = 0)
    {v : Fin 3 → ℂ} (hv : A *ᵥ v = θ • v) :
    (A 1 1 + A 2 2) * (star v ⬝ᵥ ground *ᵥ v) = θ • (star v ⬝ᵥ excited *ᵥ v) := by
  have vl : star v ᵥ* A = θ • star v := by
    simpa only [star_mulVec, ha.eq, star_smul, star_trivial] using congrArg star hv
  have hr (B : Matrix (Fin 3) (Fin 3) ℂ) :
      star v ⬝ᵥ (B * A) *ᵥ v = θ • (star v ⬝ᵥ B *ᵥ v) := by
    rw [← mulVec_mulVec, hv, mulVec_smul, dotProduct_smul]
  have hl (B : Matrix (Fin 3) (Fin 3) ℂ) :
      star v ⬝ᵥ (A * B) *ᵥ v = θ • (star v ⬝ᵥ B *ᵥ v) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vl, smul_dotProduct]
  have h := congrArg (fun M => star v ⬝ᵥ M *ᵥ v) hs
  simp only [generator, sub_mulVec, add_mulVec, smul_mulVec, dotProduct_sub,
    dotProduct_add, dotProduct_smul, hr, hl, sub_self,
    zero_mulVec, dotProduct_zero, smul_eq_mul] at h
  linear_combination h

private theorem projections (v : Fin 3 → ℂ) :
    star v ⬝ᵥ ground *ᵥ v = ↑‖v 0‖ ^ 2 ∧
    star v ⬝ᵥ excited *ᵥ v = ↑‖v 1‖ ^ 2 + ↑‖v 2‖ ^ 2 := by
  simp [ground, excited, mulVec, dotProduct, Fin.sum_univ_three, Complex.conj_mul']

/-- The stationary solution is a positive semidefinite matrix. -/
theorem steady_pos {g : ℝ} (hg : 0 < g) (d u : ℝ) :
    (density (steady g d u)).PosSemidef := by
  let ρ := steady g d u
  have hP : 0 < ρ.p + ρ.q := by
    rw [(populations hg (steady_solves hg d u)).1]
    unfold total
    exact div_pos (by positivity) (denominator_pos (by positivity) d u)
  have hH := density_hermitian ρ
  rw [hH.posSemidef_iff_eigenvalues_nonneg]
  intro i
  let v := (hH.eigenvectorBasis i).ofLp
  let θ := hH.eigenvalues i
  have hv : v ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 (hH.eigenvectorBasis.orthonormal.ne_zero i)
  have he := eigen_balance hH (steady_generator hg d u) (hH.mulVec_eigenvectorBasis i)
  rw [(projections v).1, (projections v).2] at he
  have eq : (ρ.p + ρ.q) * ‖v 0‖ ^ 2 = θ * (‖v 1‖ ^ 2 + ‖v 2‖ ^ 2) := by
    change ((ρ.p : ℂ) + (ρ.q : ℂ)) * _ = θ • _ at he
    rw [← Complex.ofReal_add, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
      ← Complex.ofReal_add] at he
    simpa only [Complex.re_ofReal_mul, Complex.ofReal_re, Complex.smul_re, smul_eq_mul] using
      congrArg Complex.re he
  change 0 ≤ θ
  by_contra! hn
  have hz : ‖v 1‖ ^ 2 + ‖v 2‖ ^ 2 = 0 := by
    by_contra hp
    have : 0 < ‖v 1‖ ^ 2 + ‖v 2‖ ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hp)
    exact (not_lt.mpr (by positivity : 0 ≤ (ρ.p + ρ.q) * ‖v 0‖ ^ 2))
      (eq.trans_lt (mul_neg_of_neg_of_pos hn this))
  rw [hz, mul_zero] at eq
  have h₀ : v 0 = 0 := by simpa using (mul_eq_zero.mp eq).resolve_left hP.ne'
  have h₁ : v 1 = 0 := by simpa using (show ‖v 1‖ ^ 2 = 0 by nlinarith [sq_nonneg ‖v 2‖])
  have h₂ : v 2 = 0 := by simpa [h₁] using hz
  apply hv
  funext j
  fin_cases j <;> assumption

private theorem coordinates {A : Matrix (Fin 3) (Fin 3) ℂ}
    (ha : A.IsHermitian) (ht : A.trace = 1) : ∃ ρ : Coords, density ρ = A := by
  have adj (i j : Fin 3) : (starRingEnd ℂ) (A i j) = A j i := by
    simpa using congrFun (congrFun ha.eq j) i
  have diag (i : Fin 3) : (A i i).im = 0 := by
    have he := congrArg Complex.im (adj i i)
    simp only [Complex.conj_im] at he
    linarith
  have ht' := congrArg Complex.re ht
  simp [Matrix.trace_fin_three] at ht'
  refine ⟨⟨(A 1 1).re, (A 2 2).re, (A 0 1).re, (A 0 1).im, (A 0 2).re,
    (A 0 2).im, (A 1 2).re, (A 1 2).im⟩, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [density, diag]
  all_goals try linarith
  all_goals simp [← adj 0 1, ← adj 0 2, ← adj 1 2]

/-- The displayed solution is the only trace-one Hermitian stationary
matrix. The uniqueness statement does not require positivity as input. -/
theorem stationary_unique {g d u : ℝ} (hg : 0 < g)
    {A : Matrix (Fin 3) (Fin 3) ℂ} (ha : A.IsHermitian) (ht : A.trace = 1)
    (hs : generator g d u A = 0) : A = density (steady g d u) := by
  obtain ⟨ρ, rfl⟩ := coordinates ha ht
  exact congrArg density (steady_unique hg ((stationary_iff _ _ _ _).mpr hs))

end
end PhyslibColdAtoms.Doppler.VAtom
