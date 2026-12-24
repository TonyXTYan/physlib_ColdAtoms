/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Lagrange

/-!
# A classical field on finitely many modes

## Overview

Below an energy cutoff the strongly occupied modes of a Bose gas are simulated as a classical field
`ψ = ∑ₖ cₖ φₖ`, the **projected Gross-Pitaevskii equation**. The interaction is computed on a grid
of nodes `q` with weights `w q`. This file proves that the equation on the computer, cutoff and grid
included, conserves the number of atoms and its own energy exactly in continuous time, **however
coarse the grid is**. The reason is that the force is the exact derivative of the energy on the
same grid, and the projection drops out because `c` never leaves the modes.

It also proves when the grid makes no error at all: Gauss nodes integrate products of modes exactly
as soon as there are enough of them.

## Key results

* `number_conserved`, `energy_conserved` : for every cutoff, grid, set of weights and potential.
* `hasDerivAt_energy` : `dE/dt = 2 Re ∑ₖ conj(Fₖ) ċₖ` along any path, so `Fₖ = ∂E/∂conj(cₖ)`.
* `gauss_exact` : `n` nodes that are the zeros of an orthogonal polynomial integrate every
  polynomial of degree below `2n`.
* `gauss_exact_four`, `gauss_exact_six` : with modes of degree below `m`, `2m` nodes per axis are
  enough for four mode functions (the interaction) and `3m` for six (three-body terms).

Units with `ħ = 1`. What a finite time step does to these laws is in
`PhyslibColdAtoms.Simulation.SplitStep`.
-/

namespace PhyslibColdAtoms.Simulation

open Finset Complex ComplexConjugate

/-- The equation on the computer: energies `E` of the modes, `B q k` the value of mode `k` at node
`q`, weights `w`, a potential `V` at the nodes, and the coupling `g`. -/
structure FieldModel (K Q : Type*) where
  E : K → ℝ
  B : Q → K → ℂ
  w : Q → ℝ
  V : Q → ℝ
  g : ℝ

namespace FieldModel

variable {K Q : Type*} [Fintype K] [Fintype Q] (F : FieldModel K Q)

/-- The field at a node. -/
def ψ (c : K → ℂ) (q : Q) : ℂ := ∑ k, F.B q k * c k

/-- Number of atoms. -/
noncomputable def number (c : K → ℂ) : ℝ := ∑ k, ‖c k‖ ^ 2

/-- Energy, as the program sums it. -/
noncomputable def energy (c : K → ℂ) : ℝ :=
  ∑ k, F.E k * ‖c k‖ ^ 2 +
    ∑ q, F.w q * (F.V q * ‖F.ψ c q‖ ^ 2 + F.g / 2 * (‖F.ψ c q‖ ^ 2) ^ 2)

/-- Right-hand side of `i ċₖ = Fₖ`: the projection onto the modes is the sum over the nodes. -/
noncomputable def force (c : K → ℂ) (k : K) : ℂ :=
  F.E k * c k + ∑ q, F.w q * conj (F.B q k) * ((F.V q + F.g * ‖F.ψ c q‖ ^ 2 : ℝ) * F.ψ c q)

/-- For every vector `d`, `∑ₖ conj(dₖ) Fₖ` in terms of the fields at the nodes. -/
theorem sum_conj_mul_force (c d : K → ℂ) :
    ∑ k, conj (d k) * F.force c k = ∑ k, (F.E k : ℂ) * (conj (d k) * c k) +
      ∑ q, (F.w q : ℂ) * ((F.V q + F.g * ‖F.ψ c q‖ ^ 2 : ℝ) * (conj (F.ψ d q) * F.ψ c q)) := by
  simp only [force, mul_add, sum_add_distrib]
  congr 1
  · exact sum_congr rfl fun k _ => by ring
  · simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [show conj (F.ψ d q) = ∑ k, conj (F.B q k) * conj (d k) by simp [ψ, map_sum]]
    rw [sum_mul, mul_sum, mul_sum]
    exact sum_congr rfl fun k _ => by ring

private theorem hasDerivAt_normSq {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun s => ‖f s‖ ^ 2) (2 * (conj (f t) * f').re) t := by
  have := h.norm_sq
  rwa [Complex.inner, mul_comm f'] at this

theorem hasDerivAt_ψ {c : ℝ → K → ℂ} {c' : K → ℂ} {t : ℝ}
    (h : ∀ k, HasDerivAt (fun s => c s k) (c' k) t) (q : Q) :
    HasDerivAt (fun s => F.ψ (c s) q) (F.ψ c' q) t :=
  HasDerivAt.fun_sum fun k _ => (h k).const_mul (F.B q k)

/-- **The force is the derivative of the energy**: `dE/dt = 2 Re ∑ₖ conj(ċₖ) Fₖ`. -/
theorem hasDerivAt_energy {c : ℝ → K → ℂ} {c' : K → ℂ} {t : ℝ}
    (h : ∀ k, HasDerivAt (fun s => c s k) (c' k) t) :
    HasDerivAt (fun s => F.energy (c s)) (2 * (∑ k, conj (c' k) * F.force (c t) k).re) t := by
  have h1 : HasDerivAt (fun s => ∑ k, F.E k * ‖c s k‖ ^ 2)
      (∑ k, F.E k * (2 * (conj (c t k) * c' k).re)) t :=
    HasDerivAt.fun_sum fun k _ => (hasDerivAt_normSq (h k)).const_mul (F.E k)
  have h2 : HasDerivAt (fun s => ∑ q, F.w q * (F.V q * ‖F.ψ (c s) q‖ ^ 2 +
        F.g / 2 * (‖F.ψ (c s) q‖ ^ 2) ^ 2))
      (∑ q, F.w q * (F.V q * (2 * (conj (F.ψ (c t) q) * F.ψ c' q).re) +
        F.g / 2 * (2 * ‖F.ψ (c t) q‖ ^ 2 * (2 * (conj (F.ψ (c t) q) * F.ψ c' q).re)))) t := by
    refine HasDerivAt.fun_sum fun q _ => ?_
    have hq := hasDerivAt_normSq (F.hasDerivAt_ψ h q)
    have h3 := (hq.const_mul (F.V q)).add ((hq.fun_pow 2).const_mul (F.g / 2))
    simpa using h3.const_mul (F.w q)
  refine (h1.add h2).congr_deriv ?_
  have sw : ∀ u v : ℂ, (conj u * v).re = (conj v * u).re := fun u v => by
    simp [Complex.mul_re]; ring
  rw [F.sum_conj_mul_force, add_re, re_sum, re_sum, mul_add, mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun k _ => ?_
    rw [re_ofReal_mul, sw]; ring
  · refine sum_congr rfl fun q _ => ?_
    rw [re_ofReal_mul, re_ofReal_mul, sw]; ring

/-- `c` solves the projected equation. -/
def Solves (c : ℝ → K → ℂ) : Prop :=
  ∀ t k, HasDerivAt (fun s => c s k) (-I * F.force (c t) k) t

variable {F} {c : ℝ → K → ℂ}

/-- **The number of atoms is conserved**, for every cutoff and grid. -/
theorem number_conserved (h : F.Solves c) (t : ℝ) : number (c t) = number (c 0) := by
  have hd : ∀ t, HasDerivAt (fun s => number (c s)) 0 t := by
    intro t
    refine (HasDerivAt.fun_sum fun k _ => hasDerivAt_normSq (h t k)).congr_deriv ?_
    have h1 : ∑ k, 2 * (conj (c t k) * (-I * F.force (c t) k)).re =
        2 * (∑ k, conj (c t k) * F.force (c t) k).im := by
      rw [im_sum, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      simp [Complex.mul_re, Complex.mul_im]; ring
    rw [h1, F.sum_conj_mul_force, add_im, im_sum, im_sum]
    have h2 : ∀ (r : ℝ) (z : ℂ), ((r : ℂ) * (conj z * z)).im = 0 := fun r z => by
      rw [im_ofReal_mul, mul_comm (conj z), Complex.mul_conj, ofReal_im, mul_zero]
    rw [sum_eq_zero fun k _ => h2 _ _, sum_eq_zero fun q _ => ?_]
    · simp
    · rw [im_ofReal_mul, h2, mul_zero]
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0

/-- **So is the energy**, as the program sums it. -/
theorem energy_conserved (h : F.Solves c) (t : ℝ) : F.energy (c t) = F.energy (c 0) := by
  have hd : ∀ t, HasDerivAt (fun s => F.energy (c s)) 0 t := by
    intro t
    refine (F.hasDerivAt_energy (h t)).congr_deriv ?_
    have h1 : ∀ z : ℂ, (conj (-I * z) * z).re = 0 := fun z => by
      simp [Complex.mul_re, Complex.mul_im]; ring
    rw [re_sum, sum_eq_zero fun k _ => h1 _, mul_zero]
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0

end FieldModel

/-! ## When the grid makes no error -/

section Gauss

open Polynomial

variable {n : ℕ} (J : ℝ[X] →ₗ[ℝ] ℝ) (s : Finset ℝ)

/-- **Gauss nodes.** `J` is the integral with its weight function. If the polynomial with zeros at
the `n` nodes is orthogonal to all of lower degree, the sum over the nodes is exact for every
polynomial of degree below `2n`. -/
theorem gauss_exact (hn : #s = n) (ho : ∀ q : ℝ[X], q.degree < n → J (Lagrange.nodal s id * q) = 0)
    {p : ℝ[X]} (hp : p.degree < (2 * n : ℕ)) :
    J p = ∑ x ∈ s, J (Lagrange.basis s id x) * p.eval x := by
  set ω := Lagrange.nodal s (id : ℝ → ℝ) with hω
  have hm : ω.Monic := Lagrange.nodal_monic
  have hd : ω.degree = n := by rw [hω, Lagrange.degree_nodal, hn]
  have hq : (p /ₘ ω).degree < n := by
    by_cases h0 : p /ₘ ω = 0
    · rw [h0, degree_zero]; exact WithBot.bot_lt_coe n
    · have h1 : ω.degree ≤ p.degree := by
        by_contra h2
        exact h0 ((divByMonic_eq_zero_iff hm).2 (not_le.1 h2))
      have h2 := degree_add_divByMonic hm h1
      rw [hd] at h2
      rw [← h2, two_mul, Nat.cast_add] at hp
      exact lt_of_add_lt_add_left hp
  have hr : p %ₘ ω = Lagrange.interpolate s id fun x => p.eval x := by
    refine Lagrange.eq_interpolate_of_eval_eq _ (Set.injOn_id _) ?_ fun x hx => ?_
    · rw [hn, ← hd]; exact degree_modByMonic_lt _ hm
    · have h1 := congrArg (eval x) (modByMonic_add_div p ω)
      rw [eval_add, eval_mul, show eval x ω = 0 from Lagrange.eval_nodal_at_node hx, zero_mul,
        add_zero] at h1
      exact h1
  calc J p = J (p %ₘ ω) + J (ω * (p /ₘ ω)) := by rw [← map_add, modByMonic_add_div]
    _ = J (p %ₘ ω) := by rw [ho _ hq, add_zero]
    _ = _ := by
      rw [hr, Lagrange.interpolate_apply, map_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul, mul_comm]

/-- Four mode functions of degree below `m`: `2m` nodes are enough. -/
theorem gauss_exact_four {m : ℕ} (hn : #s = 2 * m)
    (ho : ∀ q : ℝ[X], q.degree < (2 * m : ℕ) → J (Lagrange.nodal s id * q) = 0) {p : Fin 4 → ℝ[X]}
    (hp : ∀ i, (p i).natDegree < m) :
    J (∏ i, p i) = ∑ x ∈ s, J (Lagrange.basis s id x) * (∏ i, p i).eval x := by
  refine gauss_exact J s hn ho (lt_of_le_of_lt degree_le_natDegree ?_)
  have h := natDegree_prod_le univ p
  have h2 : ∑ i, (p i).natDegree < 2 * (2 * m) := by
    simp only [Fin.sum_univ_four]; have := hp 0; have := hp 1; have := hp 2; have := hp 3; omega
  exact_mod_cast h.trans_lt h2

/-- Six mode functions of degree below `m`: `3m` nodes are enough. -/
theorem gauss_exact_six {m : ℕ} (hn : #s = 3 * m)
    (ho : ∀ q : ℝ[X], q.degree < (3 * m : ℕ) → J (Lagrange.nodal s id * q) = 0) {p : Fin 6 → ℝ[X]}
    (hp : ∀ i, (p i).natDegree < m) :
    J (∏ i, p i) = ∑ x ∈ s, J (Lagrange.basis s id x) * (∏ i, p i).eval x := by
  refine gauss_exact J s hn ho (lt_of_le_of_lt degree_le_natDegree ?_)
  have h := natDegree_prod_le univ p
  have h2 : ∑ i, (p i).natDegree < 2 * (3 * m) := by
    simp only [Fin.sum_univ_six]
    have := hp 0; have := hp 1; have := hp 2; have := hp 3; have := hp 4; have := hp 5; omega
  exact_mod_cast h.trans_lt h2

end Gauss

end PhyslibColdAtoms.Simulation
