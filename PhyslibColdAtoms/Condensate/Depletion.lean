/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import PhyslibColdAtoms.Condensate.PairHamiltonian

/-!
# Quantum depletion: atoms outside the condensate at zero temperature

## Overview

The pair Hamiltonian `H₂` of `PairHamiltonian` is a sum of oscillators for the quasiparticle operators
`α = u cₖ + v c₋ₖ†`, `β = u c₋ₖ + v cₖ†`. In a state space with an inner product, where `cₖ†` is the
adjoint of `cₖ`, its energy in a state `φ` is

  `⟨H₂⟩ = ⟨condensate mode⟩ + ∑ (E(‖αφ‖² + ‖βφ‖²) + (E - ε - gn)‖φ‖²)`.

So a state has the lowest energy of every pair `±k` exactly when all quasiparticle operators
annihilate it. In such a state `cₖφ = -v β†φ`, which is not zero: the mean number of atoms with
momentum `k ≠ 0` is `v² = ((ε + gn)/E - 1)/2`.

## Key results

* `pair_energy`, `pair_energy_ge`, `pair_energy_eq_iff` : the energy of one pair, its lowest value, and
  that only the states without quasiparticles have it.
* `quadratic_energy_ge` : the lower bound for all of `H₂`.
* `norm_sq_a`, `meanNumber_eq` : **the mean number of atoms in mode `k ≠ 0` is `v²`**, derived.
* `meanNumber_condensate` : the condensate mode holds `nΩ` atoms if it is in its coherent state.

## What is assumed

The Hamiltonian is cut off at second order (`PairHamiltonian` bounds the error on a fixed state), and `n`
is the density of the condensate, not of all atoms. "Lowest energy" is meant for each pair `±k`: the part
of `H₂` for the condensate mode is only bounded below, and nothing here depends on the state of that mode.
That states without quasiparticles exist is proved in `PairedState`.
-/

namespace PhyslibColdAtoms.Depletion

open Finset PairHamiltonian Bogoliubov
open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-! ## A. One pair of modes -/

section Pair

/-- `x'` is the adjoint of `x`. -/
def Adjoint (x x' : Module.End ℂ V) : Prop := ∀ φ ψ : V, ⟪x' φ, ψ⟫_ℂ = ⟪φ, x ψ⟫_ℂ

theorem Adjoint.symm {x x' : Module.End ℂ V} (h : Adjoint x x') : Adjoint x' x := fun φ ψ => by
  rw [← inner_conj_symm, ← h, inner_conj_symm]

theorem Adjoint.add {x x' y y' : Module.End ℂ V} (hx : Adjoint x x') (hy : Adjoint y y') :
    Adjoint (x + y) (x' + y') := fun φ ψ => by
  simp only [LinearMap.add_apply, inner_add_left, inner_add_right, hx φ ψ, hy φ ψ]

theorem Adjoint.smul {x x' : Module.End ℂ V} (h : Adjoint x x') (r : ℝ) :
    Adjoint (r • x) (r • x') := fun φ ψ => by
  simp only [LinearMap.smul_apply, inner_smul_left_eq_star_smul, inner_smul_right_eq_smul, h φ ψ,
    starRingEnd_apply, star_trivial]

/-- `⟨x†x⟩ = ‖xφ‖²`. -/
theorem Adjoint.inner_mul {x x' : Module.End ℂ V} (h : Adjoint x x') (φ : V) :
    ⟪φ, (x' * x) φ⟫_ℂ = (‖x φ‖ : ℂ) ^ 2 := by
  rw [mul_apply_eq_comp, ← h.symm, inner_self_eq_norm_sq_to_K]
  rfl

/-- `‖x†φ‖² = ‖φ‖² + ‖xφ‖²` for a bosonic operator. -/
theorem Adjoint.norm_sq {x x' : Module.End ℂ V} (h : Adjoint x x') (hc : x * x' - x' * x = 1)
    (φ : V) : ‖x' φ‖ ^ 2 = ‖φ‖ ^ 2 + ‖x φ‖ ^ 2 := by
  have h1 := h.symm.inner_mul φ
  rw [sub_eq_iff_eq_add.1 hc, LinearMap.add_apply, inner_add_right, h.inner_mul, one_apply_eq_self,
    inner_self_eq_norm_sq_to_K] at h1
  have h2 : ((‖φ‖ ^ 2 + ‖x φ‖ ^ 2 : ℝ) : ℂ) = ((‖x' φ‖ ^ 2 : ℝ) : ℂ) := by push_cast; exact h1
  exact (Complex.ofReal_injective h2).symm

/-- `⟨x†x⟩` as a real number. -/
theorem Adjoint.re_inner_mul {x x' : Module.End ℂ V} (h : Adjoint x x') (φ : V) :
    (⟪φ, (x' * x) φ⟫_ℂ).re = ‖x φ‖ ^ 2 := by
  rw [h.inner_mul]; norm_cast

theorem re_inner_self (φ : V) : (⟪φ, φ⟫_ℂ).re = ‖φ‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) φ

variable {a a' b b' : Module.End ℂ V} {m G k : ℝ}

/-- **Occupation of a pair without quasiparticles.** If `u a + v b†` and `u b + v a†` annihilate `φ`,
then `aφ = -v (u b† + v a)φ`, so `⟨a†a⟩ = v²`. -/
theorem norm_sq_a (haa : Adjoint a a') (hbb : Adjoint b b') (ha : a * a' - a' * a = 1)
    (hb : b * b' - b' * b = 1) (hab : a * b = b * a) (hab' : a * b' = b' * a)
    (ha'b : a' * b = b * a') (ha'b' : a' * b' = b' * a') (hm : 0 < m) (hG : 0 ≤ G) (hk : k ≠ 0) {φ : V}
    (hα : (uAmp m G k • a + vAmp m G k • b') φ = 0) (hβ : (uAmp m G k • b + vAmp m G k • a') φ = 0) :
    ‖a φ‖ ^ 2 = vAmp m G k ^ 2 * ‖φ‖ ^ 2 := by
  have h1 := amp_sq_sub hm hG hk
  have hβc := (diagonalise ha hb hab hab' ha'b ha'b' hm hG hk).2.1
  set u := uAmp m G k
  set v := vAmp m G k
  have hβa : Adjoint (u • b + v • a') (u • b' + v • a) := (hbb.smul u).add (haa.symm.smul v)
  have e : a = u • (u • a + v • b') - v • (u • b' + v • a) := by
    match_scalars <;> first | ring1 | linear_combination -h1
  have h2 : a φ = -(v • (u • b' + v • a) φ) := by
    conv_lhs => rw [e]
    rw [LinearMap.sub_apply, LinearMap.smul_apply, hα, smul_zero, zero_sub, LinearMap.smul_apply]
  rw [h2, norm_neg, norm_smul, mul_pow, hβa.norm_sq hβc, hβ, norm_zero, Real.norm_eq_abs, sq_abs]
  ring

/-- **Energy of one pair of modes**: `E(‖αφ‖² + ‖βφ‖²) + (E - ε - gn)‖φ‖²`. -/
theorem pair_energy (haa : Adjoint a a') (hbb : Adjoint b b') (ha : a * a' - a' * a = 1)
    (hb : b * b' - b' * b = 1) (hab : a * b = b * a) (hab' : a * b' = b' * a)
    (ha'b : a' * b = b * a') (ha'b' : a' * b' = b' * a') (hm : 0 < m) (hG : 0 ≤ G) (hk : k ≠ 0)
    (φ : V) :
    (⟪φ, ((kinetic m k + G) • (a' * a + b' * b) + G • (a * b + a' * b')) φ⟫_ℂ).re =
      energy m G k * (‖(uAmp m G k • a + vAmp m G k • b') φ‖ ^ 2 +
        ‖(uAmp m G k • b + vAmp m G k • a') φ‖ ^ 2) +
        (energy m G k - (kinetic m k + G)) * ‖φ‖ ^ 2 := by
  have h := (diagonalise ha hb hab hab' ha'b ha'b' hm hG hk).2.2.2.2.2
  have h1 : Adjoint (uAmp m G k • a + vAmp m G k • b') (uAmp m G k • a' + vAmp m G k • b) :=
    (haa.smul _).add (hbb.symm.smul _)
  have h2 : Adjoint (uAmp m G k • b + vAmp m G k • a') (uAmp m G k • b' + vAmp m G k • a) :=
    (hbb.smul _).add (haa.symm.smul _)
  rw [h]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, inner_add_right, inner_smul_right_eq_smul,
    h1.inner_mul, h2.inner_mul, one_apply_eq_self, inner_self_eq_norm_sq_to_K, Complex.add_re,
    Complex.real_smul, Complex.re_ofReal_mul]
  norm_cast

end Pair

/-! ## B. All momenta -/

variable {d : ℕ} (L : LadderSystem ℂ V d)

/-- Creation is the adjoint of annihilation in every mode. -/
def IsStar : Prop := ∀ i, Adjoint (L.a i) (L.ac i)

/-- Mean number of atoms in mode `i`, `⟨φ, a†a φ⟩/⟨φ, φ⟩`. -/
noncomputable def meanNumber (φ : V) (i : Fin d) : ℝ :=
  (⟪φ, (L.ac i * L.a i) φ⟫_ℂ).re / ‖φ‖ ^ 2

variable {L}

theorem meanNumber_eq_norm (hL : IsStar L) (φ : V) (i : Fin d) :
    meanNumber L φ i = ‖L.a i φ‖ ^ 2 / ‖φ‖ ^ 2 := by
  rw [meanNumber, (hL i).inner_mul]
  norm_cast

variable {G : Type*} [AddCommGroup G] {P : Momenta G d} {m G' : ℝ} {k : Fin d → ℝ} {φ : V}

variable (P L) in
/-- The quasiparticle operator of mode `i`, `u cᵢ + v c₋ᵢ†`. For the pair `i`, `-i` these are the `α`
and `β` of `quadratic_diagonal`. -/
noncomputable def quasi (m G' : ℝ) (k : Fin d → ℝ) (i : Fin d) : Module.End ℂ V :=
  uAmp m G' (k i) • L.a i + vAmp m G' (k i) • L.ac (P.neg i)

variable (P L) in
/-- A state without quasiparticles: every `u cᵢ + v c₋ᵢ†` with `i ≠ 0` annihilates it. -/
def NoQuasi (m G' : ℝ) (k : Fin d → ℝ) (φ : V) : Prop :=
  ∀ i, i ≠ P.zero → quasi L P m G' k i φ = 0

theorem neg_ne_zero {i : Fin d} (hi : i ≠ P.zero) : P.neg i ≠ P.zero := fun h => hi (by
  rw [← Momenta.neg_neg (P := P) i, h, Momenta.neg_zero])

/-- Wave numbers: zero only for the condensate mode, and the same for `k` and `-k`. The kinetic energy
needs no more than that. -/
structure IsWaveNumber (P : Momenta G d) (k : Fin d → ℝ) : Prop where
  eq_zero_iff : ∀ i, k i = 0 ↔ i = P.zero
  neg : ∀ i, k (P.neg i) = k i

/-- The commutators of a mode with the opposite one. -/
theorem pair_comm (L : LadderSystem ℂ V d) {i j : Fin d} (hij : i ≠ j) :
    L.a i * L.ac i - L.ac i * L.a i = 1 ∧ L.a j * L.ac j - L.ac j * L.a j = 1 ∧
      L.a i * L.a j = L.a j * L.a i ∧ L.a i * L.ac j = L.ac j * L.a i ∧
      L.ac i * L.a j = L.a j * L.ac i ∧ L.ac i * L.ac j = L.ac j * L.ac i := by
  have c1 := a_mul_ac L i i
  have c2 := a_mul_ac L j j
  have c3 := a_mul_ac L i j
  have c4 := a_mul_ac L j i
  rw [ite_eq_left rfl] at c1 c2
  rw [ite_eq_right hij, sub_eq_zero] at c3
  rw [ite_eq_right hij.symm, sub_eq_zero] at c4
  exact ⟨c1, c2, a_mul_a L _ _, c3, c4.symm, ac_mul_ac L _ _⟩

/-- **Mean number of atoms with momentum `k ≠ 0`** in a state without quasiparticles:
`v² = ((ε + gn)/E - 1)/2`. It is stated for the atoms themselves, `aᵢ = cᵢ` for `i ≠ 0`, so the
condensate `x = √(nΩ)` is present and makes no difference. The modes must pair up: no `k ≠ 0` is its
own opposite. -/
theorem meanNumber_eq (hL : IsStar L) (hm : 0 < m) (hG : 0 ≤ G') (hk : IsWaveNumber P k)
    (hφ : NoQuasi L P m G' k φ) (h0 : φ ≠ 0) (x : ℝ) {i : Fin d} (hi : i ≠ P.zero)
    (hi' : P.neg i ≠ i) :
    meanNumber (displace L P.zero x) φ i = vAmp m G' (k i) ^ 2 := by
  have e : meanNumber (displace L P.zero x) φ i = meanNumber L φ i := by
    simp only [meanNumber, displace, shift, ite_eq_right hi, add_zero]
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := pair_comm L hi'.symm
  have h1 := hφ i hi
  have h2 := hφ _ (neg_ne_zero hi)
  rw [quasi] at h1 h2
  rw [hk.neg, Momenta.neg_neg] at h2
  have hn : ‖φ‖ ≠ 0 := norm_ne_zero_iff.2 h0
  rw [e, meanNumber_eq_norm hL, norm_sq_a (hL i) (hL _) c1 c2 c3 c4 c5 c6 hm hG
    (fun h => hi ((hk.eq_zero_iff i).1 h)) h1 h2]
  field_simp

/-- If the condensate mode is in its coherent state, it holds `nΩ` atoms. -/
theorem meanNumber_condensate (hL : IsStar L) (hφ : L.a P.zero φ = 0) (h0 : φ ≠ 0) {n Ω : ℝ}
    (hn : 0 ≤ n * Ω) : meanNumber (displace L P.zero √(n * Ω)) φ P.zero = n * Ω := by
  have hs : IsStar (displace L P.zero √(n * Ω)) := fun i => by
    refine (hL i).add ?_
    unfold shift
    split_ifs
    · exact Adjoint.smul (fun _ _ => rfl) _
    · exact fun φ ψ => by simp
  have hn' : ‖φ‖ ≠ 0 := norm_ne_zero_iff.2 h0
  rw [meanNumber_eq_norm hs]
  simp only [displace, shift, ite_true, LinearMap.add_apply, hφ, zero_add, LinearMap.smul_apply,
    one_apply_eq_self, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hn]
  field_simp

section Energy

/-- The mean energy of the pair `±k`. -/
theorem pair_energy_eq (hL : IsStar L) (hm : 0 < m) (hG : 0 ≤ G') (hk : IsWaveNumber P k) {i : Fin d}
    (hi : i ≠ P.zero) (hi' : P.neg i ≠ i) (φ : V) :
    (⟪φ, pair P L (fun i => kinetic m (k i)) G' i φ⟫_ℂ).re =
      energy m G' (k i) * (‖quasi L P m G' k i φ‖ ^ 2 + ‖quasi L P m G' k (P.neg i) φ‖ ^ 2) +
        (energy m G' (k i) - (kinetic m (k i) + G')) * ‖φ‖ ^ 2 := by
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := pair_comm L hi'.symm
  have h := pair_energy (hL i) (hL _) c1 c2 c3 c4 c5 c6 hm hG
    (fun h => hi ((hk.eq_zero_iff i).1 h)) φ
  rw [quasi, quasi, hk.neg, Momenta.neg_neg]
  exact h

/-- **Lowest energy of a pair**: `E - ε - gn`, which is negative. -/
theorem pair_energy_ge (hL : IsStar L) (hm : 0 < m) (hG : 0 ≤ G') (hk : IsWaveNumber P k) {i : Fin d}
    (hi : i ≠ P.zero) (hi' : P.neg i ≠ i) (φ : V) :
    (energy m G' (k i) - (kinetic m (k i) + G')) * ‖φ‖ ^ 2 ≤
      (⟪φ, pair P L (fun i => kinetic m (k i)) G' i φ⟫_ℂ).re := by
  rw [pair_energy_eq hL hm hG hk hi hi']
  have := Real.sqrt_nonneg (kinetic m (k i) * (kinetic m (k i) + 2 * G'))
  exact le_add_of_nonneg_left (mul_nonneg this (by positivity))

/-- **The states of lowest energy are those without quasiparticles**: `φ` has the lowest energy of
every pair `±k` if and only if `NoQuasi`. -/
theorem pair_energy_eq_iff (hL : IsStar L) (hm : 0 < m) (hG : 0 ≤ G') (hk : IsWaveNumber P k)
    (hP : ∀ i, i ≠ P.zero → P.neg i ≠ i) (φ : V) :
    (∀ i, i ≠ P.zero → (⟪φ, pair P L (fun i => kinetic m (k i)) G' i φ⟫_ℂ).re =
      (energy m G' (k i) - (kinetic m (k i) + G')) * ‖φ‖ ^ 2) ↔ NoQuasi L P m G' k φ := by
  refine ⟨fun h i hi => ?_, fun h i hi => ?_⟩
  · have hE := energy_pos hm hG (fun h => hi ((hk.eq_zero_iff i).1 h))
    have h1 := h i hi
    rw [pair_energy_eq hL hm hG hk hi (hP i hi), add_eq_right, mul_eq_zero, or_iff_right hE.ne'] at h1
    have h2 : ‖quasi L P m G' k i φ‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖quasi L P m G' k i φ‖, sq_nonneg ‖quasi L P m G' k (P.neg i) φ‖]
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)
  · rw [pair_energy_eq hL hm hG hk hi (hP i hi), h i hi, h _ (neg_ne_zero hi)]
    simp

/-- **Lower bound for `H₂`**: the condensate mode costs at least `-gn/2`, each pair `E - ε - gn`. -/
theorem quadratic_energy_ge [DecidableEq G] (hL : IsStar L) (hm : 0 < m) (hG : 0 ≤ G') (hk : IsWaveNumber P k)
    {s : Finset (Fin d)} (hs : IsHalf P s) (φ : V) :
    (-(G' / 2) + ∑ i ∈ s, (energy m G' (k i) - (kinetic m (k i) + G'))) * ‖φ‖ ^ 2 ≤
      (⟪φ, quadratic P L (fun i => kinetic m (k i)) G' φ⟫_ℂ).re := by
  have h0 : kinetic m (k P.zero) = 0 := by
    rw [(hk.eq_zero_iff _).2 rfl]; simp [kinetic]
  rw [quadratic_eq P L (ε := fun i => kinetic m (k i)) h0 (fun i => by simp only [hk.neg]) G' hs]
  have hq : Adjoint (L.a P.zero + L.ac P.zero) (L.a P.zero + L.ac P.zero) := by
    have h := (hL P.zero).add (hL P.zero).symm
    rwa [add_comm (L.ac P.zero)] at h
  generalize L.a P.zero + L.ac P.zero = q at hq
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.sum_apply,
    inner_add_right, inner_sub_right, inner_sum, inner_smul_right_eq_smul, one_apply_eq_self,
    Complex.add_re, Complex.sub_re, Complex.re_sum, Complex.real_smul, Complex.re_ofReal_mul,
    hq.re_inner_mul, re_inner_self, add_mul, sum_mul]
  refine add_le_add ?_ (sum_le_sum fun i hi => ?_)
  · linarith [mul_nonneg hG (sq_nonneg ‖q φ‖)]
  · have hi0 : i ≠ P.zero := fun h => hs.1 (h ▸ hi)
    exact pair_energy_ge hL hm hG hk hi0 (fun h => (hs.2 i hi0).1 hi (by rwa [h])) φ

end Energy

end PhyslibColdAtoms.Depletion
