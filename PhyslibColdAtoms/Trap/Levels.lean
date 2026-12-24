/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Trap.Counting
import PhyslibQuantumMechanics.OneDimension.OscillatorPackets

/-!
# Levels of an anisotropic harmonic trap

## Overview

A trap in `d` dimensions with frequencies `ωᵢ` is `d` of Physlib's one-dimensional oscillators, one
along each axis. Its levels are labelled by `n : Fin d → ℕ` with energy `∑ (nᵢ + 1/2) ħωᵢ`.

## Key results

* `wave_tise` : the product of the one-dimensional levels solves the stationary equation of the
  trap with this energy.
* `numLevels_ge`, `numLevels_le` : with `E₀ = ½ ∑ ħωᵢ` the lowest energy,
  `(E - E₀)ᵈ ≤ d! ∏ ħωᵢ · numLevels E ≤ (E + E₀)ᵈ`.
* `tendsto_numLevels`, `tendsto_numLevels_three` : `numLevels E / Eᵈ → 1 / (d! ∏ ħωᵢ)`, so
  `E³ / (6 ħ³ ω₁ ω₂ ω₃)` in space.
* `ncard_shell_three`, `six_mul_numLevels_round` : a round trap has `(N+1)(N+2)/2` levels with `N` quanta
  (from `physlib_QuantumMechanics`) and `(N+1)(N+2)(N+3)/6` with at most `N`.

That the products are all the levels of the trap is standard and is not proved here; in one
dimension it is `PhyslibQuantumMechanics.Oscillator.energies_are_levels`.
-/

namespace PhyslibColdAtoms

open Filter Topology Finset Constants
open QuantumMechanics.OneDimension (HarmonicOscillator)
open scoped Nat

/-- A harmonic trap for one atom of mass `m`, with a frequency `ωᵢ` along each of `d` axes. -/
structure HarmonicTrap (d : ℕ) where
  /-- Mass of the atom. -/
  m : ℝ
  /-- Angular frequency along each axis. -/
  ω : Fin d → ℝ
  hm : 0 < m
  hω : ∀ i, 0 < ω i

namespace HarmonicTrap

variable {d : ℕ} (T : HarmonicTrap d)

/-- The one-dimensional oscillator along axis `i`. -/
def axis (i : Fin d) : HarmonicOscillator := ⟨T.m, T.ω i, T.hω i, T.hm⟩

/-- The quantum `ħωᵢ`. -/
noncomputable def quantum (i : Fin d) : ℝ := ℏ * T.ω i

theorem quantum_pos (i : Fin d) : 0 < T.quantum i := mul_pos ℏ_pos (T.hω i)

/-- Energy of the level with `nᵢ` quanta along axis `i`: the sum of the energies of the axes. -/
noncomputable def energy (n : Fin d → ℕ) : ℝ := ∑ i, (T.axis i).eigenValue (n i)

/-- The lowest energy, `½ ∑ ħωᵢ`. -/
noncomputable def groundEnergy : ℝ := (∑ i, T.quantum i) / 2

theorem energy_eq (n : Fin d → ℕ) : T.energy n = T.groundEnergy + excitation T.quantum n := by
  rw [energy, groundEnergy, excitation, sum_div, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [HarmonicOscillator.eigenValue, axis, quantum]
  ring

theorem groundEnergy_eq_energy_zero : T.groundEnergy = T.energy 0 := by simp [energy_eq]

theorem groundEnergy_nonneg : 0 ≤ T.groundEnergy :=
  div_nonneg (sum_nonneg fun i _ => (T.quantum_pos i).le) zero_le_two

/-! ## A. The product waves -/

/-- The wave with `nᵢ` quanta along axis `i`: a product of one-dimensional levels. -/
noncomputable def wave (n : Fin d → ℕ) (x : Fin d → ℝ) : ℂ :=
  ∏ i, (T.axis i).eigenfunction (n i) (x i)

/-- The Hamiltonian `∑ᵢ (-ħ²/2m ∂ᵢ² + ½ m ωᵢ² xᵢ²)`: each axis acts on its own coordinate with the
others held fixed. -/
noncomputable def hamiltonian (ψ : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  ∑ i, (T.axis i).schrodingerOperator (fun y => ψ (Function.update x i y)) (x i)

private theorem schrodinger_const_mul (Q : HarmonicOscillator) (c : ℂ) (f : ℝ → ℂ) (y : ℝ) :
    Q.schrodingerOperator (fun y => c * f y) y = c * Q.schrodingerOperator f y := by
  simp only [HarmonicOscillator.schrodingerOperator, deriv_const_mul_field']
  ring

private theorem prod_update (f : Fin d → ℝ → ℂ) (x : Fin d → ℝ) (i : Fin d) (y : ℝ) :
    ∏ j, f j (Function.update x i y j) = (∏ j ∈ univ.erase i, f j (x j)) * f i y := by
  rw [← prod_erase_mul univ _ (mem_univ i), Function.update_self]
  congr 1
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]

/-- **The product waves are stationary states of the trap.** -/
theorem wave_tise (n : Fin d → ℕ) (x : Fin d → ℝ) :
    T.hamiltonian (T.wave n) x = T.energy n * T.wave n x := by
  have h : ∀ i, (T.axis i).schrodingerOperator (fun y => T.wave n (Function.update x i y)) (x i) =
      (T.axis i).eigenValue (n i) * T.wave n x := by
    intro i
    have e : (fun y => T.wave n (Function.update x i y)) = fun y =>
        (∏ j ∈ univ.erase i, (T.axis j).eigenfunction (n j) (x j)) *
          (T.axis i).eigenfunction (n i) y :=
      funext fun y => prod_update (fun j => (T.axis j).eigenfunction (n j)) x i y
    have e0 : T.wave n x = (∏ j ∈ univ.erase i, (T.axis j).eigenfunction (n j) (x j)) *
        (T.axis i).eigenfunction (n i) (x i) := (prod_erase_mul univ _ (mem_univ i)).symm
    rw [e, schrodinger_const_mul, HarmonicOscillator.schrodingerOperator_eigenfunction, e0]
    ring
  simp only [hamiltonian, h]
  rw [← sum_mul, energy, Complex.ofReal_sum]

/-! ## B. How many levels lie below an energy -/

/-- Number of levels with energy at most `E`. -/
noncomputable def numLevels (E : ℝ) : ℕ := {n | T.energy n ≤ E}.ncard

theorem numLevels_eq (E : ℝ) : T.numLevels E = count T.quantum (E - T.groundEnergy) := by
  rw [numLevels, count]
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq, energy_eq]
  constructor <;> intro h <;> linarith

/-- **Lower bound**: `(E - E₀)ᵈ / (d! ∏ ħωᵢ) ≤ numLevels E`. -/
theorem numLevels_ge {E : ℝ} (hE : T.groundEnergy ≤ E) :
    (E - T.groundEnergy) ^ d / (d ! * ∏ i, T.quantum i) ≤ T.numLevels E := by
  rw [numLevels_eq]; exact count_ge T.quantum_pos (sub_nonneg.2 hE)

/-- **Upper bound**: `numLevels E ≤ (E + E₀)ᵈ / (d! ∏ ħωᵢ)`. -/
theorem numLevels_le {E : ℝ} (hE : T.groundEnergy ≤ E) :
    T.numLevels E ≤ (E + T.groundEnergy) ^ d / (d ! * ∏ i, T.quantum i) := by
  rw [numLevels_eq]
  have h := count_le T.quantum_pos (sub_nonneg.2 hE)
  have e : E - T.groundEnergy + ∑ i, T.quantum i = E + T.groundEnergy := by
    rw [groundEnergy]; ring
  rwa [e] at h

/-- **High energies**: `numLevels E / Eᵈ → 1 / (d! ∏ ħωᵢ)`. -/
theorem tendsto_numLevels :
    Tendsto (fun E : ℝ => T.numLevels E / E ^ d) atTop (𝓝 (1 / (d ! * ∏ i, T.quantum i))) := by
  have hP : 0 < ∏ i, T.quantum i := prod_pos fun i _ => T.quantum_pos i
  have hd : (0 : ℝ) < d ! := Nat.cast_pos.2 d.factorial_pos
  have hlim : ∀ a : ℝ, Tendsto (fun E : ℝ => (1 + a / E) ^ d * (1 / (d ! * ∏ i, T.quantum i))) atTop
      (𝓝 (1 / (d ! * ∏ i, T.quantum i))) := fun a => by
    have h := ((tendsto_const_nhds (x := a)).div_atTop
      (tendsto_id (α := ℝ) (x := atTop))).const_add 1
    simpa using (h.pow d).mul_const (1 / (d ! * ∏ i, T.quantum i))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim (-T.groundEnergy)) (hlim T.groundEnergy)
    ?_ ?_
  · filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop T.groundEnergy] with E h0 hE
    rw [le_div_iff₀ (by positivity)]
    calc _ = (E - T.groundEnergy) ^ d / (d ! * ∏ i, T.quantum i) := by
          rw [show E - T.groundEnergy = (1 + -T.groundEnergy / E) * E by field_simp; ring, mul_pow]
          ring
      _ ≤ _ := T.numLevels_ge hE
  · filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop T.groundEnergy] with E h0 hE
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ _ := T.numLevels_le hE
      _ = _ := by
          rw [show E + T.groundEnergy = (1 + T.groundEnergy / E) * E by field_simp, mul_pow]
          ring

/-- **In space**: `numLevels E / E³ → 1 / (6 ħ³ ω₁ ω₂ ω₃)`. -/
theorem tendsto_numLevels_three (T : HarmonicTrap 3) :
    Tendsto (fun E : ℝ => T.numLevels E / E ^ 3) atTop
      (𝓝 (1 / (6 * (ℏ : ℝ) ^ 3 * (T.ω 0 * T.ω 1 * T.ω 2)))) := by
  have h := T.tendsto_numLevels
  have e : ((3 ! : ℕ) : ℝ) * ∏ i, T.quantum i = 6 * (ℏ : ℝ) ^ 3 * (T.ω 0 * T.ω 1 * T.ω 2) := by
    simp only [Fin.prod_univ_three, quantum, Nat.factorial]
    push_cast; ring
  rwa [e] at h

/-- **Both bounds in space**, cleared of the denominator. -/
theorem numLevels_three_bounds (T : HarmonicTrap 3) {E : ℝ} (hE : T.groundEnergy ≤ E) :
    (E - T.groundEnergy) ^ 3 ≤ 6 * (ℏ : ℝ) ^ 3 * (T.ω 0 * T.ω 1 * T.ω 2) * T.numLevels E ∧
      6 * (ℏ : ℝ) ^ 3 * (T.ω 0 * T.ω 1 * T.ω 2) * T.numLevels E ≤ (E + T.groundEnergy) ^ 3 := by
  have hP : 0 < ∏ i, T.quantum i := prod_pos fun i _ => T.quantum_pos i
  have e : ((3 ! : ℕ) : ℝ) * ∏ i, T.quantum i = 6 * (ℏ : ℝ) ^ 3 * (T.ω 0 * T.ω 1 * T.ω 2) := by
    simp only [Fin.prod_univ_three, quantum, Nat.factorial]
    push_cast; ring
  have hD : 0 < ((3 ! : ℕ) : ℝ) * ∏ i, T.quantum i := by positivity
  have h1 := T.numLevels_ge hE
  have h2 := T.numLevels_le hE
  rw [div_le_iff₀ hD] at h1
  rw [le_div_iff₀ hD] at h2
  rw [← e]
  constructor <;> linarith

/-! ## C. The round trap -/

/-- A round trap has `(N+1)(N+2)/2` levels with `N` quanta. -/
theorem ncard_shell_three (N : ℕ) :
    {n : Fin 3 → ℕ | ∑ i, n i = N}.ncard = (N + 1) * (N + 2) / 2 := by
  rw [← PhyslibQuantumMechanics.Oscillator.ncard_shell N]
  refine Set.ncard_congr (fun n _ => (n 0, n 1, n 2)) ?_ ?_ ?_
  · intro n hn
    simpa [Fin.sum_univ_three] using hn
  · intro a b _ _ h
    simp only [Prod.mk.injEq] at h
    ext i; fin_cases i
    exacts [h.1, h.2.1, h.2.2]
  · rintro ⟨a, b, c⟩ h
    exact ⟨![a, b, c], by simpa [Fin.sum_univ_three] using h, by simp⟩

/-- A round trap has `(N+1)(N+2)(N+3)/6` levels with at most `N` quanta. -/
theorem six_mul_numLevels_round (T : HarmonicTrap 3) (hr : ∀ i, T.ω i = T.ω 0) (N : ℕ) :
    6 * T.numLevels (T.groundEnergy + N * (ℏ * T.ω 0)) = (N + 1) * (N + 2) * (N + 3) := by
  have hq : 0 < (ℏ : ℝ) * T.ω 0 := mul_pos ℏ_pos (T.hω 0)
  have hset : ∀ M : ℕ, {n | T.energy n ≤ T.groundEnergy + M * (ℏ * T.ω 0)} =
      {n : Fin 3 → ℕ | ∑ i, n i ≤ M} := by
    intro M
    ext n
    have e : excitation T.quantum n = ((∑ i, n i : ℕ) : ℝ) * (ℏ * T.ω 0) := by
      simp only [excitation, quantum, hr]
      push_cast; rw [sum_mul]; exact sum_congr rfl fun i _ => by ring
    simp only [Set.mem_ofPred_eq, energy_eq, e, add_le_add_iff_left]
    rw [mul_le_mul_iff_left₀ hq, Nat.cast_le]
  have hfin : ∀ M : ℕ, {n : Fin 3 → ℕ | ∑ i, n i ≤ M}.Finite := fun M => by
    rw [← hset M]
    refine (finite_excitation_le T.quantum_pos (M * (ℏ * T.ω 0))).subset fun n hn => ?_
    simp only [Set.mem_ofPred_eq, energy_eq] at hn ⊢
    linarith
  rw [numLevels, hset]
  induction N with
  | zero =>
    have h : {n : Fin 3 → ℕ | ∑ i, n i ≤ 0} = {n : Fin 3 → ℕ | ∑ i, n i = 0} := by
      ext n; simp
    rw [h, ncard_shell_three]
  | succ N ih =>
    have h : {n : Fin 3 → ℕ | ∑ i, n i ≤ N + 1} =
        {n : Fin 3 → ℕ | ∑ i, n i ≤ N} ∪ {n : Fin 3 → ℕ | ∑ i, n i = N + 1} := by
      ext n; simp only [Set.mem_ofPred_eq, Set.mem_union]; omega
    have hd : Disjoint {n : Fin 3 → ℕ | ∑ i, n i ≤ N} {n : Fin 3 → ℕ | ∑ i, n i = N + 1} := by
      rw [Set.disjoint_left]; intro n h1 h2
      simp only [Set.mem_ofPred_eq] at h1 h2; omega
    have hf2 : {n : Fin 3 → ℕ | ∑ i, n i = N + 1}.Finite :=
      (hfin (N + 1)).subset fun n hn => by simp only [Set.mem_ofPred_eq] at hn ⊢; omega
    rw [h, Set.ncard_union_eq hd (hfin N) hf2, ncard_shell_three, mul_add, ih]
    have h2 : 2 ∣ (N + 1 + 1) * (N + 1 + 2) := (Nat.even_mul_succ_self (N + 1 + 1)).two_dvd
    obtain ⟨q, hq'⟩ := h2
    rw [hq', Nat.mul_div_cancel_left q two_pos]
    nlinarith

end HarmonicTrap

end PhyslibColdAtoms
