/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.JoinedAtom
import PhyslibColdAtoms.Scattering.LightField

/-!
# A two-level atom in the whole light of two beams

## Overview

The electric field of two beams, `w₁ cos(k₁x - ω₁s + φ₁) + w₂ cos(k₂x - ω₂s + φ₂)`, takes an atom from its ground state to its excited state or back. In each step the atom takes up a photon of one of the beams, or gives one to it. So a state of the atom is given by the numbers `(n₁, n₂)` of the photons that it has taken up,
by its inner state, and by the photons that it has emitted into other modes. In the frame that turns with these numbers the couplings are at rest, for all of the four steps. The two steps in which the atom goes up with a photon that it takes up, or down with one that it gives away, are near the
resonance. The other two are off by the sum of the frequencies.

## Key results

* `Level` : a state of the atom, with the numbers of photons `Level.site₁` and `Level.site₂`.
* `LightFields.dip` : **the coupling of the electric field of the beams between any two levels.**
* `FieldModes.blocks` : the levels that the atom reaches only over the steps far from the resonance.
* `wholeCounter` : these steps for all levels.

## Hypotheses

A finite number of levels, any that one likes. The emission of photons into other modes is taken near the resonance only, as in `LightField`.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate

variable {K : Type} [Fintype K] {N : ℕ}

/-! ## A. The levels -/

/-- **A state of a two-level atom in two beams of light**: `up` tells whether it is excited, `photons` which photons it has emitted into other modes, and `rung` how much of the momentum difference of the beams it has. The levels in the block `0` are those that the atom reaches near the resonance. In each
further block it has taken two more photons from the beams than in the one before. -/
@[ext] structure Level (K : Type) (N : ℕ) where
  block : ℤ
  up : Bool
  rung : ℤ
  photons : Photons K N

namespace Level

/-- How many photons the atom has emitted into other modes. -/
def emitted (a : Level K N) : ℤ := ∑ k, ((a.photons k : ℕ) : ℤ)

/-- **How many photons the atom has taken from the first beam**, less those that it gave to it. -/
def site₁ (a : Level K N) : ℤ := a.rung + a.emitted + 2 * a.block + if a.up then 1 else 0

/-- **How many photons the atom has taken from the second beam**, less those that it gave to it. -/
def site₂ (a : Level K N) : ℤ := -a.rung

/-- These numbers, the inner state and the emitted photons give the level. -/
lemma ext_site {a b : Level K N} (h₁ : a.site₁ = b.site₁) (h₂ : a.site₂ = b.site₂) (hu : a.up = b.up) (hp : a.photons = b.photons) : a = b := by
  have he : a.emitted = b.emitted := by unfold emitted; rw [hp]
  have hr : a.rung = b.rung := neg_injective h₂
  rw [site₁, site₁, hu, he, hr] at h₁
  exact Level.ext (by omega) hu hr hp

end Level

/-- **The electric field of the beams takes the atom from the level `a` to the level `b`** in one step: the atom changes its inner state and takes up one photon, from the first beam or from the second one. The step back gives the photon away. The phase of the first beam is counted as in `LightFields.amp`. -/
noncomputable def LightFields.dip (F : LightFields) (φ₁ φ₂ : ℝ) (a b : Level K N) : ℂ :=
  if a.up ≠ b.up ∧ a.photons = b.photons then
    if b.site₁ = a.site₁ + 1 ∧ b.site₂ = a.site₂ then F.w₁ * (F.sgn * ph φ₁) else if b.site₁ = a.site₁ ∧ b.site₂ = a.site₂ + 1 then F.w₂ * ph φ₂ else 0
  else 0

/-- **The step far from the resonance**: the atom goes down and takes up a photon. -/
noncomputable def LightFields.against (F : LightFields) (φ₁ φ₂ : ℝ) (a b : Level K N) : ℂ := if a.up then F.dip φ₁ φ₂ a b else 0

variable (F : LightFields) (φ₁ φ₂ : ℝ)

lemma dip_ne_zero {a b : Level K N} (h : F.dip φ₁ φ₂ a b ≠ 0) : a.up ≠ b.up ∧ a.photons = b.photons ∧ (b.site₁ = a.site₁ + 1 ∧ b.site₂ = a.site₂ ∨ b.site₁ = a.site₁ ∧ b.site₂ = a.site₂ + 1) := by
  unfold LightFields.dip at h
  split_ifs at h with h1 h2 h3
  exacts [⟨h1.1, h1.2, .inl h2⟩, ⟨h1.1, h1.2, .inr h3⟩, absurd rfl h, absurd rfl h]

/-- **This step leads to the next block.** -/
lemma against_ne_zero {a b : Level K N} (h : F.against φ₁ φ₂ a b ≠ 0) : a.up = true ∧ b.up = false ∧ b.block = a.block + 1 ∧ b.photons = a.photons ∧ (b.rung = a.rung ∨ b.rung = a.rung - 1) := by
  unfold LightFields.against at h
  split_ifs at h with u
  · obtain ⟨h1, h2, h3⟩ := dip_ne_zero F φ₁ φ₂ h
    have ub : b.up = false := by rw [u] at h1; simpa using h1
    have he : b.emitted = a.emitted := by unfold Level.emitted; rw [h2]
    simp only [Level.site₁, Level.site₂, u, ub, he, ite_true, Bool.false_eq_true, ite_false] at h3
    refine ⟨u, ub, ?_, h2.symm, ?_⟩ <;> omega
  · exact absurd rfl h

lemma norm_dip_le (a b : Level K N) : ‖F.dip φ₁ φ₂ a b‖ ≤ (if a.up ≠ b.up ∧ a.photons = b.photons ∧ b.site₁ = a.site₁ + 1 ∧ b.site₂ = a.site₂ then F.w₁ else 0) +
    if a.up ≠ b.up ∧ a.photons = b.photons ∧ b.site₁ = a.site₁ ∧ b.site₂ = a.site₂ + 1 then F.w₂ else 0 := by
  have h1 := F.w₁_nonneg
  have h2 := F.w₂_nonneg
  have n1 : ‖(F.w₁ * (F.sgn * ph φ₁) : ℂ)‖ = F.w₁ := by rw [norm_mul, norm_mul, norm_ph, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs F.sgn, F.abs_sgn, mul_one, Real.norm_of_nonneg h1]
  have n2 : ‖(F.w₂ * ph φ₂ : ℂ)‖ = F.w₂ := by rw [norm_mul, norm_ph, mul_one, Complex.norm_real, Real.norm_of_nonneg h2]
  unfold LightFields.dip
  by_cases c : a.up ≠ b.up ∧ a.photons = b.photons
  · rw [ite_eq_left c]
    simp only [c.1, c.2, ne_eq, not_false_eq_true, true_and]
    split_ifs with p q q <;> simp only [n1, n2, norm_zero] <;> linarith
  · rw [ite_eq_right c, norm_zero]
    split_ifs <;> positivity

/-! ## B. The couplings of all states -/

section Couplings

variable {ι : Type*} (level : ι → Level K N)

/-- **All steps far from the resonance**, between the states with the levels `level`. -/
noncomputable def counter (i j : ι) : ℂ := F.against φ₁ φ₂ (level j) (level i) + conj (F.against φ₁ φ₂ (level i) (level j))

lemma counter_symm (i j : ι) : conj (counter F φ₁ φ₂ level i j) = counter F φ₁ φ₂ level j i := by
  rw [counter, counter, map_add, Complex.conj_conj, add_comm]

/-- Such a step joins the excited state and the ground state in the next block. -/
lemma counter_ne_zero {i j : ι} (h : counter F φ₁ φ₂ level i j ≠ 0) : F.against φ₁ φ₂ (level j) (level i) ≠ 0 ∨ F.against φ₁ φ₂ (level i) (level j) ≠ 0 := by
  by_contra c
  push Not at c
  exact h (by rw [counter, c.1, c.2, map_zero, add_zero])

/-- **Each state has at most one such step for each beam.** -/
lemma sum_counter_le [Fintype ι] (inj : Function.Injective level) (i : ι) : ∑ j, ‖counter F φ₁ φ₂ level i j‖ ≤ F.w₁ + F.w₂ := by
  have h1 := F.w₁_nonneg
  have h2 := F.w₂_nonneg
  have flip : ∀ {a b c : Bool}, a ≠ b → a ≠ c → b = c := by decide
  by_cases u : (level i).up
  · have e : ∀ j, ‖counter F φ₁ φ₂ level i j‖ ≤ (if (level i).up ≠ (level j).up ∧ (level i).photons = (level j).photons ∧ (level j).site₁ = (level i).site₁ + 1 ∧ (level j).site₂ = (level i).site₂ then F.w₁ else 0) +
        if (level i).up ≠ (level j).up ∧ (level i).photons = (level j).photons ∧ (level j).site₁ = (level i).site₁ ∧ (level j).site₂ = (level i).site₂ + 1 then F.w₂ else 0 := fun j => by
      have z : F.against φ₁ φ₂ (level j) (level i) = 0 := by
        by_contra c
        have := (against_ne_zero F φ₁ φ₂ c).2.1
        rw [u] at this; exact absurd this (by simp)
      rw [counter, z, zero_add, RCLike.norm_conj, LightFields.against, ite_eq_left u]
      exact norm_dip_le F φ₁ φ₂ _ _
    refine (Finset.sum_le_sum fun j _ => e j).trans ?_
    rw [Finset.sum_add_distrib]
    exact add_le_add (sum_ite_le_of_unique (fun j k h h' => inj (Level.ext_site (h.2.2.1.trans h'.2.2.1.symm) (h.2.2.2.trans h'.2.2.2.symm) (flip h.1 h'.1) (h.2.1.symm.trans h'.2.1))) h1)
      (sum_ite_le_of_unique (fun j k h h' => inj (Level.ext_site (h.2.2.1.trans h'.2.2.1.symm) (h.2.2.2.trans h'.2.2.2.symm) (flip h.1 h'.1) (h.2.1.symm.trans h'.2.1))) h2)
  · have e : ∀ j, ‖counter F φ₁ φ₂ level i j‖ ≤ (if (level j).up ≠ (level i).up ∧ (level j).photons = (level i).photons ∧ (level i).site₁ = (level j).site₁ + 1 ∧ (level i).site₂ = (level j).site₂ then F.w₁ else 0) +
        if (level j).up ≠ (level i).up ∧ (level j).photons = (level i).photons ∧ (level i).site₁ = (level j).site₁ ∧ (level i).site₂ = (level j).site₂ + 1 then F.w₂ else 0 := fun j => by
      rw [counter, LightFields.against, LightFields.against, ite_eq_right u, map_zero, add_zero]
      by_cases v : (level j).up
      · rw [ite_eq_left v]; exact norm_dip_le F φ₁ φ₂ _ _
      · rw [ite_eq_right v, norm_zero]; split_ifs <;> positivity
    refine (Finset.sum_le_sum fun j _ => e j).trans ?_
    rw [Finset.sum_add_distrib]
    exact add_le_add (sum_ite_le_of_unique (fun j k h h' => inj (Level.ext_site (by have := h.2.2.1; have := h'.2.2.1; omega) (h.2.2.2.symm.trans h'.2.2.2) (flip h.1.symm h'.1.symm) (h.2.1.trans h'.2.1.symm))) h1)
      (sum_ite_le_of_unique (fun j k h h' => inj (Level.ext_site (h.2.2.1.symm.trans h'.2.2.1) (by have := h.2.2.2; have := h'.2.2.2; omega) (flip h.1.symm h'.1.symm) (h.2.1.trans h'.2.1.symm))) h2)

end Couplings

/-! ## C. The energies -/

namespace FieldModes

variable (M : FieldModes K)

/-- **The energy of a level over `ħ`**, in the frame that turns with the beams: the kinetic energy with the momentum of all photons, the energy of the excited state, and the photons themselves. `ω` is the frequency of the first beam, and `D` how far it is above the resonance, with `D < 0` below it. -/
noncomputable def levelEnergy (A : FlyingAtom) (photon : Space3) (D ω : ℝ) (a : Level K N) (κ : Space3) : ℝ :=
  A.c * ‖κ + A.p + (a.rung : ℝ) • (A.p' - A.p) + (if a.up then photon else 0) + M.recoiled photon a.photons + (2 * a.block : ℝ) • photon‖ ^ 2 - a.rung * A.freq - (if a.up then D else 0) + M.photonEnergy D a.photons - 2 * a.block * ω

/-- **The same with the numbers of photons**: `k₁ = photon` and `k₂ = photon - (p' - p)` are the momenta of a photon of each beam, `ω` and `ω - freq` their frequencies, and the atom has the frequency `ω - D`. -/
lemma levelEnergy_eq (A : FlyingAtom) (photon : Space3) (D ω : ℝ) (a : Level K N) (κ : Space3) :
    M.levelEnergy A photon D ω a κ = A.c * ‖κ + A.p + (a.site₁ : ℝ) • photon + (a.site₂ : ℝ) • (photon - (A.p' - A.p)) - ∑ k, ((a.photons k : ℕ) : ℝ) • M.momentum k‖ ^ 2 + (if a.up then ω - D else 0) - a.site₁ * ω - a.site₂ * (ω - A.freq) +
      ∑ k, ((a.photons k : ℕ) : ℝ) * (ω - D + M.offset k) := by
  have e1 : ((a.emitted : ℤ) : ℝ) = ∑ k, ((a.photons k : ℕ) : ℝ) := by unfold Level.emitted; push_cast; rfl
  have r1 : M.recoiled photon a.photons = (a.emitted : ℝ) • photon - ∑ k, ((a.photons k : ℕ) : ℝ) • M.momentum k := by
    rw [recoiled, e1, Finset.sum_smul, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => smul_sub _ _ _
  have r2 : M.photonEnergy D a.photons = ∑ k, ((a.photons k : ℕ) : ℝ) * (ω - D + M.offset k) - a.emitted * ω := by
    rw [photonEnergy, e1, Finset.sum_mul, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
  have v : κ + A.p + (a.rung : ℝ) • (A.p' - A.p) + (if a.up then photon else 0) + M.recoiled photon a.photons + (2 * a.block : ℝ) • photon =
      κ + A.p + (a.site₁ : ℝ) • photon + (a.site₂ : ℝ) • (photon - (A.p' - A.p)) - ∑ k, ((a.photons k : ℕ) : ℝ) • M.momentum k := by
    rw [r1, Level.site₁, Level.site₂]
    split_ifs <;> push_cast <;> module
  rw [levelEnergy, v, r2, Level.site₁, Level.site₂]
  split_ifs <;> push_cast <;> ring

/-- **The states of a step far from the resonance are about `2ω` apart.** -/
lemma gap_of_against {A : FlyingAtom} {photon : Space3} {D ω : ℝ} {a b : Level K N} {κ : Space3} (h : F.against φ₁ φ₂ a b ≠ 0) {k : ℝ} (ha : |M.levelEnergy A photon D 0 a κ| ≤ k) (hb : |M.levelEnergy A photon D 0 b κ| ≤ k) :
    2 * ω - 2 * k ≤ |M.levelEnergy A photon D ω a κ - M.levelEnergy A photon D ω b κ| := by
  obtain ⟨-, -, hb', -, -⟩ := against_ne_zero F φ₁ φ₂ h
  have e : ∀ c : Level K N, M.levelEnergy A photon D ω c κ = M.levelEnergy A photon D 0 c κ - 2 * c.block * ω := fun c => by unfold levelEnergy; ring
  rw [e a, e b, hb']
  push_cast
  refine le_trans ?_ (le_abs_self _)
  linarith [(abs_le.1 ha).1, (abs_le.1 hb).2]

end FieldModes

end PhyslibColdAtoms.Scattering
