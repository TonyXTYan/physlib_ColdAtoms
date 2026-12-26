/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.WholeLightExist

/-!
# Virtual photons

## Overview

An atom also couples to the modes of the light field in ways that don't keep the energy: it goes up and emits a photon, or goes down and takes one up. The rotating-wave approximation leaves these steps out. They go on without the beams too. This file adds them for the whole times that the lasers of the two pulses are taken for.
In the frame of `WholeLight` they join states of neighbouring blocks, about twice the frequency of the light apart, so `FarCouplings` bounds them too.

## Key results

* `AtomLasers.always` : lasers with further couplings that act all the time that the lasers are taken for, `AtomLasers.Ideal.always` : **they stay near ideal**.
* `FieldModes.rise` : the atom goes up and emits a photon. `FieldModes.shake_eq` : with `FieldModes.fall` this is the whole coupling to the electric field of the modes.

## Hypotheses

A finite number of states and modes. The couplings act during the times that the lasers of the two pulses are taken for, `[0, σ]` and `[ρ₀, ρ']`, and not on the flight between them.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate ENNReal

/-! ## A. Couplings that act all the time -/

section Always

variable {ρ : Type} [Fintype ρ] {A : FlyingAtom} {B : ℝ}

/-- **Lasers with further couplings `C` that act all the time**: during the times `[0, σ]` of the mirror pulse, and during the times `[ρ₀, ρ']` of the splitting pulse, also while the beams are off. On the flight between these times nothing acts. -/
noncomputable def AtomLasers.always (k : AtomLasers A ρ Unit B) (C : Fin 2 ⊕ ρ → Fin 2 ⊕ ρ → ℂ) (σ ρ₀ ρ' : ℝ) (hB : 1 ≤ B) (hM : (k.mirror ()).Apart C) (hS : ∀ φ, (k.split () φ).Apart C) : AtomLasers A ρ Unit B where
  energy := k.energy
  continuous_energy := k.continuous_energy
  energy_two := k.energy_two
  mirror _ := (k.mirror ()).withFar C (fun _ => 1) 0 σ fun _ => 1
  split _ φ := (k.split () φ).withFar C (fun _ => 1) ρ₀ (ρ' - ρ₀) fun _ => 1
  mirror_energy _ := k.mirror_energy ()
  split_energy _ φ := k.split_energy () φ
  one _ φ := by
    obtain ⟨M, h₁, h₂⟩ := k.one () φ
    obtain ⟨M₁, q₁⟩ := hM.oneAtom (p := fun _ => 1) (s₀ := 0) (T := σ) (h := fun _ => 1) h₁ continuous_const continuous_const fun v => by simpa using hB
    obtain ⟨M₂, q₂⟩ := (hS φ).oneAtom (p := fun _ => 1) (s₀ := ρ₀) (T := ρ' - ρ₀) (h := fun _ => 1) h₂ continuous_const continuous_const fun v => by simpa using hB
    exact ⟨max M₁ M₂, q₁.mono (le_max_left _ _) le_rfl, q₂.mono (le_max_right _ _) le_rfl⟩
  turn := k.turn
  norm_turn := k.norm_turn

variable {k : AtomLasers A ρ Unit B} {C : Fin 2 ⊕ ρ → Fin 2 ⊕ ρ → ℂ} {σ ρ₀ ρ' : ℝ} {hB : 1 ≤ B} {hM : (k.mirror ()).Apart C} {hS : ∀ φ, (k.split () φ).Apart C}

lemma AtomLasers.uniform_always (u : k.Uniform ()) : (k.always C σ ρ₀ ρ' hB hM hS).Uniform () :=
  ⟨uniform_withFar (fun _ => 1) 0 σ u.mirror uniformContinuous_const, fun φ => uniform_withFar (fun _ => 1) ρ₀ (ρ' - ρ₀) (u.split φ) uniformContinuous_const⟩

/-- **What the bounds need of such couplings**: `v` bounds the sum of the couplings of each state, `G` the differences of the energies of the states that they join, and `a` how fast the lasers can change the states at any time and place. -/
structure AtomLasers.Shaken (k : AtomLasers A ρ Unit B) (C : Fin 2 ⊕ ρ → Fin 2 ⊕ ρ → ℂ) (D₁ : Set Space3) (a v G : ℝ) : Prop where
  v_nonneg : 0 ≤ v
  row : ∀ i, ∑ j, ‖C i j‖ ≤ v
  a_nonneg : 0 ≤ a
  G_pos : 0 < G
  gap : ∀ κ ∈ D₁, ∀ i j, C i j ≠ 0 → G ≤ |k.energy i κ - k.energy j κ|
  mirror_rate : ∀ (u : Space3 → Space3) s κ x, ‖(k.mirror ()).turnRate u s κ x‖ ≤ a * ‖x‖
  split_rate : ∀ φ (u : Space3 → Space3) s κ x, ‖(k.split () φ).turnRate u s κ x‖ ≤ a * ‖x‖

/-- **The lasers stay near ideal** with such couplings. -/
theorem AtomLasers.Ideal.always [DecidableEq ρ] {D₁ : Set Space3} {z w a v G : ℝ} (h : k.Ideal D₁ σ ρ₀ ρ' z w) (hσ : 0 ≤ σ) (hρ : ρ₀ ≤ ρ') (H : k.Shaken C D₁ a v G) : (k.always C σ ρ₀ ρ' hB hM hS).Ideal D₁ σ ρ₀ ρ' (z + farOff a v 0 G σ) (w + farOff a v 0 G (ρ' - ρ₀)) := by
  obtain ⟨v0, row, a0, hG, gap, rateM, rateS⟩ := H
  obtain ⟨γ, η, g, e, t, m, s⟩ := h
  refine ⟨γ, η, g, e, t, fun i => ?_, fun φ d => ?_⟩
  · obtain ⟨M, h₁, -⟩ := k.one () 0
    exact NearIdeal.withFar (p := fun _ => 1) (p' := fun _ => 0) (h := fun _ => 1) hM h₁ (fun s => hasDerivAt_const s 1) continuous_const (fun v => by simpa using hB) (A.continuous_velocity i).measurable hσ le_rfl (by rw [zero_add]) v0 row a0 hG
      (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp) (fun κ hκ i j c => by rw [k.mirror_energy]; exact gap κ hκ i j c) (fun s _ κ _ x => rateM _ s κ x) (m i)
  · obtain ⟨M, -, h₂⟩ := k.one () φ
    exact NearIdeal.withFar (p := fun _ => 1) (p' := fun _ => 0) (h := fun _ => 1) (hS φ) h₂ (fun s => hasDerivAt_const s 1) continuous_const (fun v => by simpa using hB) (((A.continuous_velocity d.1).add (A.continuous_velocity d.2)).const_smul (1 / 2 : ℝ)).measurable
      (by linarith) le_rfl (by linarith) v0 row a0 hG (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp) (fun κ hκ i j c => by rw [k.split_energy]; exact gap κ hκ i j c) (fun s _ κ _ x => rateS φ _ s κ x) (s φ d)

/-- Lasers with bounded rates between any two states. -/
lemma Lasers.norm_turnRate_le {ι S : Type*} [Fintype ι] {L : Lasers ι S} {q : ℝ} (q0 : 0 ≤ q) (h : ∀ i j s v, ‖L.strength i j s * L.profile i j v‖ ≤ q) (u : S → S) (s : ℝ) (κ : S) (x : EuclideanSpace ℂ ι) : ‖L.turnRate u s κ x‖ ≤ Fintype.card ι * q * ‖x‖ := by
  have row : ∀ f : ι → ℂ, (∀ i, ‖f i‖ ≤ q) → ∑ i, ‖f i‖ ≤ Fintype.card ι * q := fun f hf => by
    refine (Finset.sum_le_sum fun i _ => hf i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have n : ∀ i j, ‖L.rate u s κ i j‖ ≤ q := fun i j => by
    rw [Lasers.rate, ← mul_assoc, norm_mul, norm_ph, mul_one]; exact h i j s _
  have b := (band_of_sums (c := fun i j => L.rate u s κ i j) (by positivity) (fun i => row _ fun j => n i j) fun j => row _ fun i => n i j).norm_le (q := fun i j => L.rate u s κ i j) (r := 1) (fun j => x j) (fun i j => by rw [one_mul, norm_mul]) zero_le_one
  rw [one_mul] at b
  refine le_trans (le_of_eq ?_) b
  have e : L.turnRate u s κ x = (-Complex.I) • vec fun i => ∑ j, L.rate u s κ i j * x j := by ext i; simp [Lasers.turnRate]
  rw [e, norm_smul, norm_neg, Complex.norm_I, one_mul]

end Always

/-! ## B. Up with a photon -/

variable {K : Type} [Fintype K] [DecidableEq K] {N : ℕ}

namespace FieldModes

variable (M : FieldModes K)

/-- **The coupling of the atom to the electric field of the modes**, for a step that emits a photon: the atom changes its inner state, and the beams keep their photons. -/
noncomputable def shake (a b : Level K N) : ℂ := if a.up ≠ b.up ∧ b.site₁ = a.site₁ ∧ b.site₂ = a.site₂ then M.emit b.photons a.photons else 0

/-- **The atom goes up and emits a photon.** -/
noncomputable def rise (a b : Level K N) : ℂ := if a.up then 0 else M.shake a b

lemma emitted_of_emit {a b : Level K N} (h : M.emit b.photons a.photons ≠ 0) : b.emitted = a.emitted + 1 := by
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have ad : Added k b.photons a.photons := by by_contra c; exact hk (ite_eq_right c)
  have s : ∑ j : K, (if j = k then (1 : ℤ) else 0) = 1 := by simp
  rw [Level.emitted, Level.emitted, ← s, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [ad j]; push_cast; rfl

/-- **Both kinds of steps together.** -/
lemma shake_eq (a b : Level K N) : M.shake a b = M.fall a b + M.rise a b := by
  by_cases z : M.emit b.photons a.photons = 0
  · simp [shake, fall, rise, z]
  have e := M.emitted_of_emit z
  rcases ha : a.up with _ | _ <;> rcases hb : b.up with _ | _
  · simp [shake, fall, rise, ha, hb]
  · simp [shake, fall, rise, ha, hb]
  · have : (b.site₁ = a.site₁ ∧ b.site₂ = a.site₂) ↔ (b.block = a.block ∧ b.rung = a.rung) := by
      simp only [Level.site₁, Level.site₂, ha, hb, e, ite_true, Bool.false_eq_true, ite_false]; omega
    simp [shake, fall, rise, ha, hb, this]
  · simp [shake, fall, rise, ha, hb]

lemma rise_ne_zero {a b : Level K N} (h : M.rise a b ≠ 0) : a.up = false ∧ b.up = true ∧ a.block = b.block + 1 ∧ b.rung = a.rung ∧ b.photons ≠ a.photons := by
  unfold rise shake at h
  split_ifs at h with u c
  · exact absurd rfl h
  · have u' : a.up = false := by simpa using u
    have ub : b.up = true := by have := c.1; rw [u'] at this; simpa using this
    have e := M.emitted_of_emit h
    obtain ⟨-, c1, c2⟩ := c
    simp only [Level.site₁, Level.site₂, u', ub, e, ite_true, Bool.false_eq_true, ite_false] at c1 c2
    exact ⟨u', ub, by omega, by omega, fun k => h (by rw [k, emit_self])⟩
  · exact absurd rfl h

lemma norm_rise_le {Q : ℝ} (hQ : ∀ n n' : Photons K N, ‖M.emit n' n‖ ≤ Q) (a b : Level K N) : ‖M.rise a b‖ ≤ Q := by
  have Q0 : 0 ≤ Q := (norm_nonneg _).trans (hQ 0 0)
  unfold rise shake
  split_ifs
  · simpa using Q0
  · exact hQ _ _
  · simpa using Q0

/-- **All these steps** between the states with the levels `level`. -/
noncomputable def virtual {ι : Type*} (level : ι → Level K N) (i j : ι) : ℂ := M.rise (level j) (level i) + conj (M.rise (level i) (level j))

variable {ι : Type*} {level : ι → Level K N}

lemma virtual_symm (i j : ι) : conj (M.virtual level i j) = M.virtual level j i := by
  rw [virtual, virtual, map_add, Complex.conj_conj, add_comm]

lemma virtual_ne_zero {i j : ι} (h : M.virtual level i j ≠ 0) : M.rise (level j) (level i) ≠ 0 ∨ M.rise (level i) (level j) ≠ 0 := by
  by_contra c
  push Not at c
  exact h (by rw [virtual, c.1, c.2, map_zero, add_zero])

lemma sum_virtual_le [Fintype ι] {Q : ℝ} (hQ : ∀ n n' : Photons K N, ‖M.emit n' n‖ ≤ Q) (i : ι) : ∑ j, ‖M.virtual level i j‖ ≤ Fintype.card ι * (2 * Q) := by
  have n : ∀ j, ‖M.virtual level i j‖ ≤ 2 * Q := fun j => by
    refine (norm_add_le _ _).trans ?_
    rw [RCLike.norm_conj]
    linarith [M.norm_rise_le hQ (level i) (level j), M.norm_rise_le hQ (level j) (level i)]
  refine (Finset.sum_le_sum fun j _ => n j).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

omit [DecidableEq K] in
/-- **States in neighbouring blocks are about `2ω` apart.** -/
lemma gap_of_block {A : FlyingAtom} {photon : Space3} {D ω : ℝ} {a b : Level K N} {κ : Space3} (h : b.block = a.block + 1) {k : ℝ} (ha : |M.levelEnergy A photon D 0 a κ| ≤ k) (hb : |M.levelEnergy A photon D 0 b κ| ≤ k) :
    2 * ω - 2 * k ≤ |M.levelEnergy A photon D ω a κ - M.levelEnergy A photon D ω b κ| := by
  have e : ∀ c : Level K N, M.levelEnergy A photon D ω c κ = M.levelEnergy A photon D 0 c κ - 2 * c.block * ω := fun c => by unfold levelEnergy; ring
  rw [e a, e b, h]
  push_cast
  refine le_trans ?_ (le_abs_self _)
  linarith [(abs_le.1 ha).1, (abs_le.1 hb).2]

end FieldModes

end PhyslibColdAtoms.Scattering
