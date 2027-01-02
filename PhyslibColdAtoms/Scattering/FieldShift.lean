/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.LowestState

/-!
# The quantum field shifts the energy of an atom

## Overview

An atom that flies through the quantum field without beams, in its ground state and without photons, can't emit a real photon. In `FieldWay` a bound on what the field does to it grows with the time of the flight. Here the bound doesn't: all states that the atom can reach lie far above the ground state, so by `LowestState` the field only
shifts the energy of each of its two states by a small number. What grows with the time is a phase, and this phase is known.

## Key results

* `ShiftedWay` : a way on which each of the two states only gets a phase. `SmallShift` : the shifts are at most `z` and have at most the slope `z`.
* `LightAtom.exists_frequency_shift_all` : **from one frequency on, the field only shifts the two energies, up to `z`, for a way of any length.** The shift may differ between the two states.

## Hypotheses

Those of `FieldWay`: an atom with finitely many levels, finitely many modes and at most `N` photons in each. The atom has no photons at the start of the way.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate ENNReal

/-! ## A. A way that only turns phases -/

/-- **On the way from `s₀` to `s₁` each of the two states of the ideal pulses only gets a phase**, up to `z`. The phase grows with the time at the rate `s`, which depends on the state and on the momentum. -/
def ShiftedWay {ρ : Type} [Fintype ρ] [DecidableEq ρ] (F : Lasers (Fin 2 ⊕ ρ) Space3) (D₁ : Set Space3) (s₀ s₁ : ℝ) (s : Fin 2 → Space3 → ℝ) (z : ℝ) : Prop :=
  ∀ a, ∃ W, F.Turns (fun _ => 0) s₀ s₁ W ∧ (∀ κ, W s₀ κ = 1) ∧ ∀ κ ∈ D₁, ‖vec fun j => W s₁ κ j (.inl a) - ph (-((s₁ - s₀) * s a κ)) * (Pi.single (.inl a) 1 : Fin 2 ⊕ ρ → ℂ) j‖ ≤ z

/-- **A field that shifts the two states** at the rates `s`, which are at most `z` and have at most the slope `z`. -/
structure SmallShift (s : Fin 2 → Space3 → ℝ) (z : ℝ) : Prop where
  slope : ∀ a κ κ', |s a κ - s a κ'| ≤ z * ‖κ - κ'‖
  size : ∀ a κ, |s a κ| ≤ z

/-! ## B. The shift of an atom in the quantum field -/

namespace LightAtom

variable {K : Type} [Fintype K] [DecidableEq K] {N : ℕ} {A : FlyingAtom} {ρ X Γ J : Type} {r : ρ → ℤ} {x : X → ℤ} {γ : Γ → ℤ} {level : J → Level K N}

omit [DecidableEq K] in
/-- **Every other state that the atom can reach on the way has given up photon pairs of the beams**, so it has a lower block. -/
lemma block_neg (R : Rungs r (dressedRung (Γ := Γ) (K := K) (N := N) x)) (out : ∀ f, (level f).block ≠ 0) {a : Fin 2} {j : Fin 2 ⊕ (ρ ⊕ (Dressed X Γ K N ⊕ J))} (hj : j ≠ .inl a)
    (h₁ : (atomLevel r x γ level j).site₁ = (atomLevel r x γ level (.inl a)).site₁) (h₂ : (atomLevel r x γ level j).site₂ = (atomLevel r x γ level (.inl a)).site₂) : (atomLevel r x γ level j).block ≤ -1 := by
  obtain ⟨L, hL⟩ : ∃ L, L = atomLevel r x γ level j := ⟨_, rfl⟩
  have em : 0 ≤ L.emitted := Finset.sum_nonneg fun k _ => Int.natCast_nonneg _
  have em0 : (atomLevel r x γ level (.inl a)).emitted = 0 := by simp [atomLevel, Level.emitted]
  rw [← hL] at h₁ h₂ ⊢
  have r1 : L.rung = ![0, 1] a := neg_injective h₂
  have s1 : L.emitted + 2 * L.block + (if L.up then 1 else 0) = 0 := by
    have k := h₁
    rw [Level.site₁, Level.site₁, em0, r1] at k
    simp only [atomLevel, Sum.elim_inl, Bool.false_eq_true, ite_false] at k
    linarith
  have u0 : (0 : ℤ) ≤ if L.up then 1 else 0 := by split_ifs <;> norm_num
  by_contra c
  have b0 : L.block = 0 := by omega
  rcases j with j | j | (⟨j, n⟩ | ⟨j, n⟩) | j
  · refine hj ?_
    rw [hL] at r1
    simp only [atomLevel, Sum.elim_inl] at r1
    fin_cases a <;> fin_cases j <;> simp_all
  · have o := R.other j
    rw [hL] at r1
    simp only [atomLevel, Sum.elim_inl, Sum.elim_inr] at r1
    fin_cases a
    · exact o.1 r1
    · exact o.2 r1
  · have up : L.up = true := by rw [hL]; rfl
    rw [b0, up] at s1; simp only [ite_true] at s1; omega
  · have e : L.emitted = 0 := by omega
    refine n.2 ?_
    have p : L.photons = n.1 := by rw [hL]; rfl
    rw [← p]
    funext k
    have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => Int.natCast_nonneg _).1 e k (Finset.mem_univ k)
    have k0 : ((L.photons k : ℕ) : ℤ) = 0 := this
    exact Fin.ext (by simpa using k0)
  · exact out j (by rw [hL] at b0; exact b0)

variable (M : FieldModes K) in
/-- The couplings on the way, which don't change with the time or the momentum. -/
noncomputable def wayMatrix (r : ρ → ℤ) (x : X → ℤ) (γ : Γ → ℤ) (level : J → Level K N) : Matrix (Fin 2 ⊕ (ρ ⊕ (Dressed X Γ K N ⊕ J))) (Fin 2 ⊕ (ρ ⊕ (Dressed X Γ K N ⊕ J))) ℂ :=
  Matrix.of fun i j => M.shake (atomLevel r x γ level j) (atomLevel r x γ level i) + conj (M.shake (atomLevel r x γ level i) (atomLevel r x γ level j))

variable {M : FieldModes K}

lemma wayMatrix_hermitian : (wayMatrix M r x γ level).IsHermitian := by
  ext i j; simp [wayMatrix, add_comm]

lemma wayMatrix_sites {i j : Fin 2 ⊕ (ρ ⊕ (Dressed X Γ K N ⊕ J))} (h : wayMatrix M r x γ level i j ≠ 0) :
    (atomLevel r x γ level i).site₁ = (atomLevel r x γ level j).site₁ ∧ (atomLevel r x γ level i).site₂ = (atomLevel r x γ level j).site₂ := by
  by_contra c
  refine h ?_
  rw [wayMatrix, Matrix.of_apply, FieldModes.shake, FieldModes.shake, ite_eq_right fun k => c k.2, ite_eq_right fun k => c ⟨k.2.1.symm, k.2.2.symm⟩]
  simp

lemma wayMatrix_self (i : Fin 2 ⊕ (ρ ⊕ (Dressed X Γ K N ⊕ J))) : wayMatrix M r x γ level i i = 0 := by simp [wayMatrix, FieldModes.shake]

lemma norm_wayMatrix_le {Q : ℝ} (Q0 : 0 ≤ Q) (hQ : ∀ n n' : Photons K N, ‖M.emit n n'‖ ≤ Q) (i j : Fin 2 ⊕ (ρ ⊕ (Dressed X Γ K N ⊕ J))) : ‖wayMatrix M r x γ level i j‖ ≤ 2 * Q := by
  have one : ∀ a b : Level K N, ‖M.shake a b‖ ≤ Q := fun a b => by
    unfold FieldModes.shake; split_ifs
    · exact hQ _ _
    · simpa using Q0
  rw [wayMatrix, Matrix.of_apply, two_mul]
  refine (norm_add_le _ _).trans (add_le_add (one _ _) ?_)
  rw [RCLike.norm_conj]; exact one _ _

variable [Fintype ρ] [Fintype X] [Fintype Γ] [Fintype J] [DecidableEq (ρ ⊕ (Dressed X Γ K N ⊕ J))]

/-- **On the way the quantum field only shifts the energy of the atom, for as long as we like.** From one frequency on, for all light within `q` with the detuning `D`, the shift and its slope are at most `z`, and so is what else happens to the atom. The frequency doesn't depend on the time `s₁ - s₀` that the way takes. -/
theorem exists_frequency_shift_all (D q : ℝ) {D₁ : Set Space3} {R z : ℝ} (hR : ∀ κ ∈ D₁, ‖κ‖ ≤ R) (level : J → Level K N) (out : ∀ f, (level f).block ≠ 0) (hz : 0 < z) :
    ∃ ω₀ : ℝ, ∀ {M : FieldModes K} {photon : Space3} {ℓ : LightAtom A r (dressedRung (Γ := Γ) (K := K) (N := N) x)}, ℓ.InField M γ photon → ℓ.mirror.D = D → M.Within photon q →
      ∀ ω ≥ ω₀, ∃ s, SmallShift s z ∧ ∀ s₀ s₁ : ℝ, s₀ ≤ s₁ → ShiftedWay (ℓ.onTheWay γ level M ω s₀ s₁) D₁ s₀ s₁ s z := by
  obtain ⟨Q, eQ⟩ : ∃ Q, Q = |q| * √(N + 1) := ⟨_, rfl⟩
  have Q0 : 0 ≤ Q := by rw [eQ]; positivity
  obtain ⟨k₀, hk₀⟩ := FieldModes.exists_energy_le A D R q (atomLevel r x γ level)
  obtain ⟨u, u0, hu⟩ := FieldModes.exists_kick_le A D q (atomLevel r x γ level)
  obtain ⟨v, hv⟩ : ∃ v, v = (Fintype.card (Fin 2 ⊕ (ρ ⊕ (Dressed X Γ K N ⊕ J))) : ℝ) * (2 * Q) + 1 := ⟨_, rfl⟩
  have v0 : 0 < v := by rw [hv]; positivity
  obtain ⟨w, hw⟩ : ∃ w, w = 2 * A.c * u := ⟨_, rfl⟩
  have w0 : 0 ≤ w := by rw [hw]; have := A.c_pos; positivity
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min 1 (z / (2 + v + w)) := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; positivity
  have δ1 : δ ≤ 1 := by rw [hδ]; exact min_le_left _ _
  have δz : δ * (2 + v + w) ≤ z := by rw [← le_div_iff₀ (by positivity), hδ]; exact min_le_right _ _
  have δv : 0 ≤ δ * v := by positivity
  have δw : 0 ≤ δ * w := by positivity
  refine ⟨|k₀| + (v + v / δ), fun {M photon ℓ} e hD within ω hω => ?_⟩
  have hp : ℓ.photon = photon := by obtain ⟨_, _, _, _, _, _, rfl⟩ := e; rfl
  obtain ⟨E, hE⟩ : ∃ E : Fin 2 ⊕ (ρ ⊕ (Dressed X Γ K N ⊕ J)) → Space3 → ℝ, E = fun i κ => M.levelEnergy A photon D ω (atomLevel r x γ level i) κ := ⟨_, rfl⟩
  have hE0 : ∀ i κ, E i κ = M.levelEnergy A photon D 0 (atomLevel r x γ level i) κ - 2 * (atomLevel r x γ level i).block * ω := fun i κ => by rw [hE]; unfold FieldModes.levelEnergy; ring
  have vd : 0 < v / δ := by positivity
  have hQ : ∀ n n' : Photons K N, ‖M.emit n n'‖ ≤ Q := fun n n' => (within.emit_le n n').trans (by rw [eQ]; exact mul_le_mul_of_nonneg_right (le_abs_self q) (Real.sqrt_nonneg _))
  obtain ⟨B, hB⟩ : ∃ B, B = wayMatrix M r x γ level := ⟨_, rfl⟩
  have small : v / (v + v / δ - v) = δ := by field_simp; ring
  have one : ∀ a : Fin 2, ∃ s : Space3 → ℝ, (∀ κ κ', |s κ - s κ'| ≤ w * δ ^ 2 * ‖κ - κ'‖) ∧ (∀ κ, |s κ| ≤ v * δ) ∧ ∀ κ ∈ D₁, ∃ y : Fin 2 ⊕ (ρ ⊕ (Dressed X Γ K N ⊕ J)) → ℂ, y (.inl a) = 1 ∧
      (∀ i, E i κ * y i + ∑ j, B i j * y j = (E (.inl a) κ + s κ : ℝ) * y i) ∧ ‖vec (y - Pi.single (.inl a) 1)‖ ≤ δ := fun a => by
    have k := exists_low_shift (E := E) (D := D₁) (B := B) (by rw [hB]; exact wayMatrix_hermitian) (v := v) (G := v + v / δ) (w := w) v0.le w0 (by linarith) (fun i => ?_) (a := .inl a) (by rw [hB]; exact wayMatrix_self _)
      (C := fun j => (atomLevel r x γ level j).site₁ = (atomLevel r x γ level (.inl a)).site₁ ∧ (atomLevel r x γ level j).site₂ = (atomLevel r x γ level (.inl a)).site₂) ⟨rfl, rfl⟩ (fun i j h => ?_) (fun κ hκ j c hj => ?_) (fun j κ κ' => ?_)
    · rwa [small] at k
    · refine (Finset.sum_le_card_nsmul _ _ (2 * Q) fun j _ => by rw [hB]; exact norm_wayMatrix_le Q0 hQ i j).trans ?_
      rw [nsmul_eq_mul, Finset.card_univ, hv]; linarith
    · rw [hB] at h
      obtain ⟨h1, h2⟩ := wayMatrix_sites h
      rw [h1, h2]
    · have b : ((atomLevel r x γ level j).block : ℝ) ≤ -1 := by exact_mod_cast block_neg ℓ.rungs out hj c.1 c.2
      have b' : (atomLevel r x γ level (.inl a)).block = 0 := rfl
      have k1 := abs_le.1 (hk₀ M photon within j κ (hR κ hκ))
      have k2 := abs_le.1 (hk₀ M photon within (.inl a) κ (hR κ hκ))
      rw [hE0, hE0, b']
      have a0 := le_abs_self k₀
      have ω0 : 0 ≤ ω := by have := abs_nonneg k₀; linarith
      have := mul_le_mul_of_nonneg_right b ω0
      push_cast
      nlinarith
    · rw [hE0, hE0, hE0, hE0, hw]
      refine le_trans (le_of_eq ?_) (hu M photon within j (.inl a) κ κ')
      congr 1; ring
  choose s slope size y ya sharp near using one
  have δδ : δ ^ 2 ≤ δ := by nlinarith
  refine ⟨s, ⟨fun a κ κ' => (slope a κ κ').trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)), fun a κ => (size a κ).trans (by linarith)⟩, fun s₀ s₁ hs a => ?_⟩
  · have := mul_le_mul_of_nonneg_left δδ w0; linarith
  obtain ⟨⟨b, b', o⟩, -⟩ := ℓ.onTheWay_wayLasers (γ := γ) (M := M) (ω := ω) out s₀ s₁
  obtain ⟨W, tW, W0⟩ := exists_turns_sound o.toSound (u := fun _ => (0 : Space3)) measurable_const hs
  have en : ∀ i κ, (ℓ.onTheWay γ level M ω s₀ s₁).energy i κ = E i κ := fun i κ => (e.emission_energy i κ).trans (by rw [hE, hp, hD])
  refine ⟨W, tW, W0, fun κ hκ => ?_⟩
  refine (tW.stays_sharp o.hermitian hs W0 (B := B) (fun σ hσ i j => ?_) (ya a κ hκ) (l := s a κ) (fun i => ?_)).trans ((mul_le_mul_of_nonneg_left (near a κ hκ) (by norm_num)).trans (by linarith))
  · rw [hB]; exact onTheWay_apply out hσ i j 0
  · rw [en, en]; exact sharp a κ hκ i

end LightAtom

end PhyslibColdAtoms.Scattering
