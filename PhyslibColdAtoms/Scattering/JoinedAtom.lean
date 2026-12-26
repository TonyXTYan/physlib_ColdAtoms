/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.LightCounter

/-!
# An atom with further states

## Overview

The part of the light that turns against an atom takes it to states that the rest of the light doesn't reach. This file adds such states to an atom in light, together with all that couples them to each other. They change nothing in the bounds on the light.

## Key results

* `Lasers.side` : two sets of states that don't see each other.
* `LightAtom.Further` : further states, `LightAtom.join` : the atom with them.
* `LightAtom.Beams.join`, `LightAtom.Even.join`, `LightAtom.join_off` : **the bounds on the light stay as they are.**

## Hypotheses

None beyond those of `LightAtom`.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate

/-! ## A. States side by side -/

section Side

variable {ε₁ ε₂ S : Type*}

/-- **Two sets of states that don't see each other.** -/
def Lasers.side (P : Lasers ε₁ S) (Q : Lasers ε₂ S) : Lasers (ε₁ ⊕ ε₂) S where
  energy := Sum.elim P.energy Q.energy
  strength i j s :=
    match i, j with
    | .inl e, .inl e' => P.strength e e' s
    | .inr e, .inr e' => Q.strength e e' s
    | _, _ => 0
  profile i j v :=
    match i, j with
    | .inl e, .inl e' => P.profile e e' v
    | .inr e, .inr e' => Q.profile e e' v
    | _, _ => 0

variable {P : Lasers ε₁ S} {Q : Lasers ε₂ S}

/-- Each set of states changes by itself. -/
lemma through_side [Fintype ε₁] [Fintype ε₂] (s : ℝ) (v : S) (y : ε₁ ⊕ ε₂ → ℂ) :
    through (fun i j => (P.side Q).strength i j s * (P.side Q).profile i j v) y =
      Sum.elim (through (fun i j => P.strength i j s * P.profile i j v) fun e => y (.inl e)) (through (fun i j => Q.strength i j s * Q.profile i j v) fun e => y (.inr e)) := by
  funext i
  rcases i with i | i <;> simp [through, Fintype.sum_sum_type, Lasers.side]

lemma norm_vec_elim_sq [Fintype ε₁] [Fintype ε₂] (y : ε₁ → ℂ) (z : ε₂ → ℂ) : ‖vec (Sum.elim y z)‖ ^ 2 = ‖vec y‖ ^ 2 + ‖vec z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]; rfl

/-- Both sets of states change at most at the rate `a`, so all of them do. -/
lemma norm_through_side_le [Fintype ε₁] [Fintype ε₂] {a : ℝ} (a0 : 0 ≤ a) {s : ℝ} {v : S} (hP : ∀ y, ‖vec (through (fun i j => P.strength i j s * P.profile i j v) y)‖ ≤ a * ‖vec y‖)
    (hQ : ∀ y, ‖vec (through (fun i j => Q.strength i j s * Q.profile i j v) y)‖ ≤ a * ‖vec y‖) (y : ε₁ ⊕ ε₂ → ℂ) : ‖vec (through (fun i j => (P.side Q).strength i j s * (P.side Q).profile i j v) y)‖ ≤ a * ‖vec y‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  have e : y = Sum.elim (fun e => y (.inl e)) fun e => y (.inr e) := by funext i; rcases i with i | i <;> rfl
  have ey : ‖vec y‖ ^ 2 = ‖vec fun e => y (.inl e)‖ ^ 2 + ‖vec fun e => y (.inr e)‖ ^ 2 := by rw [← norm_vec_elim_sq, ← e]
  rw [through_side, norm_vec_elim_sq, mul_pow, ey, mul_add, ← mul_pow, ← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hP _) 2) (pow_le_pow_left₀ (norm_nonneg _) (hQ _) 2)

/-- The excited states don't go on to the further ones. -/
lemma PassOn.side [Fintype ε₁] [Fintype ε₂] {m : ε₁ → Option ℤ} {s : ℝ} {v : S} {β : ℝ} (h : PassOn m (fun i j => P.strength i j s * P.profile i j v) β) :
    PassOn (Sum.elim m fun _ : ε₂ => none) (fun i j => (P.side Q).strength i j s * (P.side Q).profile i j v) β := fun y hy => by
  have far : (fun e => y (.inr e)) = 0 := funext fun e => hy (.inr e) rfl
  have e : y = Sum.elim (fun e => y (.inl e)) fun e => y (.inr e) := by funext i; rcases i with i | i <;> rfl
  have z : through (fun i j => Q.strength i j s * Q.profile i j v) 0 = 0 := by funext i; simp [through]
  have one : ∀ x : ε₁ → ℂ, ‖vec (Sum.elim x (0 : ε₂ → ℂ))‖ = ‖vec x‖ := fun x => by
    rw [norm_vec, norm_vec, Fintype.sum_sum_type]; simp
  have ey : ‖vec y‖ = ‖vec fun e => y (.inl e)‖ := by rw [← one, ← far, ← e]
  rw [through_side, far, z, one, ey]
  exact h _ fun e he => hy (.inl e) he

lemma uniform_side [UniformSpace S] (hP : ∀ i j, UniformContinuous (P.profile i j)) (hQ : ∀ i j, UniformContinuous (Q.profile i j)) (i j : ε₁ ⊕ ε₂) : UniformContinuous ((P.side Q).profile i j) := by
  rcases i with i | i <;> rcases j with j | j
  exacts [hP i j, uniformContinuous_const, uniformContinuous_const, hQ i j]

variable [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S]

lemma Lasers.OneAtom.mono [Fintype ε₁] {A A' B B' : ℝ} (h : P.OneAtom A B) (hA : A ≤ A') (hB : B ≤ B') : P.OneAtom A' B' :=
  ⟨⟨h.regular.mono hA hB, h.nonneg.trans hA, h.hermitian, h.switched⟩, h.bound.trans hB, h.diag⟩

lemma Lasers.OneAtom.side [Fintype ε₁] [Fintype ε₂] {A B : ℝ} (hP : P.OneAtom A B) (hQ : Q.OneAtom A B) : (P.side Q).OneAtom A B := by
  refine ⟨⟨⟨fun i => ?_, fun i j => ?_, fun i j s => ?_, fun i j v => ?_⟩, hP.nonneg, fun i j s v => ?_, ?_⟩, hP.bound, fun i s => ?_⟩
  · rcases i with i | i
    exacts [hP.regular.energy i, hQ.regular.energy i]
  · rcases i with i | i <;> rcases j with j | j
    exacts [hP.regular.profile i j, continuous_const, continuous_const, hQ.regular.profile i j]
  · rcases i with i | i <;> rcases j with j | j <;> simp only [Lasers.side, norm_zero]
    exacts [hP.regular.strength_le i j s, hP.nonneg, hP.nonneg, hQ.regular.strength_le i j s]
  · rcases i with i | i <;> rcases j with j | j <;> simp only [Lasers.side, norm_zero]
    exacts [hP.regular.profile_le i j v, hP.bound, hP.bound, hQ.regular.profile_le i j v]
  · rcases i with i | i <;> rcases j with j | j <;> simp only [Lasers.side, mul_zero, map_zero]
    exacts [hP.hermitian i j s v, hQ.hermitian i j s v]
  · have c : Continuous fun (x : (ε₁ → ε₁ → ℂ) × (ε₂ → ε₂ → ℂ)) (i j : ε₁ ⊕ ε₂) => (match i, j with
      | .inl e, .inl e' => x.1 e e'
      | .inr e, .inr e' => x.2 e e'
      | _, _ => 0 : ℂ) := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      rcases i with i | i <;> rcases j with j | j <;> dsimp only <;> fun_prop
    refine (congrArg Lasers.Switched ?_).mp ((hP.switched.prodMk hQ.switched).map c)
    funext s i j
    rcases i with i | i <;> rcases j with j | j <;> rfl
  · rcases i with i | i
    exacts [hP.diag i s, hQ.diag i s]

end Side

/-! ## B. The atom -/

namespace LightAtom

/-- **Further states of an atom**, with their energies and all that couples them to each other during the two pulses. -/
structure Further (A : FlyingAtom) (F : Type) where
  around : Lasers F Space3
  around' : ℝ → Lasers F Space3
  energy_eq : ∀ φ, (around' φ).energy = around.energy
  free : ∀ e, FlyingAtom.Kinetic₁ A.c (around.energy e)

variable {A : FlyingAtom} {ρ ε F : Type} {r : ρ → ℤ} {m : ε → Option ℤ}

lemma _root_.PhyslibColdAtoms.Scattering.Rungs.join (R : Rungs r m) : Rungs r (Sum.elim m fun _ : F => none) := by
  have start : ∀ {n : ℤ}, (∃ e, m e = some n) → ∃ e : ε ⊕ F, Sum.elim m (fun _ => none) e = some n := fun ⟨e, he⟩ => ⟨.inl e, he⟩
  refine ⟨R.near, R.other, fun e e' n h h' => ?_, start R.below, start R.zero, start R.one⟩
  rcases e with e | e <;> rcases e' with e' | e' <;> simp only [Sum.elim_inl, Sum.elim_inr, reduceCtorEq] at h h'
  rw [R.far e e' n h h']

/-- **The atom with further states.** -/
def join (ℓ : LightAtom A r m) (f : Further A F) : LightAtom A r (Sum.elim m fun _ : F => none) where
  photon := ℓ.photon
  mirror := ℓ.mirror
  split := ℓ.split
  same := ℓ.same
  rungs := ℓ.rungs.join
  mirror_eq := ℓ.mirror_eq
  split_eq := ℓ.split_eq
  around := ℓ.around.side f.around
  around' φ := (ℓ.around' φ).side (f.around' φ)
  energy_eq φ := by simp only [Lasers.side, ℓ.energy_eq, f.energy_eq]
  free e := by
    rcases e with e | e
    exacts [ℓ.free e, f.free e]
  excited e k h κ := by
    rcases e with e | e
    · exact ℓ.excited e k h κ
    · simp at h

variable {ℓ : LightAtom A r m} {f : Further A F}

/-- The pulses are off by as much as before. -/
lemma join_off (w w' V β Y : ℝ) : (ℓ.join f).off w w' V β Y = ℓ.off w w' V β Y := rfl

/-- **The bounds on the light hold for the atom with the further states.** -/
lemma Beams.join [Fintype ε] [Fintype F] {D₁ : Set Space3} {B w w' V β Y gM gS : ℝ} (c : ℓ.Beams D₁ B w w' V β Y gM gS) (tame : ∀ φ, ∃ M, f.around.OneAtom M (max 1 B) ∧ (f.around' φ).OneAtom M (max 1 B)) :
    (ℓ.join f).Beams D₁ B w w' V β Y gM gS := by
  refine ⟨c.mirror_le, c.split_le, c.mirror_field, c.mirror_slope, c.split_field, c.split_slope, c.doppler_nonneg, c.doppler, c.β_nonneg, fun φ => ?_, fun s v => (c.passOn s v).side, fun φ s v => (c.passOn' φ s v).side, c.shift_nonneg, c.mirror_shift, c.split_shift⟩
  obtain ⟨M₁, a₁, b₁⟩ := c.tame φ
  obtain ⟨M₂, a₂, b₂⟩ := tame φ
  exact ⟨max M₁ M₂, (a₁.mono (le_max_left _ _) le_rfl).side (a₂.mono (le_max_right _ _) le_rfl), (b₁.mono (le_max_left _ _) le_rfl).side (b₂.mono (le_max_right _ _) le_rfl)⟩

/-- The profiles stay uniformly continuous. -/
lemma Even.join (h : ℓ.Even) (h₁ : ∀ i j, UniformContinuous (f.around.profile i j)) (h₂ : ∀ φ i j, UniformContinuous ((f.around' φ).profile i j)) : (ℓ.join f).Even :=
  ⟨h.mirror, h.split, uniform_side h.around h₁, fun φ => uniform_side (h.around' φ) (h₂ φ)⟩

end LightAtom

end PhyslibColdAtoms.Scattering
