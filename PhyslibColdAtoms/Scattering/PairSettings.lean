/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.LadderPair
import PhyslibColdAtoms.Scattering.OneAtomFlow

/-!
# The outcome of one atom doesn't depend on the laser phase of the other

## Overview

The two atoms of a pair fly through a mirror pulse and a splitting pulse each. Their motion is that of the first atom followed by that of the second one, so what is read off from the first atom at the end is the same as
something read off from the pair at its start, whatever the lasers of the second atom do. The operations on the two atoms commute. The local
observable pulled back to the start is independent of the remote laser setting. This holds even for
an entangled pair and is compatible with a CHSH violation. Bell local causality would also require
the joint probabilities to factor given a shared variable whose distribution is independent of the
settings. The operator identities supply no such model.

## Key results

* `onFirst`, `onSecond` : operators that act on one atom of a pair. `onFirst_onSecond_comm` : they commute.
* `pushMap_pair` : **the push of a pair is a push of its first atom and one of its second atom.**
* `PairPulses.exists_outcome₁`, `PairPulses.exists_outcome₂` : **the outcome of one atom comes from a state at the start that doesn't depend on the lasers of the other atom.**

## Hypotheses

Real lasers (`Lasers.Hermitian`) that are switched on and off, with bounded strengths and profiles, and no force between the atoms during the pulses.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate

/-! ## A. Operators on one atom -/

section Operators

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

/-- An operator that acts on the first index. -/
noncomputable def onFirst (a : ι₁ → ι₁ → P →L[ℂ] P) : (ι₁ × ι₂ → P) →L[ℂ] (ι₁ × ι₂ → P) := ContinuousLinearMap.pi fun i => ∑ j, a i.1 j ∘L ContinuousLinearMap.proj (j, i.2)

/-- An operator that acts on the second index. -/
noncomputable def onSecond (b : ι₂ → ι₂ → P →L[ℂ] P) : (ι₁ × ι₂ → P) →L[ℂ] (ι₁ × ι₂ → P) := ContinuousLinearMap.pi fun i => ∑ j, b i.2 j ∘L ContinuousLinearMap.proj (i.1, j)

omit [Fintype ι₂] in
lemma onFirst_apply (a : ι₁ → ι₁ → P →L[ℂ] P) (x : ι₁ × ι₂ → P) (i : ι₁ × ι₂) : onFirst a x i = ∑ j, a i.1 j (x (j, i.2)) := by simp [onFirst]

omit [Fintype ι₁] in
lemma onSecond_apply (b : ι₂ → ι₂ → P →L[ℂ] P) (x : ι₁ × ι₂ → P) (i : ι₁ × ι₂) : onSecond b x i = ∑ j, b i.2 j (x (i.1, j)) := by simp [onSecond]

/-- **What is done to one atom commutes with what is done to the other.** -/
lemma onFirst_onSecond_comm {a : ι₁ → ι₁ → P →L[ℂ] P} {b : ι₂ → ι₂ → P →L[ℂ] P} (h : ∀ i j k l, Commute (a i j) (b k l)) : Commute (onFirst (ι₂ := ι₂) a) (onSecond (ι₁ := ι₁) b) := by
  refine ContinuousLinearMap.ext fun x => funext fun i => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, onFirst_apply, onSecond_apply]
  simp only [onFirst_apply, onSecond_apply, map_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => DFunLike.congr_fun (h i.1 j i.2 k).eq (x (j, k))

end Operators

lemma commute_smul_left {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] {a b : P →L[ℂ] P} (h : Commute a b) (c : ℂ) : Commute (c • a) b := ContinuousLinearMap.ext fun x => by
  have := DFunLike.congr_fun h.eq x
  simp only [mul_apply_eq_comp] at this
  simp only [mul_apply_eq_comp, smul_apply, map_smul, this]

/-! ## B. The pushes of the two atoms -/

section Push

variable {S₁ S₂ : Type*} [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁] [BorelSpace S₁]
  [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂] [MeasurableSpace S₂] [BorelSpace S₂]
  {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]

/-- Lasers that are off, for an atom with the energies `E`. -/
def dark {ι S : Type*} (E : ι → S → ℝ) : Lasers ι S := ⟨E, fun _ _ _ => 0, fun _ _ _ => 0⟩

/-- A phase that depends on the momentum of the first atom. -/
noncomputable def phase₁ (θ : S₁ → ℝ) : Packet (Both S₁ S₂) →L[ℂ] Packet (Both S₁ S₂) := mult fun κ => ph (θ κ.fst)

/-- A phase that depends on the momentum of the second atom. -/
noncomputable def phase₂ (θ : S₂ → ℝ) : Packet (Both S₁ S₂) →L[ℂ] Packet (Both S₁ S₂) := mult fun κ => ph (θ κ.snd)

omit [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂] [NormedAddCommGroup S₁] [NormedAddCommGroup S₂] [BorelSpace S₁] [BorelSpace S₂] in
lemma measurable_phase₁ {θ : S₁ → ℝ} (h : Measurable θ) : Measurable fun κ : Both S₁ S₂ => θ κ.fst := h.comp measurable_both.1

omit [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂] [NormedAddCommGroup S₁] [NormedAddCommGroup S₂] [BorelSpace S₁] [BorelSpace S₂] in
lemma measurable_phase₂ {θ : S₂ → ℝ} (h : Measurable θ) : Measurable fun κ : Both S₁ S₂ => θ κ.snd := h.comp measurable_both.2

/-- Multiplications commute. -/
lemma mult_comm' {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {m m' : S → ℂ} (h : Tame m) (h' : Tame m') :
    Commute (mult m) (mult m') := ContinuousLinearMap.ext fun f => by
  rw [mul_apply_eq_comp, mul_apply_eq_comp, mult_mult h h', mult_mult h' h]
  simp only [mul_comm]

/-- Functions of the place commute. -/
lemma atPlace_comm {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {g g' : S → ℂ} (h : Tame g) (h' : Tame g') (T T' : ℝ) :
    Commute (atPlace g T) (atPlace g' T') := ContinuousLinearMap.ext fun f => by
  rw [mul_apply_eq_comp, mul_apply_eq_comp, atPlace_apply, atPlace_apply, atPlace_apply, atPlace_apply, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
  exact congrArg _ (DFunLike.congr_fun (mult_comm' (h.scaled _) (h'.scaled _)).eq (inSpace f))

/-- The place of the first atom commutes with the momentum of the second one. -/
lemma place₁_phase₂ {g : S₁ → ℂ} (hg : Tame g) (T : ℝ) {θ : S₂ → ℝ} (hθ : Measurable θ) : Commute (atPlace (fun x : Both S₁ S₂ => g x.fst) T) (phase₂ θ) := by
  refine atPlace_mult_comm (p := fun x : Both S₁ S₂ => x.fst) (by fun_prop) (fun a x => rfl) (q := fun η => WithLp.toLp 2 (η, 0)) (fun η x => ?_) (measurable_phase₂ hθ) (fun η κ => ?_) hg T
  · rw [WithLp.prod_inner_apply]; simp
  · congr 1; simp

/-- The place of the second atom commutes with the momentum of the first one. -/
lemma place₂_phase₁ {g : S₂ → ℂ} (hg : Tame g) (T : ℝ) {θ : S₁ → ℝ} (hθ : Measurable θ) : Commute (atPlace (fun x : Both S₁ S₂ => g x.snd) T) (phase₁ θ) := by
  refine atPlace_mult_comm (p := fun x : Both S₁ S₂ => x.snd) (by fun_prop) (fun a x => rfl) (q := fun η => WithLp.toLp 2 (0, η)) (fun η x => ?_) (measurable_phase₁ hθ) (fun η κ => ?_) hg T
  · rw [WithLp.prod_inner_apply]; simp
  · congr 1; simp

variable (L₁ : Lasers ι₁ S₁) (L₂ : Lasers ι₂ S₂)

/-- What one step of the first atom does to a packet. -/
noncomputable def step₁ (T s : ℝ) (i j : ι₁) : Packet (Both S₁ S₂) →L[ℂ] Packet (Both S₁ S₂) :=
  (-Complex.I * L₁.strength i j s) • (phase₁ (fun κ => s * L₁.energy i κ) * atPlace (fun x : Both S₁ S₂ => L₁.profile i j x.fst) T * phase₁ fun κ => -(s * L₁.energy j κ))

/-- What one step of the second atom does to a packet. -/
noncomputable def step₂ (T s : ℝ) (i j : ι₂) : Packet (Both S₁ S₂) →L[ℂ] Packet (Both S₁ S₂) :=
  (-Complex.I * L₂.strength i j s) • (phase₂ (fun κ => s * L₂.energy i κ) * atPlace (fun x : Both S₁ S₂ => L₂.profile i j x.snd) T * phase₂ fun κ => -(s * L₂.energy j κ))

variable {L₁ L₂} {A B A' B' : ℝ}

omit [Fintype ι₁] [DecidableEq ι₁] in
/-- A step of one atom commutes with a phase of the other. -/
lemma step₁_phase₂ (h₁ : L₁.Regular A B) (T s : ℝ) (i j : ι₁) {θ : S₂ → ℝ} (hθ : Measurable θ) : Commute (step₁ (S₂ := S₂) L₁ T s i j) (phase₂ θ) := by
  have m := fun i => (h₁.energy i).measurable.const_mul s
  refine commute_smul_left (((mult_comm' (tame_ph (measurable_phase₁ (m i))) (tame_ph (measurable_phase₂ hθ))).mul_left ?_).mul_left ?_) _
  · exact place₁_phase₂ ⟨(h₁.profile i j).measurable, B, h₁.profile_le i j⟩ T hθ
  · exact mult_comm' (tame_ph (measurable_phase₁ (θ := fun κ => -(s * L₁.energy j κ)) (m j).neg)) (tame_ph (measurable_phase₂ hθ))

omit [Fintype ι₂] [DecidableEq ι₂] in
lemma step₂_phase₁ (h₂ : L₂.Regular A B) (T s : ℝ) (i j : ι₂) {θ : S₁ → ℝ} (hθ : Measurable θ) : Commute (step₂ (S₁ := S₁) L₂ T s i j) (phase₁ θ) := by
  have m := fun i => (h₂.energy i).measurable.const_mul s
  refine commute_smul_left (((mult_comm' (tame_ph (measurable_phase₂ (m i))) (tame_ph (measurable_phase₁ hθ))).mul_left ?_).mul_left ?_) _
  · exact place₂_phase₁ ⟨(h₂.profile i j).measurable, B, h₂.profile_le i j⟩ T hθ
  · exact mult_comm' (tame_ph (measurable_phase₂ (θ := fun κ => -(s * L₂.energy j κ)) (m j).neg)) (tame_ph (measurable_phase₁ hθ))

omit [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂] in
/-- **Steps of the two atoms commute**, at any times. -/
lemma step₁_step₂ (h₁ : L₁.Regular A B) (h₂ : L₂.Regular A' B') (T T' s s' : ℝ) (i j : ι₁) (k l : ι₂) : Commute (step₁ (S₂ := S₂) L₁ T s i j) (step₂ (S₁ := S₁) L₂ T' s' k l) := by
  have m := fun i => (h₁.energy i).measurable.const_mul s
  have m' := fun i => (h₂.energy i).measurable.const_mul s'
  have g₁ : Tame (L₁.profile i j) := ⟨(h₁.profile i j).measurable, B, h₁.profile_le i j⟩
  have g₂ : Tame (L₂.profile k l) := ⟨(h₂.profile k l).measurable, B', h₂.profile_le k l⟩
  refine (commute_smul_left (((step₁_phase₂ h₁ T s i j (m' k)).mul_right ?_).mul_right (step₁_phase₂ h₁ T s i j (θ := fun κ => -(s' * L₂.energy l κ)) (m' l).neg)).symm _).symm
  refine commute_smul_left ((((place₂_phase₁ g₂ T' (m i)).symm).mul_left ?_).mul_left (place₂_phase₁ g₂ T' (θ := fun κ => -(s * L₁.energy j κ)) (m j).neg).symm) _
  exact atPlace_comm (g₁.comp measurable_both.1) (g₂.comp measurable_both.2) T T'

omit [Fintype ι₁] [DecidableEq ι₁] in
/-- The phases of the other atom drop out of a step. -/
lemma step₁_eq (h₁ : L₁.Regular A B) {E : S₂ → ℝ} (hE : Continuous E) (T s : ℝ) (i j : ι₁) (x : Packet (Both S₁ S₂)) :
    -Complex.I • L₁.strength i j s • mult (fun κ : Both S₁ S₂ => ph (s * (L₁.energy i κ.fst + E κ.snd))) (atPlace (fun x : Both S₁ S₂ => L₁.profile i j x.fst) T
      (mult (fun κ : Both S₁ S₂ => ph (-(s * (L₁.energy j κ.fst + E κ.snd)))) x)) = step₁ L₁ T s i j x := by
  have m := fun i => (h₁.energy i).measurable.const_mul s
  have e := hE.measurable.const_mul s
  have t1 : Tame fun κ : Both S₁ S₂ => ph (s * E κ.snd) := tame_ph (measurable_phase₂ e)
  have t2 : Tame fun κ : Both S₁ S₂ => ph (-(s * E κ.snd)) := tame_ph (measurable_phase₂ (θ := fun κ => -(s * E κ)) e.neg)
  have t3 := fun i => tame_ph (measurable_phase₁ (S₂ := S₂) (m i))
  have t4 := tame_ph (measurable_phase₁ (S₂ := S₂) (θ := fun κ => -(s * L₁.energy j κ)) (m j).neg)
  have a1 : (fun κ : Both S₁ S₂ => ph (s * (L₁.energy i κ.fst + E κ.snd))) = fun κ => ph (s * L₁.energy i κ.fst) * ph (s * E κ.snd) := funext fun κ => by rw [mul_add, ph_add]
  have a2 : (fun κ : Both S₁ S₂ => ph (-(s * (L₁.energy j κ.fst + E κ.snd)))) = fun κ => ph (-(s * E κ.snd)) * ph (-(s * L₁.energy j κ.fst)) := funext fun κ => by rw [← ph_add]; congr 1; ring
  have c := DFunLike.congr_fun (place₁_phase₂ (S₂ := S₂) (g := L₁.profile i j) ⟨(h₁.profile i j).measurable, B, h₁.profile_le i j⟩ T (θ := fun κ => -(s * E κ)) e.neg).eq
  simp only [mul_apply_eq_comp, phase₂] at c
  rw [a1, a2, ← mult_mult (t3 i) t1, ← mult_mult t2 t4, c, mult_ph_cancel (θ := fun κ : Both S₁ S₂ => s * E κ.snd) (measurable_phase₂ e), smul_smul]
  rfl

omit [Fintype ι₂] [DecidableEq ι₂] in
lemma step₂_eq (h₂ : L₂.Regular A B) {E : S₁ → ℝ} (hE : Continuous E) (T s : ℝ) (i j : ι₂) (x : Packet (Both S₁ S₂)) :
    -Complex.I • L₂.strength i j s • mult (fun κ : Both S₁ S₂ => ph (s * (E κ.fst + L₂.energy i κ.snd))) (atPlace (fun x : Both S₁ S₂ => L₂.profile i j x.snd) T
      (mult (fun κ : Both S₁ S₂ => ph (-(s * (E κ.fst + L₂.energy j κ.snd)))) x)) = step₂ L₂ T s i j x := by
  have m := fun i => (h₂.energy i).measurable.const_mul s
  have e := hE.measurable.const_mul s
  have t1 : Tame fun κ : Both S₁ S₂ => ph (s * E κ.fst) := tame_ph (measurable_phase₁ e)
  have t2 : Tame fun κ : Both S₁ S₂ => ph (-(s * E κ.fst)) := tame_ph (measurable_phase₁ (θ := fun κ => -(s * E κ)) e.neg)
  have t3 := fun i => tame_ph (measurable_phase₂ (S₁ := S₁) (m i))
  have t4 := tame_ph (measurable_phase₂ (S₁ := S₁) (θ := fun κ => -(s * L₂.energy j κ)) (m j).neg)
  have a1 : (fun κ : Both S₁ S₂ => ph (s * (E κ.fst + L₂.energy i κ.snd))) = fun κ => ph (s * L₂.energy i κ.snd) * ph (s * E κ.fst) := funext fun κ => by rw [← ph_add]; congr 1; ring
  have a2 : (fun κ : Both S₁ S₂ => ph (-(s * (E κ.fst + L₂.energy j κ.snd)))) = fun κ => ph (-(s * E κ.fst)) * ph (-(s * L₂.energy j κ.snd)) := funext fun κ => by rw [← ph_add]; congr 1; ring
  have c := DFunLike.congr_fun (place₂_phase₁ (S₁ := S₁) (g := L₂.profile i j) ⟨(h₂.profile i j).measurable, B, h₂.profile_le i j⟩ T (θ := fun κ => -(s * E κ)) e.neg).eq
  simp only [mul_apply_eq_comp, phase₁] at c
  rw [a1, a2, ← mult_mult (t3 i) t1, ← mult_mult t2 t4, c, mult_ph_cancel (θ := fun κ : Both S₁ S₂ => s * E κ.fst) (measurable_phase₁ e), smul_smul]
  rfl

/-- The push of the first atom alone. -/
lemma pushMap_first (h₁ : L₁.Regular A B) {E : ι₂ → S₂ → ℝ} (hE : ∀ i, Continuous (E i)) (T s : ℝ) : (pairLasers L₁ (dark E)).pushMap T s = onFirst (step₁ L₁ T s) := by
  refine ContinuousLinearMap.ext fun x => funext fun i => ?_
  rw [Lasers.pushMap_apply, onFirst_apply, Lasers.push, Finset.smul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single i.2 (fun k _ hk => ?_) fun h => absurd (Finset.mem_univ _) h]
  · rw [← step₁_eq h₁ (hE i.2)]
    simp [pairLasers, dark]
  · simp [pairLasers, dark, Ne.symm hk]

/-- The push of the second atom alone. -/
lemma pushMap_second (h₂ : L₂.Regular A B) {E : ι₁ → S₁ → ℝ} (hE : ∀ i, Continuous (E i)) (T s : ℝ) (z : ∀ i s, L₂.strength i i s = 0) : (pairLasers (dark E) L₂).pushMap T s = onSecond (step₂ L₂ T s) := by
  refine ContinuousLinearMap.ext fun x => funext fun i => ?_
  rw [Lasers.pushMap_apply, onSecond_apply, Lasers.push, Finset.smul_sum, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single i.1 (fun k _ hk => ?_) fun h => absurd (Finset.mem_univ _) h]
  · rw [← step₂_eq h₂ (hE i.1)]
    by_cases hj : i.2 = j
    · subst hj; simp [pairLasers, dark, z]
    · simp [pairLasers, dark, hj]
  · simp [pairLasers, dark, Ne.symm hk]

/-- **The push of a pair is a push of its first atom and one of its second atom.** -/
lemma pushMap_pair (T s : ℝ) : (pairLasers L₁ L₂).pushMap T s = (pairLasers L₁ (dark L₂.energy)).pushMap T s + (pairLasers (dark L₁.energy) L₂).pushMap T s := by
  refine ContinuousLinearMap.ext fun x => funext fun i => ?_
  rw [add_apply, Pi.add_apply, Lasers.pushMap_apply, Lasers.pushMap_apply, Lasers.pushMap_apply, Lasers.push, Lasers.push, Lasers.push, ← smul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases a : i.2 = j.2 <;> simp [pairLasers, dark, a]

end Push

/-! ## C. Two pulses with a flight between them -/

section Pulses

variable {S₁ S₂ : Type*} [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁] [BorelSpace S₁]
  [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂] [MeasurableSpace S₂] [BorelSpace S₂]
  {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]

/-- **A pair flies through a mirror pulse and a splitting pulse**, with the lasers `M₁`, `M₂` and then `N₁`, `N₂` for its two atoms. -/
structure PairPulses (M₁ N₁ : Lasers ι₁ S₁) (M₂ N₂ : Lasers ι₂ S₂) (t t' σ ρ₀ ρ₁ : ℝ) (a b : ℝ → ι₁ × ι₂ → Packet (Both S₁ S₂)) : Prop where
  mirror : (pairLasers M₁ M₂).Moves t 0 σ a
  split : (pairLasers N₁ N₂).Moves t' ρ₀ ρ₁ b
  flight : ∀ n, b ρ₀ n = mult (fun κ => ph (-(t * (pairLasers M₁ M₂).energy n κ))) (a σ n)

/-- Lasers for one atom of a pair: real, bounded, and without a push that leaves the atom in its state. -/
structure Lasers.OneAtom {S ι : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] [Fintype ι] (L : Lasers ι S) (A B : ℝ) : Prop
    extends L.Sound A B where
  bound : 0 ≤ B
  diag : ∀ i s, L.strength i i s = 0

variable {M₁ N₁ : Lasers ι₁ S₁} {M₂ N₂ : Lasers ι₂ S₂} {A B A' B' : ℝ}

omit [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂] [MeasurableSpace S₂] [BorelSpace S₂] [Fintype ι₂] in
lemma sound_first {L₁ : Lasers ι₁ S₁} (h : L₁.OneAtom A B) {E : ι₂ → S₂ → ℝ} (hE : ∀ i, Continuous (E i)) : (pairLasers L₁ (dark E)).Sound A B :=
  ⟨pairLasers_regular h.nonneg h.regular ⟨hE, fun _ _ => continuous_const, fun _ _ _ => by simpa [dark] using h.nonneg, fun _ _ _ => by simpa [dark] using h.bound⟩, h.nonneg,
    pairLasers_hermitian h.hermitian fun _ _ _ _ => by simp [dark], switched_pair h.switched fun s => ⟨⟨1, one_pos, fun _ _ _ => 0, continuous_const, fun _ _ => rfl⟩, 1, one_pos, fun _ _ _ => 0, continuous_const, fun _ _ => rfl⟩⟩

omit [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁] [BorelSpace S₁] [Fintype ι₁] in
lemma sound_second {L₂ : Lasers ι₂ S₂} (h : L₂.OneAtom A B) {E : ι₁ → S₁ → ℝ} (hE : ∀ i, Continuous (E i)) : (pairLasers (dark E) L₂).Sound A B :=
  ⟨pairLasers_regular h.nonneg ⟨hE, fun _ _ => continuous_const, fun _ _ _ => by simpa [dark] using h.nonneg, fun _ _ _ => by simpa [dark] using h.bound⟩ h.regular, h.nonneg,
    pairLasers_hermitian (fun _ _ _ _ => by simp [dark]) h.hermitian, switched_pair (fun s => ⟨⟨1, one_pos, fun _ _ _ => 0, continuous_const, fun _ _ => rfl⟩, 1, one_pos, fun _ _ _ => 0, continuous_const, fun _ _ => rfl⟩) h.switched⟩

lemma sound_pair {L₁ : Lasers ι₁ S₁} {L₂ : Lasers ι₂ S₂} (h₁ : L₁.OneAtom A B) (h₂ : L₂.OneAtom A' B') : (pairLasers L₁ L₂).Sound (max A A') (max B B') :=
  ⟨pairLasers_regular (h₁.nonneg.trans (le_max_left _ _)) (h₁.regular.mono (le_max_left _ _) (le_max_left _ _)) (h₂.regular.mono (le_max_right _ _) (le_max_right _ _)), h₁.nonneg.trans (le_max_left _ _),
    pairLasers_hermitian h₁.hermitian h₂.hermitian, switched_pair h₁.switched h₂.switched⟩

/-- Numbers for the states of one atom. -/
noncomputable def weigh₁ (c : ι₁ → ℂ) : (ι₁ × ι₂ → Packet (Both S₁ S₂)) →L[ℂ] (ι₁ × ι₂ → Packet (Both S₁ S₂)) := onFirst fun i j => if i = j then c i • 1 else 0

noncomputable def weigh₂ (c : ι₂ → ℂ) : (ι₁ × ι₂ → Packet (Both S₁ S₂)) →L[ℂ] (ι₁ × ι₂ → Packet (Both S₁ S₂)) := onSecond fun i j => if i = j then c i • 1 else 0

omit [Fintype ι₂] [DecidableEq ι₂] in
lemma weigh₁_apply (c : ι₁ → ℂ) (x : ι₁ × ι₂ → Packet (Both S₁ S₂)) (i : ι₁ × ι₂) : weigh₁ c x i = c i.1 • x i := by
  rw [weigh₁, onFirst_apply, Finset.sum_eq_single i.1 (fun j _ hj => by simp [Ne.symm hj]) fun h => absurd (Finset.mem_univ _) h]; simp

omit [Fintype ι₁] [DecidableEq ι₁] in
lemma weigh₂_apply (c : ι₂ → ℂ) (x : ι₁ × ι₂ → Packet (Both S₁ S₂)) (i : ι₁ × ι₂) : weigh₂ c x i = c i.2 • x i := by
  rw [weigh₂, onSecond_apply, Finset.sum_eq_single i.2 (fun j _ hj => by simp [Ne.symm hj]) fun h => absurd (Finset.mem_univ _) h]; simp

/-- The free phases of the first atom. -/
noncomputable def free₁ (E : ι₁ → S₁ → ℝ) (t : ℝ) : (ι₁ × ι₂ → Packet (Both S₁ S₂)) →L[ℂ] (ι₁ × ι₂ → Packet (Both S₁ S₂)) := onFirst fun i j => if i = j then phase₁ (fun κ => -(t * E i κ)) else 0

noncomputable def free₂ (E : ι₂ → S₂ → ℝ) (t : ℝ) : (ι₁ × ι₂ → Packet (Both S₁ S₂)) →L[ℂ] (ι₁ × ι₂ → Packet (Both S₁ S₂)) := onSecond fun i j => if i = j then phase₂ (fun κ => -(t * E i κ)) else 0

omit [Fintype ι₂] [DecidableEq ι₂] in
lemma free₁_apply (E : ι₁ → S₁ → ℝ) (t : ℝ) (x : ι₁ × ι₂ → Packet (Both S₁ S₂)) (i : ι₁ × ι₂) : free₁ E t x i = phase₁ (fun κ => -(t * E i.1 κ)) (x i) := by
  rw [free₁, onFirst_apply, Finset.sum_eq_single i.1 (fun j _ hj => by simp [Ne.symm hj]) fun h => absurd (Finset.mem_univ _) h]; simp

omit [Fintype ι₁] [DecidableEq ι₁] in
lemma free₂_apply (E : ι₂ → S₂ → ℝ) (t : ℝ) (x : ι₁ × ι₂ → Packet (Both S₁ S₂)) (i : ι₁ × ι₂) : free₂ E t x i = phase₂ (fun κ => -(t * E i.2 κ)) (x i) := by
  rw [free₂, onSecond_apply, Finset.sum_eq_single i.2 (fun j _ hj => by simp [Ne.symm hj]) fun h => absurd (Finset.mem_univ _) h]; simp

omit [Fintype ι₂] [DecidableEq ι₂] in
lemma free₁_surjective {E : ι₁ → S₁ → ℝ} (hE : ∀ i, Continuous (E i)) (t : ℝ) : Function.Surjective (free₁ (S₂ := S₂) (ι₂ := ι₂) E t) := fun y => by
  refine ⟨free₁ E (-t) y, funext fun i => ?_⟩
  have m : Measurable fun κ : Both S₁ S₂ => -(t * E i.1 κ.fst) := measurable_phase₁ (θ := fun κ => -(t * E i.1 κ)) ((hE i.1).measurable.const_mul t).neg
  rw [free₁_apply, free₁_apply]
  have k := mult_ph_cancel m (y i)
  simp only [neg_neg] at k
  simpa only [phase₁, neg_mul, neg_neg] using k

omit [Fintype ι₁] [DecidableEq ι₁] in
lemma free₂_surjective {E : ι₂ → S₂ → ℝ} (hE : ∀ i, Continuous (E i)) (t : ℝ) : Function.Surjective (free₂ (S₁ := S₁) (ι₁ := ι₁) E t) := fun y => by
  refine ⟨free₂ E (-t) y, funext fun i => ?_⟩
  have m : Measurable fun κ : Both S₁ S₂ => -(t * E i.2 κ.snd) := measurable_phase₂ (θ := fun κ => -(t * E i.2 κ)) ((hE i.2).measurable.const_mul t).neg
  rw [free₂_apply, free₂_apply]
  have k := mult_ph_cancel m (y i)
  simp only [neg_neg] at k
  simpa only [phase₂, neg_mul, neg_neg] using k

/-- What the two pulses and the flight between them do to the first atom, when the lasers of the second one are off. -/
noncomputable def oneFlight₁ (hM : M₁.OneAtom A B) (hN : N₁.OneAtom A B) {E : ι₂ → S₂ → ℝ} (hE : ∀ i, Continuous (E i)) (t t' σ ρ₀ ρ₁ : ℝ) :
    (ι₁ × ι₂ → Packet (Both S₁ S₂)) →L[ℂ] (ι₁ × ι₂ → Packet (Both S₁ S₂)) :=
  Lasers.endMap (sound_first hN hE) t' ρ₀ ρ₁ * free₁ M₁.energy t * Lasers.endMap (sound_first hM hE) t 0 σ

/-- The same for the second atom. -/
noncomputable def oneFlight₂ (hM : M₂.OneAtom A B) (hN : N₂.OneAtom A B) {E : ι₁ → S₁ → ℝ} (hE : ∀ i, Continuous (E i)) (t t' σ ρ₀ ρ₁ : ℝ) :
    (ι₁ × ι₂ → Packet (Both S₁ S₂)) →L[ℂ] (ι₁ × ι₂ → Packet (Both S₁ S₂)) :=
  Lasers.endMap (sound_second hN hE) t' ρ₀ ρ₁ * free₂ M₂.energy t * Lasers.endMap (sound_second hM hE) t 0 σ

lemma oneFlight₁_surjective (hM : M₁.OneAtom A B) (hN : N₁.OneAtom A B) {E : ι₂ → S₂ → ℝ} (hE : ∀ i, Continuous (E i)) {t t' σ ρ₀ ρ₁ : ℝ} (hσ : 0 ≤ σ) (hρ : ρ₀ ≤ ρ₁) :
    Function.Surjective (oneFlight₁ hM hN hE t t' σ ρ₀ ρ₁) :=
  ((Lasers.endMap_surjective (sound_first hN hE) t' hρ).comp (free₁_surjective hM.regular.energy t)).comp (Lasers.endMap_surjective (sound_first hM hE) t hσ)

lemma oneFlight₂_surjective (hM : M₂.OneAtom A B) (hN : N₂.OneAtom A B) {E : ι₁ → S₁ → ℝ} (hE : ∀ i, Continuous (E i)) {t t' σ ρ₀ ρ₁ : ℝ} (hσ : 0 ≤ σ) (hρ : ρ₀ ≤ ρ₁) :
    Function.Surjective (oneFlight₂ hM hN hE t t' σ ρ₀ ρ₁) :=
  ((Lasers.endMap_surjective (sound_second hN hE) t' hρ).comp (free₂_surjective hM.regular.energy t)).comp (Lasers.endMap_surjective (sound_second hM hE) t hσ)

/-- Whatever acts on the second atom alone commutes with the flight of the first one. -/
lemma commute_oneFlight₁ (hM : M₁.OneAtom A B) (hN : N₁.OneAtom A B) {E : ι₂ → S₂ → ℝ} (hE : ∀ i, Continuous (E i)) {t t' σ ρ₀ ρ₁ : ℝ} (hσ : 0 ≤ σ) (hρ : ρ₀ ≤ ρ₁)
    {b : ι₂ → ι₂ → Packet (Both S₁ S₂) →L[ℂ] Packet (Both S₁ S₂)} (h1 : ∀ s i j k l, Commute (step₁ M₁ t s i j) (b k l)) (h2 : ∀ s i j k l, Commute (step₁ N₁ t' s i j) (b k l))
    (h3 : ∀ i k l, Commute (phase₁ fun κ => -(t * M₁.energy i κ)) (b k l)) :
    (Commute (onSecond b) (Lasers.endMap (sound_first hN hE) t' ρ₀ ρ₁) ∧ Commute (onSecond b) (free₁ M₁.energy t)) ∧ Commute (onSecond b) (Lasers.endMap (sound_first hM hE) t 0 σ) := by
  refine ⟨⟨Lasers.commute_endMap _ _ hρ fun s => ?_, ?_⟩, Lasers.commute_endMap _ _ hσ fun s => ?_⟩
  · rw [pushMap_first hN.regular hE]; exact (onFirst_onSecond_comm (h2 s)).symm
  · refine (onFirst_onSecond_comm fun i j k l => ?_).symm
    split_ifs
    · exact h3 i k l
    · exact Commute.zero_left _
  · rw [pushMap_first hM.regular hE]; exact (onFirst_onSecond_comm (h1 s)).symm

/-- Three steps of each of two atoms, in another order. -/
lemma commute_three {R : Type*} [Monoid R] {X Q Y X' Q' Y' : R} (h : ((Commute X X' ∧ Commute X Q') ∧ Commute X Y') ∧ ((Commute Q X' ∧ Commute Q Q') ∧ Commute Q Y') ∧ (Commute Y X' ∧ Commute Y Q') ∧ Commute Y Y') :
    Commute (X * Q * Y) (X' * Q' * Y') ∧ X * X' * (Q * Q' * (Y * Y')) = X' * Q' * Y' * (X * Q * Y) := by
  obtain ⟨⟨⟨x1, x2⟩, x3⟩, ⟨⟨q1, q2⟩, q3⟩, ⟨y1, y2⟩, y3⟩ := h
  have c : Commute (X * Q * Y) (X' * Q' * Y') := (((x1.mul_right x2).mul_right x3).mul_left ((q1.mul_right q2).mul_right q3)).mul_left ((y1.mul_right y2).mul_right y3)
  refine ⟨c, ?_⟩
  rw [← c.eq]
  calc X * X' * (Q * Q' * (Y * Y')) = X * (X' * Q) * (Q' * Y) * Y' := by simp only [mul_assoc]
    _ = X * (Q * X') * (Y * Q') * Y' := by rw [q1.eq, y2.eq]
    _ = (X * Q) * ((X' * Y) * (Q' * Y')) := by simp only [mul_assoc]
    _ = _ := by rw [← y1.eq]; simp only [mul_assoc]

/-- The three steps of the first atom commute with those of the second one. -/
lemma steps_commute (hM₁ : M₁.OneAtom A B) (hN₁ : N₁.OneAtom A B) (hM₂ : M₂.OneAtom A' B') (hN₂ : N₂.OneAtom A' B') {t t' σ ρ₀ ρ₁ : ℝ} (hσ : 0 ≤ σ) (hρ : ρ₀ ≤ ρ₁)
    {X Q Y X' Q' Y' : (ι₁ × ι₂ → Packet (Both S₁ S₂)) →L[ℂ] (ι₁ × ι₂ → Packet (Both S₁ S₂))} (hX : X = Lasers.endMap (sound_first hN₁ hM₂.regular.energy) t' ρ₀ ρ₁) (hQ : Q = free₁ M₁.energy t)
    (hY : Y = Lasers.endMap (sound_first hM₁ hM₂.regular.energy) t 0 σ) (hX' : X' = Lasers.endMap (sound_second hN₂ hM₁.regular.energy) t' ρ₀ ρ₁) (hQ' : Q' = free₂ M₂.energy t)
    (hY' : Y' = Lasers.endMap (sound_second hM₂ hM₁.regular.energy) t 0 σ) :
    ((Commute X X' ∧ Commute X Q') ∧ Commute X Y') ∧ ((Commute Q X' ∧ Commute Q Q') ∧ Commute Q Y') ∧ (Commute Y X' ∧ Commute Y Q') ∧ Commute Y Y' := by
  have m₁ := fun i => ((hM₁.regular.energy i).measurable.const_mul t).neg
  have m₂ := fun i => ((hM₂.regular.energy i).measurable.const_mul t).neg
  have cM : ∀ s, ((Commute ((pairLasers (dark M₁.energy) M₂).pushMap t s) X ∧ Commute ((pairLasers (dark M₁.energy) M₂).pushMap t s) Q) ∧ Commute ((pairLasers (dark M₁.energy) M₂).pushMap t s) Y) := fun s => by
    rw [pushMap_second hM₂.regular hM₁.regular.energy t s hM₂.diag, hX, hY, hQ]
    exact commute_oneFlight₁ hM₁ hN₁ hM₂.regular.energy hσ hρ (fun s' i j k l => step₁_step₂ hM₁.regular hM₂.regular _ _ _ _ i j k l) (fun s' i j k l => step₁_step₂ hN₁.regular hM₂.regular _ _ _ _ i j k l)
      fun i k l => (step₂_phase₁ hM₂.regular _ _ k l (m₁ i)).symm
  have cN : ∀ s, ((Commute ((pairLasers (dark M₁.energy) N₂).pushMap t' s) X ∧ Commute ((pairLasers (dark M₁.energy) N₂).pushMap t' s) Q) ∧ Commute ((pairLasers (dark M₁.energy) N₂).pushMap t' s) Y) := fun s => by
    rw [pushMap_second hN₂.regular hM₁.regular.energy t' s hN₂.diag, hX, hY, hQ]
    exact commute_oneFlight₁ hM₁ hN₁ hM₂.regular.energy hσ hρ (fun s' i j k l => step₁_step₂ hM₁.regular hN₂.regular _ _ _ _ i j k l) (fun s' i j k l => step₁_step₂ hN₁.regular hN₂.regular _ _ _ _ i j k l)
      fun i k l => (step₂_phase₁ hN₂.regular _ _ k l (m₁ i)).symm
  have cQ : (Commute Q' X ∧ Commute Q' Q) ∧ Commute Q' Y := by
    rw [hX, hY, hQ, hQ']
    refine commute_oneFlight₁ hM₁ hN₁ hM₂.regular.energy hσ hρ (fun s' i j k l => ?_) (fun s' i j k l => ?_) fun i k l => ?_ <;> split_ifs
    · exact step₁_phase₂ hM₁.regular _ _ i j (m₂ k)
    · exact Commute.zero_right _
    · exact step₁_phase₂ hN₁.regular _ _ i j (m₂ k)
    · exact Commute.zero_right _
    · exact mult_comm' (tame_ph (measurable_phase₁ (θ := fun κ => -(t * M₁.energy i κ)) (m₁ i))) (tame_ph (measurable_phase₂ (θ := fun κ => -(t * M₂.energy k κ)) (m₂ k)))
    · exact Commute.zero_right _
  have right : ∀ {Z}, (∀ s, Commute ((pairLasers (dark M₁.energy) N₂).pushMap t' s) Z) → Commute Z X' := fun h => by rw [hX']; exact Lasers.commute_endMap _ _ hρ fun s => (h s).symm
  have right' : ∀ {Z}, (∀ s, Commute ((pairLasers (dark M₁.energy) M₂).pushMap t s) Z) → Commute Z Y' := fun h => by rw [hY']; exact Lasers.commute_endMap _ _ hσ fun s => (h s).symm
  exact ⟨⟨⟨right fun s => (cN s).1.1, cQ.1.1.symm⟩, right' fun s => (cM s).1.1⟩, ⟨⟨right fun s => (cN s).1.2, cQ.1.2.symm⟩, right' fun s => (cM s).1.2⟩, ⟨right fun s => (cN s).2, cQ.2.symm⟩, right' fun s => (cM s).2⟩

/-- One pulse on both atoms is one on the first atom and one on the second one. -/
lemma endMap_pair {L₁ : Lasers ι₁ S₁} {L₂ : Lasers ι₂ S₂} (h₁ : L₁.OneAtom A B) (h₂ : L₂.OneAtom A' B') (T : ℝ) {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁) :
    Lasers.endMap (sound_pair h₁ h₂) T s₀ s₁ = Lasers.endMap (sound_first h₁ h₂.regular.energy) T s₀ s₁ * Lasers.endMap (sound_second h₂ h₁.regular.energy) T s₀ s₁ :=
  Lasers.endMap_factor (sound_pair h₁ h₂) (sound_first h₁ h₂.regular.energy) (sound_second h₂ h₁.regular.energy) T (fun s => pushMap_pair T s) (fun r s => by
    rw [pushMap_first h₁.regular h₂.regular.energy, pushMap_second h₂.regular h₁.regular.energy T s h₂.diag]
    exact onFirst_onSecond_comm fun i j k l => step₁_step₂ h₁.regular h₂.regular _ _ _ _ i j k l) hs

lemma free_pair {E₁ : ι₁ → S₁ → ℝ} {E₂ : ι₂ → S₂ → ℝ} (c₁ : ∀ i, Continuous (E₁ i)) (c₂ : ∀ i, Continuous (E₂ i)) (t : ℝ) (x : ι₁ × ι₂ → Packet (Both S₁ S₂)) (n : ι₁ × ι₂) :
    mult (fun κ : Both S₁ S₂ => ph (-(t * (E₁ n.1 κ.fst + E₂ n.2 κ.snd)))) (x n) = free₁ E₁ t (free₂ E₂ t x) n := by
  have m₁ := ((c₁ n.1).measurable.const_mul t).neg
  have m₂ := ((c₂ n.2).measurable.const_mul t).neg
  rw [free₁_apply, free₂_apply, phase₁, phase₂, mult_mult (tame_ph (measurable_phase₁ (θ := fun κ => -(t * E₁ n.1 κ)) m₁)) (tame_ph (measurable_phase₂ (θ := fun κ => -(t * E₂ n.2 κ)) m₂))]
  congr 2
  funext κ
  rw [← ph_add]; congr 1; ring

/-- **The flight of a pair is the flight of its first atom and then the flight of its second atom**, and the two commute. -/
theorem PairPulses.eq_flights (hM₁ : M₁.OneAtom A B) (hN₁ : N₁.OneAtom A B) (hM₂ : M₂.OneAtom A' B') (hN₂ : N₂.OneAtom A' B') (e₁ : N₁.energy = M₁.energy) (e₂ : N₂.energy = M₂.energy)
    {t t' σ ρ₀ ρ₁ : ℝ} (hσ : 0 ≤ σ) (hρ : ρ₀ ≤ ρ₁) : Commute (oneFlight₁ hM₁ hN₁ hM₂.regular.energy t t' σ ρ₀ ρ₁) (oneFlight₂ hM₂ hN₂ hM₁.regular.energy t t' σ ρ₀ ρ₁) ∧
    ∀ {a b : ℝ → ι₁ × ι₂ → Packet (Both S₁ S₂)}, PairPulses M₁ N₁ M₂ N₂ t t' σ ρ₀ ρ₁ a b →
      b ρ₁ = oneFlight₂ hM₂ hN₂ hM₁.regular.energy t t' σ ρ₀ ρ₁ (oneFlight₁ hM₁ hN₁ hM₂.regular.energy t t' σ ρ₀ ρ₁ (a 0)) := by
  obtain ⟨c, k⟩ := commute_three (steps_commute hM₁ hN₁ hM₂ hN₂ (t := t) (t' := t') hσ hρ rfl rfl rfl rfl rfl rfl)
  refine ⟨c, fun {a b} h => ?_⟩
  have eN := h.split.eq_endMap (sound_pair hN₁ hN₂) ⟨hρ, le_rfl⟩
  have eM := h.mirror.eq_endMap (sound_pair hM₁ hM₂) ⟨hσ, le_rfl⟩
  have eP : b ρ₀ = free₁ M₁.energy t (free₂ M₂.energy t (a σ)) := funext fun n => (h.flight n).trans (free_pair hM₁.regular.energy hM₂.regular.energy t (a σ) n)
  rw [endMap_pair hN₁ hN₂ t' hρ] at eN
  rw [endMap_pair hM₁ hM₂ t hσ] at eM
  have g₁ : ∀ {E E' : ι₂ → S₂ → ℝ} (e : E = E') (hE : ∀ i, Continuous (E i)) (hE' : ∀ i, Continuous (E' i)), Lasers.endMap (sound_first hN₁ hE) t' ρ₀ ρ₁ = Lasers.endMap (sound_first hN₁ hE') t' ρ₀ ρ₁ :=
    fun {E E'} e _ _ => by subst e; rfl
  have g₂ : ∀ {E E' : ι₁ → S₁ → ℝ} (e : E = E') (hE : ∀ i, Continuous (E i)) (hE' : ∀ i, Continuous (E' i)), Lasers.endMap (sound_second hN₂ hE) t' ρ₀ ρ₁ = Lasers.endMap (sound_second hN₂ hE') t' ρ₀ ρ₁ :=
    fun {E E'} e _ _ => by subst e; rfl
  rw [g₁ e₂ hN₂.regular.energy hM₂.regular.energy, g₂ e₁ hN₁.regular.energy hM₁.regular.energy, eP, eM] at eN
  rw [eN]
  exact DFunLike.congr_fun k (a 0)

/-- **The outcome of the first atom comes from a state at the start that doesn't depend on the lasers of the second atom.** `c` are any numbers for the states of the first atom, such as `1` and `-1` for its two outcomes.
The pair that starts as `u` ends as the pair that starts as `ψ`, with these numbers. -/
theorem PairPulses.exists_outcome₁ (hM₁ : M₁.OneAtom A B) (hN₁ : N₁.OneAtom A B) (e₁ : N₁.energy = M₁.energy) {E : ι₂ → S₂ → ℝ} (hE : ∀ i, Continuous (E i)) {t t' σ ρ₀ ρ₁ : ℝ} (hσ : 0 ≤ σ) (hρ : ρ₀ ≤ ρ₁)
    (c : ι₁ → ℂ) (ψ : ι₁ × ι₂ → Packet (Both S₁ S₂)) : ∃ u : ι₁ × ι₂ → Packet (Both S₁ S₂), ∀ {M₂ N₂ : Lasers ι₂ S₂} {A' B' : ℝ}, M₂.OneAtom A' B' → N₂.OneAtom A' B' → M₂.energy = E → N₂.energy = E →
      ∀ {a b a' b' : ℝ → ι₁ × ι₂ → Packet (Both S₁ S₂)}, PairPulses M₁ N₁ M₂ N₂ t t' σ ρ₀ ρ₁ a b → PairPulses M₁ N₁ M₂ N₂ t t' σ ρ₀ ρ₁ a' b' → a 0 = ψ → a' 0 = u →
        ∀ i, b' ρ₁ i = c i.1 • b ρ₁ i := by
  obtain ⟨u, hu⟩ := oneFlight₁_surjective hM₁ hN₁ hE hσ hρ (t := t) (t' := t') (weigh₁ c (oneFlight₁ hM₁ hN₁ hE t t' σ ρ₀ ρ₁ ψ))
  refine ⟨u, fun {M₂ N₂ A' B'} hM₂ hN₂ eM eN {a b a' b'} h h' h0 h0' i => ?_⟩
  subst eM
  obtain ⟨-, k⟩ := PairPulses.eq_flights hM₁ hN₁ hM₂ hN₂ e₁ eN (t := t) (t' := t') hσ hρ
  have z : Commute (weigh₁ (S₁ := S₁) (S₂ := S₂) (ι₂ := ι₂) c) (oneFlight₂ hM₂ hN₂ hM₁.regular.energy t t' σ ρ₀ ρ₁) := by
    have w : ∀ (d : ι₂ → ι₂ → Packet (Both S₁ S₂) →L[ℂ] Packet (Both S₁ S₂)), Commute (weigh₁ (S₁ := S₁) (S₂ := S₂) (ι₂ := ι₂) c) (onSecond d) := fun d => onFirst_onSecond_comm fun i j k l => by
      split_ifs
      · exact commute_smul_left (Commute.one_left _) _
      · exact Commute.zero_left _
    refine ((Lasers.commute_endMap _ _ hρ fun s => ?_).mul_right (w _)).mul_right (Lasers.commute_endMap _ _ hσ fun s => ?_)
    · rw [pushMap_second hN₂.regular hM₁.regular.energy t' s hN₂.diag]; exact w _
    · rw [pushMap_second hM₂.regular hM₁.regular.energy t s hM₂.diag]; exact w _
  rw [k h', h0', hu, ← mul_apply_eq_comp, ← z.eq, mul_apply_eq_comp, weigh₁_apply, k h, h0]

/-- **The same for the second atom.** -/
theorem PairPulses.exists_outcome₂ (hM₂ : M₂.OneAtom A B) (hN₂ : N₂.OneAtom A B) (e₂ : N₂.energy = M₂.energy) {E : ι₁ → S₁ → ℝ} (hE : ∀ i, Continuous (E i)) {t t' σ ρ₀ ρ₁ : ℝ} (hσ : 0 ≤ σ) (hρ : ρ₀ ≤ ρ₁)
    (c : ι₂ → ℂ) (ψ : ι₁ × ι₂ → Packet (Both S₁ S₂)) : ∃ v : ι₁ × ι₂ → Packet (Both S₁ S₂), ∀ {M₁ N₁ : Lasers ι₁ S₁} {A' B' : ℝ}, M₁.OneAtom A' B' → N₁.OneAtom A' B' → M₁.energy = E → N₁.energy = E →
      ∀ {a b a' b' : ℝ → ι₁ × ι₂ → Packet (Both S₁ S₂)}, PairPulses M₁ N₁ M₂ N₂ t t' σ ρ₀ ρ₁ a b → PairPulses M₁ N₁ M₂ N₂ t t' σ ρ₀ ρ₁ a' b' → a 0 = ψ → a' 0 = v →
        ∀ i, b' ρ₁ i = c i.2 • b ρ₁ i := by
  obtain ⟨v, hv⟩ := oneFlight₂_surjective hM₂ hN₂ hE hσ hρ (t := t) (t' := t') (weigh₂ c (oneFlight₂ hM₂ hN₂ hE t t' σ ρ₀ ρ₁ ψ))
  refine ⟨v, fun {M₁ N₁ A' B'} hM₁ hN₁ eM eN {a b a' b'} h h' h0 h0' i => ?_⟩
  subst eM
  obtain ⟨cc, k⟩ := PairPulses.eq_flights hM₁ hN₁ hM₂ hN₂ eN e₂ (t := t) (t' := t') hσ hρ
  have z : Commute (weigh₂ (S₁ := S₁) (S₂ := S₂) (ι₁ := ι₁) c) (oneFlight₁ hM₁ hN₁ hM₂.regular.energy t t' σ ρ₀ ρ₁) := by
    have w : ∀ (d : ι₁ → ι₁ → Packet (Both S₁ S₂) →L[ℂ] Packet (Both S₁ S₂)), Commute (weigh₂ (S₁ := S₁) (S₂ := S₂) (ι₁ := ι₁) c) (onFirst d) := fun d => (onFirst_onSecond_comm fun i j k l => by
      split_ifs
      · exact (commute_smul_left (Commute.one_left _) _).symm
      · exact Commute.zero_right _).symm
    refine ((Lasers.commute_endMap _ _ hρ fun s => ?_).mul_right (w _)).mul_right (Lasers.commute_endMap _ _ hσ fun s => ?_)
    · rw [pushMap_first hN₁.regular hM₂.regular.energy]; exact w _
    · rw [pushMap_first hM₁.regular hM₂.regular.energy]; exact w _
  rw [k h', h0', ← mul_apply_eq_comp, ← cc.eq, mul_apply_eq_comp, hv, ← mul_apply_eq_comp, ← z.eq, mul_apply_eq_comp, weigh₂_apply, k h, h0, ← mul_apply_eq_comp, ← mul_apply_eq_comp, cc.eq]

end Pulses

end PhyslibColdAtoms.Scattering
