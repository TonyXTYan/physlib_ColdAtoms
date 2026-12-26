/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.Elimination
import PhyslibColdAtoms.Scattering.StrayAtoms

/-!
# Two light beams and an excited state

## Overview

A laser pulse that gives an atom a momentum is made of two light beams. One takes the atom to its excited state, and the other brings it back, one step up the ladder. This file writes down the equation of motion of an atom
with its excited state in each momentum state, in beams of any profile and pulses of any shape.

## Key results

* `LightFields` : the two beams of a pulse. They make a pulse with the Rabi frequency `Ω₁Ω₂/2|D|`.
* `lightLasers` : the lasers of the whole atom.
* `sum_two_steps` : **two steps over the excited state are one step on the ladder**, or no step with a light shift.

## Hypotheses

The light turns with one frequency (rotating wave), above or below the resonance. What the excited states do apart from it is any motion `Q` among them and further states, such as the emission of a photon into a quantum field.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology ComplexConjugate

/-! ## A. The beams -/

/-- **The two light beams of a pulse**, with the Rabi frequencies `w₁ f(s)` and `w₂ f(s)`, both `D` above the resonance, or below it for `D < 0`. The light shifts have the sign of `D`. -/
structure LightFields where
  shape : ℝ → ℝ
  slope : ℝ → ℝ
  deriv : ∀ s, HasDerivAt shape (slope s) s
  w₁ : ℝ
  w₂ : ℝ
  D : ℝ
  w₁_nonneg : 0 ≤ w₁
  w₂_nonneg : 0 ≤ w₂
  D_ne : D ≠ 0

namespace LightFields

variable (F : LightFields)

lemma continuous_shape : Continuous F.shape := continuous_iff_continuousAt.2 fun s => (F.deriv s).continuousAt

/-- The sign of the detuning. -/
noncomputable def sgn : ℝ := F.D / |F.D|

lemma abs_sgn : |F.sgn| = 1 := by rw [sgn, abs_div, abs_abs, div_self (abs_ne_zero.2 F.D_ne)]

lemma sgn_sq : F.sgn * F.sgn = 1 := by rw [← abs_mul_abs_self, abs_sgn, one_mul]

lemma sgn_div : F.sgn * F.D⁻¹ = |F.D|⁻¹ := by
  have := F.D_ne; have := abs_ne_zero.2 F.D_ne
  rw [sgn]; field_simp

/-- The coupling of the atom on the rung `n` to the excited state on the rung `m`: the first beam couples equal rungs, and the second one the rung above. **Light below the resonance gives a pulse the opposite sign.** So there the phase of the first beam is counted from `π` on, and `φ₁ - φ₂` is the phase of
the pulse in both cases. -/
noncomputable def amp (φ₁ φ₂ : ℝ) (m n : ℤ) : ℂ := if n = m then F.w₁ * (F.sgn * ph φ₁) else if n = m + 1 then F.w₂ * ph φ₂ else 0

lemma amp_self (φ₁ φ₂ : ℝ) (m : ℤ) : F.amp φ₁ φ₂ m m = F.w₁ * (F.sgn * ph φ₁) := by simp [amp]

lemma amp_above (φ₁ φ₂ : ℝ) (m : ℤ) : F.amp φ₁ φ₂ m (m + 1) = F.w₂ * ph φ₂ := by simp [amp]

lemma amp_eq_zero {φ₁ φ₂ : ℝ} {m n : ℤ} (h : n ≠ m) (h' : n ≠ m + 1) : F.amp φ₁ φ₂ m n = 0 := by simp [amp, h, h']

lemma norm_amp_le (φ₁ φ₂ : ℝ) (m n : ℤ) : ‖F.amp φ₁ φ₂ m n‖ ≤ (if n = m then F.w₁ else 0) + if n = m + 1 then F.w₂ else 0 := by
  have h1 := F.w₁_nonneg
  have h2 := F.w₂_nonneg
  unfold amp
  split_ifs with a b b <;> simp [norm_ph, abs_of_nonneg, h1, h2, F.abs_sgn]

/-- The same for states that may have no rung. The beams don't reach those. -/
noncomputable def ampAt (φ₁ φ₂ : ℝ) (m : Option ℤ) (n : ℤ) : ℂ :=
  match m with
  | some m => F.amp φ₁ φ₂ m n
  | none => 0

/-- The two paths over the excited rungs `b - 1` and `b`. -/
lemma two_steps (φ₁ φ₂ : ℝ) (n b : ℤ) : conj (F.amp φ₁ φ₂ (b - 1) n) * F.amp φ₁ φ₂ (b - 1) b + conj (F.amp φ₁ φ₂ b n) * F.amp φ₁ φ₂ b b =
    F.w₁ * F.w₂ * F.sgn * hop (φ₁ - φ₂) n b + if n = b then (F.w₁ ^ 2 + F.w₂ ^ 2 : ℂ) else 0 := by
  have a0 : F.amp φ₁ φ₂ (b - 1) b = F.w₂ * ph φ₂ := by have := F.amp_above φ₁ φ₂ (b - 1); rwa [sub_add_cancel] at this
  rw [a0, amp_self]
  have p1 : ∀ x : ℝ, ph (-x) * ph x = 1 := fun x => by rw [← ph_add, neg_add_cancel, ph_zero]
  have p2 : ph (-φ₂) * ph φ₁ = ph (φ₁ - φ₂) := by rw [← ph_add]; congr 1; ring
  have p3 : ph (-φ₁) * ph φ₂ = ph (-(φ₁ - φ₂)) := by rw [← ph_add]; congr 1; ring
  by_cases c0 : n = b
  · subst c0
    rw [a0, amp_self, hop_eq_zero (by omega) (by omega)]
    simp only [map_mul, Complex.conj_ofReal, conj_ph, ite_true]
    have p4 : (F.sgn : ℂ) * F.sgn = 1 := by exact_mod_cast F.sgn_sq
    linear_combination (F.w₂ : ℂ) ^ 2 * p1 φ₂ + (F.w₁ : ℂ) ^ 2 * F.sgn ^ 2 * p1 φ₁ + (F.w₁ : ℂ) ^ 2 * p4
  · rw [ite_eq_right c0]
    by_cases c1 : n = b + 1
    · subst c1
      rw [amp_above, F.amp_eq_zero (m := b - 1) (by omega) (by omega), hop]
      simp only [map_mul, Complex.conj_ofReal, conj_ph, ite_true, map_zero]
      linear_combination (F.w₁ * F.w₂ * F.sgn : ℂ) * p2
    · by_cases c2 : b = n + 1
      · subst c2
        rw [F.amp_eq_zero (m := n + 1) (by omega) (by omega), add_sub_cancel_right, amp_self, hop, ite_eq_right (by omega), ite_eq_left rfl]
        simp only [map_mul, Complex.conj_ofReal, conj_ph, map_zero]
        linear_combination (F.w₁ * F.w₂ * F.sgn : ℂ) * p3
      · rw [F.amp_eq_zero (m := b) (n := n) (by omega) (by omega), F.amp_eq_zero (m := b - 1) (n := n) (by omega) (by omega), hop_eq_zero (by omega) (by omega)]
        simp

/-- **Two steps over the excited state** from the rung `b` to the rung `n`: one step on the ladder with the laser phase `φ₁ - φ₂`, or no step, which gives the light shift. -/
lemma sum_two_steps {ε : Type*} [Fintype ε] {m : ε → Option ℤ} (inj : ∀ e e' n, m e = some n → m e' = some n → e = e') (φ₁ φ₂ : ℝ) (n : ℤ) {b : ℤ} {e₀ e₁ : ε} (h₀ : m e₀ = some (b - 1)) (h₁ : m e₁ = some b) :
    ∑ e, conj (F.ampAt φ₁ φ₂ (m e) n) * F.ampAt φ₁ φ₂ (m e) b = F.w₁ * F.w₂ * F.sgn * hop (φ₁ - φ₂) n b + if n = b then (F.w₁ ^ 2 + F.w₂ ^ 2 : ℂ) else 0 := by
  classical
  have ne : e₀ ≠ e₁ := fun h => by
    rw [h, h₁, Option.some.injEq] at h₀; omega
  rw [← Finset.sum_subset (Finset.subset_univ {e₀, e₁}) fun e _ he => ?_, Finset.sum_pair ne, h₀, h₁]
  · simp only [ampAt]
    exact F.two_steps φ₁ φ₂ n b
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
    rcases hm : m e with _ | a
    · simp [ampAt]
    simp only [ampAt]
    rw [F.amp_eq_zero (m := a) (n := b) (fun h => he.2 (inj _ _ b (by rw [hm, h]) h₁)) (fun h => he.1 (inj _ _ (b - 1) (by rw [hm, h, add_sub_cancel_right]) h₀)), mul_zero]

end LightFields

/-! ## B. The lasers of the whole atom -/

section Whole

variable {ρ ε : Type*} {r : ρ → ℤ} {m : ε → Option ℤ}

/-- The rung of a state of the atom in its ground state: the two of an ideal pulse, and others. The states in `ε` have none. -/
def nearRung (r : ρ → ℤ) : Fin 2 ⊕ (ρ ⊕ ε) → Option ℤ := Sum.elim (fun a => some (![0, 1] a)) (Sum.elim (fun q => some (r q)) fun _ => none)

/-- The rung of an excited state. Other states in `ε`, such as those with a photon that the atom has emitted, have none. -/
def farRung (m : ε → Option ℤ) : Fin 2 ⊕ (ρ ⊕ ε) → Option ℤ := Sum.elim (fun _ => none) (Sum.elim (fun _ => none) m)

/-- **The rungs of an atom and of its excited state.** Each is there once. The excited state has the rungs that the two states of an ideal pulse are coupled to. -/
structure Rungs (r : ρ → ℤ) (m : ε → Option ℤ) : Prop where
  near : Function.Injective r
  other : ∀ q, r q ≠ 0 ∧ r q ≠ 1
  far : ∀ e e' n, m e = some n → m e' = some n → e = e'
  below : ∃ e, m e = some (-1)
  zero : ∃ e, m e = some 0
  one : ∃ e, m e = some 1

lemma Rungs.near_unique (h : Rungs r m) {i j : Fin 2 ⊕ (ρ ⊕ ε)} {n : ℤ} (hi : nearRung r i = some n) (hj : nearRung r j = some n) : i = j := by
  have h2 := h.other
  rcases i with a | q | e <;> rcases j with b | q' | e' <;> simp only [nearRung, Sum.elim_inl, Sum.elim_inr, Option.some.injEq, reduceCtorEq] at hi hj
  · fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; simp at hi hj; omega)
  · have := h2 q'; fin_cases a <;> simp_all
  · have := h2 q; fin_cases b <;> simp_all
  · rw [h.near (hi.trans hj.symm)]

lemma Rungs.far_unique (h : Rungs r m) {i j : Fin 2 ⊕ (ρ ⊕ ε)} {n : ℤ} (hi : farRung m i = some n) (hj : farRung m j = some n) : i = j := by
  rcases i with a | q | e <;> rcases j with b | q' | e' <;> simp only [farRung, Sum.elim_inl, Sum.elim_inr, reduceCtorEq] at hi hj
  rw [h.far _ _ n hi hj]

/-- The coupling of a state `i` to an excited state `k`. -/
noncomputable def LightFields.couple (F : LightFields) (φ₁ φ₂ : ℝ) (r : ρ → ℤ) (m : ε → Option ℤ) (k i : Fin 2 ⊕ (ρ ⊕ ε)) : ℂ :=
  match farRung m k, nearRung r i with
  | some a, some b => F.amp φ₁ φ₂ a b
  | _, _ => 0

variable (F : LightFields) (φ₁ φ₂ : ℝ)

lemma couple_ne_zero {k i : Fin 2 ⊕ (ρ ⊕ ε)} (h : F.couple φ₁ φ₂ r m k i ≠ 0) : (∃ a, farRung m k = some a) ∧ nearRung r k = none ∧ ∃ b, nearRung r i = some b := by
  unfold LightFields.couple at h
  rcases hk : farRung m k with _ | a <;> rcases hi : nearRung r i with _ | b <;> simp only [hk, hi, ne_eq, not_true_eq_false] at h
  refine ⟨⟨a, rfl⟩, ?_, b, rfl⟩
  rcases k with k | k | k <;> simp_all [farRung, nearRung]

lemma norm_couple_le (k i : Fin 2 ⊕ (ρ ⊕ ε)) : ‖F.couple φ₁ φ₂ r m k i‖ ≤ (if ∃ a, farRung m k = some a ∧ nearRung r i = some a then F.w₁ else 0) +
    if ∃ a, farRung m k = some a ∧ nearRung r i = some (a + 1) then F.w₂ else 0 := by
  have h1 := F.w₁_nonneg
  have h2 := F.w₂_nonneg
  unfold LightFields.couple
  rcases hk : farRung m k with _ | a <;> rcases hi : nearRung r i with _ | b <;> simp only [norm_zero]
  · simp
  · simp
  · simp
  · refine (F.norm_amp_le φ₁ φ₂ a b).trans (le_of_eq ?_)
    simp [eq_comm]

lemma sum_ite_le_of_unique {ι : Type*} [Fintype ι] {p : ι → Prop} [DecidablePred p] (h : ∀ i j, p i → p j → i = j) {w : ℝ} (hw : 0 ≤ w) : ∑ i, (if p i then w else 0) ≤ w := by
  classical
  by_cases hp : ∃ i, p i
  · obtain ⟨i, hi⟩ := hp
    rw [Finset.sum_eq_single i (fun j _ hj => ite_eq_right fun h' => hj (h j i h' hi)) (fun h => absurd (Finset.mem_univ i) h), ite_eq_left hi]
  · rw [Finset.sum_eq_zero fun i _ => ite_eq_right fun hi => hp ⟨i, hi⟩]; exact hw

variable [Fintype ρ] [Fintype ε]

/-- Each state is coupled to at most one state by each beam. -/
lemma sum_couple_le (h : Rungs r m) : (∀ k, ∑ i, ‖F.couple φ₁ φ₂ r m k i‖ ≤ F.w₁ + F.w₂) ∧ ∀ i, ∑ k, ‖F.couple φ₁ φ₂ r m k i‖ ≤ F.w₁ + F.w₂ := by
  classical
  refine ⟨fun k => ?_, fun i => ?_⟩
  · refine (Finset.sum_le_sum fun i _ => norm_couple_le F φ₁ φ₂ k i).trans ?_
    rw [Finset.sum_add_distrib]
    refine add_le_add (sum_ite_le_of_unique ?_ F.w₁_nonneg) (sum_ite_le_of_unique ?_ F.w₂_nonneg)
    all_goals
      rintro i j ⟨a, ha, hi⟩ ⟨b, hb, hj⟩
      rw [ha, Option.some.injEq] at hb
      subst hb
      exact h.near_unique hi hj
  · refine (Finset.sum_le_sum fun k _ => norm_couple_le F φ₁ φ₂ k i).trans ?_
    rw [Finset.sum_add_distrib]
    refine add_le_add (sum_ite_le_of_unique ?_ F.w₁_nonneg) (sum_ite_le_of_unique ?_ F.w₂_nonneg)
    · rintro k l ⟨a, ha, hi⟩ ⟨b, hb, hj⟩
      rw [hi, Option.some.injEq] at hj
      subst hj
      exact h.far_unique ha hb
    · rintro k l ⟨a, ha, hi⟩ ⟨b, hb, hj⟩
      rw [hi, Option.some.injEq, add_left_inj] at hj
      subst hj
      exact h.far_unique ha hb

/-- Two steps over the excited state, for an atom in one of the two states. -/
lemma sum_couple_two (h : Rungs r m) {i : Fin 2 ⊕ (ρ ⊕ ε)} {n : ℤ} (hi : nearRung r i = some n) (b : Fin 2) :
    ∑ k, conj (F.couple φ₁ φ₂ r m k i) * F.couple φ₁ φ₂ r m k (.inl b) = F.w₁ * F.w₂ * F.sgn * hop (φ₁ - φ₂) n (![0, 1] b) + if n = ![0, 1] b then (F.w₁ ^ 2 + F.w₂ ^ 2 : ℂ) else 0 := by
  obtain ⟨e', he'⟩ := h.below
  obtain ⟨e₀, he₀⟩ := h.zero
  obtain ⟨e₁, he₁⟩ := h.one
  have k : ∀ e, F.couple φ₁ φ₂ r m (.inr (.inr e)) i = F.ampAt φ₁ φ₂ (m e) n := fun e => by
    rcases hm : m e with _ | a <;> simp only [LightFields.couple, LightFields.ampAt, farRung, hi, hm, Sum.elim_inr]
  have k' : ∀ e, F.couple φ₁ φ₂ r m (.inr (.inr e)) (.inl b) = F.ampAt φ₁ φ₂ (m e) (![0, 1] b) := fun e => by
    rcases hm : m e with _ | a <;> simp only [LightFields.couple, LightFields.ampAt, farRung, nearRung, hm, Sum.elim_inr, Sum.elim_inl]
  have z : ∀ a j, F.couple φ₁ φ₂ r m (.inl a) j = 0 := fun a j => rfl
  have z' : ∀ q j, F.couple φ₁ φ₂ r m (.inr (.inl q)) j = 0 := fun q j => rfl
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [k, k', z, z', mul_zero, Finset.sum_const_zero, zero_add]
  fin_cases b
  · exact F.sum_two_steps h.far φ₁ φ₂ n (b := 0) (e₀ := e') (e₁ := e₀) (by rw [he']; rfl) he₀
  · exact F.sum_two_steps h.far φ₁ φ₂ n (b := 1) (e₀ := e₀) (e₁ := e₁) (by rw [he₀]; rfl) he₁

/-! ## C. Their equation of motion -/

variable {S : Type*} (E : Fin 2 ⊕ ρ → S → ℝ)

/-- The energies over `ħ` of all states: `E` for the atom in its ground state and `E'` for the others, in the frame that turns with the light. -/
def allEnergies (E' : ε → S → ℝ) (i : Fin 2 ⊕ (ρ ⊕ ε)) : S → ℝ := i.elim (fun a => E (.inl a)) (Sum.elim (fun q => E (.inr q)) E')

/-- Couplings between the states in `ε` only. -/
def onFar (K : ε → ε → ℂ) (i j : Fin 2 ⊕ (ρ ⊕ ε)) : ℂ :=
  match i, j with
  | .inr (.inr e), .inr (.inr e') => K e e'
  | _, _ => 0

/-- **The lasers of the whole atom**: the pulse of the two beams `F` from the time `s₀` on, for the time `T`, with the profile `h` and the phases `φ₁` and `φ₂`. `Q` holds the energies of the states in `ε`, and everything that couples these states to
each other. -/
noncomputable def lightLasers (Q : Lasers ε S) (r : ρ → ℤ) (m : ε → Option ℤ) (T s₀ : ℝ) (h : S → ℝ) : Lasers (Fin 2 ⊕ (ρ ⊕ ε)) S where
  energy := allEnergies E Q.energy
  strength i j s := (F.couple φ₁ φ₂ r m i j + conj (F.couple φ₁ φ₂ r m j i)) * ((if s ∈ Ico s₀ (s₀ + T) then F.shape (s - s₀) / 2 else 0 : ℝ) : ℂ) + onFar (fun e e' => Q.strength e e' s) i j
  profile i j v :=
    match i, j with
    | .inr (.inr e), .inr (.inr e') => Q.profile e e' v
    | _, _ => h v

variable {E} {Q : Lasers ε S} {T s₀ : ℝ} {h : S → ℝ}

omit [Fintype ρ] [Fintype ε] in
lemma couple_far (e e' : ε) : F.couple φ₁ φ₂ r m (.inr (.inr e)) (.inr (.inr e')) = 0 := by
  by_contra c
  obtain ⟨-, -, b, hb⟩ := couple_ne_zero F φ₁ φ₂ c
  exact absurd hb (by simp [nearRung])

omit [Fintype ρ] [Fintype ε] in
/-- The light and the rest act on different pairs of states. -/
lemma light_apply (i j : Fin 2 ⊕ (ρ ⊕ ε)) (s : ℝ) (v : S) : (lightLasers F φ₁ φ₂ E Q r m T s₀ h).strength i j s * (lightLasers F φ₁ φ₂ E Q r m T s₀ h).profile i j v =
    (F.couple φ₁ φ₂ r m i j + conj (F.couple φ₁ φ₂ r m j i)) * ((if s ∈ Ico s₀ (s₀ + T) then F.shape (s - s₀) / 2 else 0 : ℝ) : ℂ) * h v + onFar (fun e e' => Q.strength e e' s * Q.profile e e' v) i j := by
  rcases i with i | i | i <;> rcases j with j | j | j <;> simp [lightLasers, onFar, couple_far]

omit [Fintype ρ] [Fintype ε] in
lemma lightLasers_diagonal (hQ : ∀ e s, Q.strength e e s = 0) (i : Fin 2 ⊕ (ρ ⊕ ε)) (s : ℝ) : (lightLasers F φ₁ φ₂ E Q r m T s₀ h).strength i i s = 0 := by
  have z : F.couple φ₁ φ₂ r m i i = 0 := by
    by_contra c
    obtain ⟨-, k, b, hb⟩ := couple_ne_zero F φ₁ φ₂ c
    rw [k] at hb; exact absurd hb (by simp)
  rcases i with i | i | i <;> simp [lightLasers, z, onFar, hQ]

omit [Fintype ρ] [Fintype ε] in
lemma lightLasers_hermitian [NormedAddCommGroup S] [MeasurableSpace S] (hQ : Q.Hermitian) : (lightLasers F φ₁ φ₂ E Q r m T s₀ h).Hermitian := fun i j s v => by
  have k : conj (onFar (fun e e' => Q.strength e e' s * Q.profile e e' v) i j) = onFar (fun e e' => Q.strength e e' s * Q.profile e e' v) j i := by
    rcases i with i | i | i <;> rcases j with j | j | j <;> simp only [onFar, map_zero]
    exact hQ i j s v
  rw [light_apply, light_apply, map_add, k]
  simp only [map_mul, map_add, Complex.conj_conj, Complex.conj_ofReal]
  rw [add_comm (conj _)]

omit [Fintype ρ] [Fintype ε] in
lemma switched_light (hQ : Lasers.Switched fun s i j => Q.strength i j s) : Lasers.Switched fun s i j => (lightLasers F φ₁ φ₂ E Q r m T s₀ h).strength i j s :=
  ((Lasers.switched_cut (p := fun s => F.shape (s - s₀) / 2) ((F.continuous_shape.comp (by fun_prop)).div_const 2) s₀ (s₀ + T)).prodMk hQ).map
    (u := fun x : ℝ × (ε → ε → ℂ) => fun i j => (F.couple φ₁ φ₂ r m i j + conj (F.couple φ₁ φ₂ r m j i)) * (x.1 : ℂ) + onFar x.2 i j) (by
      refine continuous_pi fun i => continuous_pi fun j => Continuous.add (by fun_prop) ?_
      rcases i with i | i | i <;> rcases j with j | j | j <;> simp only [onFar] <;> fun_prop)

lemma lightLasers_regular [NormedAddCommGroup S] [MeasurableSpace S] (R : Rungs r m) (cE : ∀ i, Continuous (E i)) (ch : Continuous h) {A H : ℝ} (A0 : 0 ≤ A) (hQ : Q.Regular A H) (hH : ∀ v, |h v| ≤ H) :
    ∃ A', 0 ≤ A' ∧ (lightLasers F φ₁ φ₂ E Q r m T s₀ h).Regular A' H := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (F.continuous_shape.continuousOn (s := Icc 0 T))
  have w0 : 0 ≤ F.w₁ + F.w₂ := add_nonneg F.w₁_nonneg F.w₂_nonneg
  have b : ∀ i j, ‖F.couple φ₁ φ₂ r m i j‖ ≤ F.w₁ + F.w₂ := fun i j => (Finset.single_le_sum (f := fun j => ‖F.couple φ₁ φ₂ r m i j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans ((sum_couple_le F φ₁ φ₂ R).1 i)
  have hv : ∀ v, ‖((h v : ℝ) : ℂ)‖ ≤ H := fun v => by rw [Complex.norm_real]; exact hH v
  refine ⟨2 * (F.w₁ + F.w₂) * |C| + A, by positivity, fun i => ?_, fun i j => ?_, fun i j s => ?_, fun i j v => ?_⟩
  · rcases i with a | q | e
    exacts [cE _, cE _, hQ.energy _]
  · rcases i with i | i | i <;> rcases j with j | j | j <;> first | exact hQ.profile _ _ | exact Complex.continuous_ofReal.comp ch
  · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      refine mul_le_mul ((norm_add_le _ _).trans ?_) ?_ (norm_nonneg _) (by positivity)
      · rw [RCLike.norm_conj]; linarith [b i j, b j i]
      · rw [Complex.norm_real]
        split_ifs with hs
        · have h2 := hC (s - s₀) ⟨by linarith [hs.1], by linarith [hs.2]⟩
          rw [norm_div, Real.norm_ofNat]
          have := le_abs_self C
          linarith [norm_nonneg (F.shape (s - s₀))]
        · simp
    · rcases i with i | i | i <;> rcases j with j | j | j <;> simp only [onFar, norm_zero] <;> first | exact A0 | exact hQ.strength_le _ _ s
  · rcases i with i | i | i <;> rcases j with j | j | j <;> first | exact hQ.profile_le _ _ v | exact hv v

end Whole

end PhyslibColdAtoms.Scattering
