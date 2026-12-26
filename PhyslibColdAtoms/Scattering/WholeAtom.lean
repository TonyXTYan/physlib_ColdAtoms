/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.BoundedField

/-!
# A flying atom in the whole light of its beams

## Overview

This file puts the parts together. An atom in the beams of light and in the quantum field, as in `LightField`, gets the further levels that it reaches only over steps far from the resonance, and these steps. All states then have a level, and the lasers between them are the electric field of the
beams, without the rotating-wave approximation, and the emission of photons. For light with a high enough frequency the pulses are as good as in the rotating-wave approximation up to any `z > 0`.

## Key results

* `LightAtom.atomLevel` : the levels of all states, `LightAtom.InField.energy_eq` : their energies.
* `LightAtom.whole` : the atom with further levels, `LightAtom.wholeCounter` : the steps far from the resonance.
* `LightAtom.InField.whole_mirror`, `LightAtom.InField.whole_split` : **the lasers are the electric field of both beams between all levels, and the emission of photons.**
* `LightAtom.exists_frequency_all` : one frequency is high enough for all light within some `q`.
* `LightAtom.InField.exists_frequency` : **for any `z > 0` the light is off by at most `z` more than in the rotating-wave approximation**, from some frequency on.

## Hypotheses

Any finite number of further levels. The emission of photons is taken near the resonance only. The frequency of the light and the momentum of its photons are independent of each other here: `exists_frequency` raises the first and keeps the second and the detuning. `PhotonDispersion` joins them.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate

namespace LightAtom

variable {K : Type} [Fintype K] [DecidableEq K] {N : ℕ} {A : FlyingAtom} {ρ X Γ J : Type} {r : ρ → ℤ} {x : X → ℤ} {γ : Γ → ℤ} {level : J → Level K N}

/-! ## A. The levels of all states -/

omit [Fintype K] [DecidableEq K] in
/-- **The level of each state**: the two states of an ideal pulse and the other rungs without photons, the states of `LightField`, and the further levels. -/
def atomLevel (r : ρ → ℤ) (x : X → ℤ) (γ : Γ → ℤ) (level : J → Level K N) : Fin 2 ⊕ (ρ ⊕ (Dressed X Γ K N ⊕ J)) → Level K N :=
  Sum.elim (fun a => ⟨0, false, ![0, 1] a, 0⟩) (Sum.elim (fun q => ⟨0, false, r q, 0⟩) (Sum.elim (dressedLevel x γ) level))

omit [DecidableEq K] in
/-- Each state has a level of its own. -/
lemma atomLevel_injective (R : Rungs r (dressedRung (Γ := Γ) (K := K) (N := N) x)) (inj : Function.Injective γ) (injl : Function.Injective level) (out : ∀ f, (level f).block ≠ 0) : Function.Injective (atomLevel r x γ level) := by
  have injx : Function.Injective x := fun b b' h => by
    have := R.far (.inl (b, 0)) (.inl (b', 0)) (x b) (by simp [dressedRung]) (by simp [dressedRung, h])
    simpa using this
  have dr : ∀ i j : Dressed X Γ K N, dressedLevel x γ i = dressedLevel x γ j → i = j := fun i j h => by
    rcases i with ⟨b, n⟩ | ⟨b, n⟩ <;> rcases j with ⟨b', n'⟩ | ⟨b', n'⟩ <;> simp only [dressedLevel, Sum.elim_inl, Sum.elim_inr, Level.mk.injEq, reduceCtorEq, false_and, and_false, true_and] at h
    · rw [injx h.1, h.2]
    · rw [inj h.1, Subtype.ext h.2]
  have low : ∀ (n : ℤ) (j : Dressed X Γ K N), (⟨0, false, n, 0⟩ : Level K N) ≠ dressedLevel x γ j := fun n j h => by
    rcases j with ⟨b', n'⟩ | ⟨b', n'⟩ <;> simp only [dressedLevel, Sum.elim_inl, Sum.elim_inr, Level.mk.injEq, reduceCtorEq, false_and, and_false, true_and] at h
    exact n'.2 h.2.symm
  have db : ∀ j : Dressed X Γ K N, (dressedLevel x γ j).block = 0 := fun j => by rcases j with j | j <;> rfl
  have near : ∀ {i j : Fin 2 ⊕ (ρ ⊕ Dressed X Γ K N)} {n n' : ℤ}, nearRung r i = some n → nearRung r j = some n' → (⟨0, false, n, 0⟩ : Level K N) = ⟨0, false, n', 0⟩ → i = j := fun {i j n n'} hi hj h => by
    have e : n = n' := congrArg Level.rung h
    exact R.near_unique hi (e ▸ hj)
  intro i j h
  rcases i with a | q | i | f <;> rcases j with b | q' | j | g
  · have := near (i := .inl a) (j := .inl b) rfl rfl h
    rw [Sum.inl.inj this]
  · exact absurd (near (i := .inl a) (j := .inr (.inl q')) rfl rfl h) (by simp)
  · exact absurd h (low _ _)
  · exact absurd (congrArg Level.block h).symm (out g)
  · exact absurd (near (i := .inr (.inl q)) (j := .inl b) rfl rfl h) (by simp)
  · have := near (i := .inr (.inl q)) (j := .inr (.inl q')) rfl rfl h
    rw [Sum.inl.inj (Sum.inr.inj this)]
  · exact absurd h (low _ _)
  · exact absurd (congrArg Level.block h).symm (out g)
  · exact absurd h.symm (low _ _)
  · exact absurd h.symm (low _ _)
  · rw [dr _ _ h]
  · exact absurd ((congrArg Level.block h).symm.trans (db i)) (out g)
  · exact absurd (congrArg Level.block h) (out f)
  · exact absurd (congrArg Level.block h) (out f)
  · exact absurd ((congrArg Level.block h).trans (db j)) (out f)
  · rw [injl h]

/-! ## B. The atom -/

variable (ℓ : LightAtom A r (dressedRung (Γ := Γ) (K := K) (N := N) x)) (M : FieldModes K) (level) (ω : ℝ)

/-- **The further levels of the atom**, for light with the frequency `ω`. -/
noncomputable def furtherLevels : Further A J where
  around := M.levels level ℓ.mirror A.χ 0 A.mirror.duration 0 (fun v => √(A.mirrorProfile v)) A ℓ.photon ℓ.mirror.D ω
  around' φ := M.levels level ℓ.split (φ + A.freq * A.delay) 0 A.split.duration (A.mirror.duration + A.delay) (fun v => √(A.splitProfile v)) A ℓ.photon ℓ.mirror.D ω
  energy_eq _ := rfl
  free _ := M.kinetic₁_levelEnergy _

/-- **The atom with its further levels.** -/
noncomputable def whole : LightAtom A r (Sum.elim (dressedRung (Γ := Γ) (K := K) (N := N) x) fun _ : J => none) := ℓ.join (ℓ.furtherLevels level M ω)

variable {ℓ M level ω}

omit [Fintype K] [DecidableEq K] in
lemma block_atomLevel (i : Fin 2 ⊕ (ρ ⊕ (Dressed X Γ K N ⊕ J))) : (atomLevel r x γ level i).block = 0 ∨ ∃ f, i = .inr (.inr (.inr f)) := by
  rcases i with a | q | (e | e) | f
  exacts [.inl rfl, .inl rfl, .inl rfl, .inl rfl, .inr ⟨f, rfl⟩]

section Zero

variable {ε : Type} {m : ε → Option ℤ} {F : LightFields} {φ₁ φ₂ T s₀ : ℝ} {h : Space3 → ℝ} {E : Fin 2 ⊕ ρ → Space3 → ℝ} {Q : Lasers ε Space3} {Q' : Lasers J Space3}

omit [Fintype K] [DecidableEq K] in
/-- The beams near the resonance don't reach the further states. -/
lemma couple_further (f : J) (j : Fin 2 ⊕ (ρ ⊕ (ε ⊕ J))) : F.couple φ₁ φ₂ r (Sum.elim m fun _ : J => none) (.inr (.inr (.inr f))) j = 0 ∧ F.couple φ₁ φ₂ r (Sum.elim m fun _ : J => none) j (.inr (.inr (.inr f))) = 0 := by
  constructor
  · by_contra c
    obtain ⟨⟨a, ha⟩, -⟩ := couple_ne_zero F φ₁ φ₂ c
    simp [farRung] at ha
  · by_contra c
    obtain ⟨-, -, a, ha⟩ := couple_ne_zero F φ₁ φ₂ c
    simp [nearRung] at ha

/-- A further state is joined to further states only. -/
lemma light_further (f : J) (j : Fin 2 ⊕ (ρ ⊕ (ε ⊕ J))) (s : ℝ) :
    (lightLasers F φ₁ φ₂ E (Q.side Q') r (Sum.elim m fun _ : J => none) T s₀ h).strength (.inr (.inr (.inr f))) j s = onFar (fun e e' => (Q.side Q').strength e e' s) (.inr (.inr (.inr f))) j ∧
      (lightLasers F φ₁ φ₂ E (Q.side Q') r (Sum.elim m fun _ : J => none) T s₀ h).strength j (.inr (.inr (.inr f))) s = onFar (fun e e' => (Q.side Q').strength e e' s) j (.inr (.inr (.inr f))) := by
  obtain ⟨z1, z2⟩ := couple_further (F := F) (φ₁ := φ₁) (φ₂ := φ₂) (r := r) (m := m) f j
  constructor <;> simp only [lightLasers, z1, z2, map_zero, add_zero, zero_mul, zero_add]

end Zero

/-- The rest of the light doesn't leave a block. -/
lemma light_eq_zero {F : LightFields} {φ₁ φ₂ T s₀ T' s₀' D : ℝ} {h h' : Space3 → ℝ} {photon : Space3} {E : Fin 2 ⊕ ρ → Space3 → ℝ} {Q : Lasers (Dressed X Γ K N) Space3} (out : ∀ f, (level f).block ≠ 0) {i j : Fin 2 ⊕ (ρ ⊕ (Dressed X Γ K N ⊕ J))}
    (hb : (atomLevel r x γ level i).block ≠ (atomLevel r x γ level j).block) (s : ℝ) :
    (lightLasers F φ₁ φ₂ E (Q.side (M.levels level F φ₁ φ₂ T s₀ h A photon D ω)) r (Sum.elim (dressedRung (Γ := Γ) (K := K) (N := N) x) fun _ : J => none) T' s₀' h').strength i j s = 0 := by
  rcases block_atomLevel (r := r) (x := x) (γ := γ) (level := level) i with hi | ⟨f, rfl⟩
  · rcases block_atomLevel (r := r) (x := x) (γ := γ) (level := level) j with hj | ⟨f, rfl⟩
    · exact absurd (hi.trans hj.symm) hb
    · rw [(light_further f i s).2]
      rcases i with a | q | i | g
      exacts [rfl, rfl, rfl, absurd hi (out g)]
  · rw [(light_further f j s).1]
    rcases j with a | q | j | g
    exacts [rfl, rfl, rfl, M.levels_eq_zero (F := F) (φ₁ := φ₁) (φ₂ := φ₂) (T := T) (s₀ := s₀) (h := h) (A := A) (photon := photon) (D := D) (ω := ω) (level := level) (i := f) (j := g) hb s]

/-- The steps far from the resonance join other states than the rest of the light. -/
lemma counter_apart {F : LightFields} {φ₁ φ₂ T s₀ T' s₀' D : ℝ} {h h' : Space3 → ℝ} {photon : Space3} {E : Fin 2 ⊕ ρ → Space3 → ℝ} {Q : Lasers (Dressed X Γ K N) Space3} (out : ∀ f, (level f).block ≠ 0) :
    (lightLasers F φ₁ φ₂ E (Q.side (M.levels level F φ₁ φ₂ T s₀ h A photon D ω)) r (Sum.elim (dressedRung (Γ := Γ) (K := K) (N := N) x) fun _ : J => none) T' s₀' h').Apart (counter F φ₁ φ₂ (atomLevel r x γ level)) := by
  refine ⟨counter_symm F φ₁ φ₂ _, fun i => ?_, fun i j c s => light_eq_zero (γ := γ) out (fun hb => ?_) s⟩
  · by_contra c
    rcases counter_ne_zero F φ₁ φ₂ _ c with c | c <;> have := (against_ne_zero F φ₁ φ₂ c).2.2.1 <;> omega
  · rcases counter_ne_zero F φ₁ φ₂ _ c with c | c <;> have := (against_ne_zero F φ₁ φ₂ c).2.2.1 <;> omega

variable (ℓ M level ω γ) in
/-- **All steps far from the resonance**, in both pulses. -/
noncomputable def wholeCounter (out : ∀ f, (level f).block ≠ 0) : (ℓ.whole level M ω).Counter where
  mirror := counter ℓ.mirror A.χ 0 (atomLevel r x γ level)
  split φ := counter ℓ.split (φ + A.freq * A.delay) 0 (atomLevel r x γ level)
  mirror_apart := counter_apart out
  split_apart _ := counter_apart out

/-! ## C. The energies and the lasers of all states -/

section Field

variable {photon : Space3} (e : ℓ.InField M γ photon)
include e

/-- **The energies are those of the levels.** -/
lemma InField.energy_eq (i : Fin 2 ⊕ (ρ ⊕ (Dressed X Γ K N ⊕ J))) (κ : Space3) : allEnergies (A.rungEnergy r) (ℓ.whole level M ω).around.energy i κ = M.levelEnergy A ℓ.photon ℓ.mirror.D ω (atomLevel r x γ level i) κ := by
  obtain ⟨F, F', same, R, h, h', rfl⟩ := e
  obtain ⟨e1, e2⟩ := M.empty_field (N := N) photon F.D
  have low : ∀ q : Fin 2 ⊕ ρ, A.rungEnergy r q κ = M.levelEnergy A photon F.D ω (⟨0, false, Scattering.rungs r q, 0⟩ : Level K N) κ := fun q => by
    simp [FlyingAtom.rungEnergy, FlyingAtom.rungSite, FieldModes.levelEnergy, e1, e2, add_assoc]
  rcases i with a | q | i | f
  · exact low (.inl a)
  · exact low (.inr q)
  · exact M.energies_eq (A := A) (photon := photon) (D := F.D) (ω := ω) i κ
  · rfl

omit e in
/-- The rates of an atom without photons, from and to its excited state. -/
lemma rate_up {F : LightFields} {φ₁ φ₂ : ℝ} (y : ℂ) (n k : ℤ) (q : Photons K N) : M.levelRate F φ₁ φ₂ y ⟨0, false, n, 0⟩ ⟨0, true, k, q⟩ = (if q = 0 then conj (F.amp φ₁ φ₂ k n) else 0) * y := by
  have z1 : F.along φ₁ φ₂ (⟨0, true, k, q⟩ : Level K N) ⟨0, false, n, 0⟩ = 0 := by simp [LightFields.along]
  have z2 : M.fall (⟨0, false, n, 0⟩ : Level K N) ⟨0, true, k, q⟩ = 0 := by simp [FieldModes.fall]
  have z3 : M.fall (⟨0, true, k, q⟩ : Level K N) ⟨0, false, n, 0⟩ = 0 := by
    by_contra c
    have c' : M.emit (0 : Photons K N) q ≠ 0 := by unfold FieldModes.fall at c; split_ifs at c; exacts [c, absurd rfl c]
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero c'
    have ad : Added j (0 : Photons K N) q := by by_contra k; exact hj (ite_eq_right k)
    have := ad j
    rw [ite_eq_left rfl] at this
    simp at this
  simp only [FieldModes.levelRate, z1, z2, z3, along_eq, map_zero, add_zero, zero_add, eq_comm (a := (0 : Photons K N))]
  split_ifs <;> simp

omit e in
lemma rate_eq_zero {F : LightFields} {φ₁ φ₂ : ℝ} (y : ℂ) {a b : Level K N} (hb : a.block ≠ b.block) : M.levelRate F φ₁ φ₂ y a b = 0 := by
  have z1 : F.along φ₁ φ₂ b a = 0 := by by_contra k; exact hb (along_ne_zero F φ₁ φ₂ k).2.2.1
  have z2 : F.along φ₁ φ₂ a b = 0 := by by_contra k; exact hb (along_ne_zero F φ₁ φ₂ k).2.2.1.symm
  have z3 : M.fall b a = 0 := by by_contra k; exact hb (M.fall_ne_zero k).2.2.1
  have z4 : M.fall a b = 0 := by by_contra k; exact hb (M.fall_ne_zero k).2.2.1.symm
  simp only [FieldModes.levelRate, z1, z2, z3, z4, map_zero, add_zero, zero_mul]

omit e in
/-- The rest of the light between any two levels. -/
lemma light_levels {F : LightFields} {φ₁ φ₂ T s₀ D D' : ℝ} {h : Space3 → ℝ} {photon photon' : Space3} {E : Fin 2 ⊕ ρ → Space3 → ℝ} (out : ∀ f, (level f).block ≠ 0) {Q : Lasers (Dressed X Γ K N ⊕ J) Space3}
    (hQ : Q = (M.around x γ F φ₁ φ₂ T s₀ h A photon D).side (M.levels level F φ₁ φ₂ T s₀ h A photon' D' ω)) (i j : Fin 2 ⊕ (ρ ⊕ (Dressed X Γ K N ⊕ J))) (s : ℝ) (v : Space3) :
    (lightLasers F φ₁ φ₂ E Q r (Sum.elim (dressedRung (Γ := Γ) (K := K) (N := N) x) fun _ : J => none) T s₀ h).strength i j s * (lightLasers F φ₁ φ₂ E Q r (Sum.elim (dressedRung (Γ := Γ) (K := K) (N := N) x) fun _ : J => none) T s₀ h).profile i j v =
    M.levelRate F φ₁ φ₂ (((if s ∈ Ico s₀ (s₀ + T) then F.shape (s - s₀) / 2 else 0 : ℝ) : ℂ) * h v) (atomLevel r x γ level i) (atomLevel r x γ level j) := by
  by_cases hb : (atomLevel r x γ level i).block = (atomLevel r x γ level j).block
  swap
  · rw [rate_eq_zero _ hb, hQ, light_eq_zero (γ := γ) out hb s, zero_mul]
  obtain ⟨y, hy⟩ : ∃ y : ℂ, y = ((if s ∈ Ico s₀ (s₀ + T) then F.shape (s - s₀) / 2 else 0 : ℝ) : ℂ) := ⟨_, rfl⟩
  have cy : conj (y * h v) = y * h v := by rw [hy, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
  obtain ⟨m, hm⟩ : ∃ m : Dressed X Γ K N ⊕ J → Option ℤ, m = Sum.elim (dressedRung (Γ := Γ) (K := K) (N := N) x) fun _ : J => none := ⟨_, rfl⟩
  rw [light_apply, ← hy, ← hm]
  -- the plain ladder, with the rung of each state
  have low : ∀ q : Fin 2 ⊕ ρ, ∃ k : Fin 2 ⊕ (ρ ⊕ (Dressed X Γ K N ⊕ J)), k = Sum.elim (fun a => .inl a) (fun q => .inr (.inl q)) q ∧ nearRung r k = some (Scattering.rungs r q) ∧ farRung m k = none ∧ atomLevel r x γ level k = ⟨0, false, Scattering.rungs r q, 0⟩ := fun q => by
    rcases q with a | q <;> exact ⟨_, rfl, rfl, rfl, rfl⟩
  have none_none : ∀ {i j}, farRung m i = none → F.couple φ₁ φ₂ r m i j = 0 := fun {i j} hi => by simp only [LightFields.couple, hi]
  have far_none : ∀ (e : Dressed X Γ K N ⊕ J) i, F.couple φ₁ φ₂ r m i (.inr (.inr e)) = 0 := fun e i => by
    by_contra c
    obtain ⟨-, -, b, hb⟩ := couple_ne_zero F φ₁ φ₂ c
    simp [nearRung] at hb
  have up : ∀ (d : Dressed X Γ K N) {k} {n : ℤ}, nearRung r k = some n → atomLevel r x γ level k = ⟨0, false, n, 0⟩ → conj (F.couple φ₁ φ₂ r m (.inr (.inr (.inl d))) k) * y * h v = M.levelRate F φ₁ φ₂ (y * h v) (atomLevel r x γ level k) (dressedLevel x γ d) := fun d k n hk hl => by
    rw [hl]
    rcases d with ⟨b, q⟩ | ⟨b, q⟩
    · change _ = M.levelRate F φ₁ φ₂ (y * h v) ⟨0, false, n, 0⟩ ⟨0, true, x b, q⟩
      rw [rate_up, mul_assoc]
      congr 1
      by_cases q0 : q = 0 <;> simp [LightFields.couple, farRung, hm, dressedRung, hk, q0]
    · rw [FieldModes.levelRate_same M _ (by simp only [dressedLevel, Sum.elim_inr])]
      simp [LightFields.couple, farRung, hm, dressedRung]
  have plain : ∀ {k k'} {n n' : ℤ}, farRung m k = none → farRung m k' = none → atomLevel r x γ level k = ⟨0, false, n, 0⟩ → atomLevel r x γ level k' = ⟨0, false, n', 0⟩ →
      (F.couple φ₁ φ₂ r m k k' + conj (F.couple φ₁ φ₂ r m k' k)) * y * h v + 0 = M.levelRate F φ₁ φ₂ (y * h v) (atomLevel r x γ level k) (atomLevel r x γ level k') := fun {k k' n n'} h1 h2 h3 h4 => by
    rw [none_none h1, none_none h2, h3, h4]
    refine Eq.trans ?_ (M.levelRate_same (F := F) (φ₁ := φ₁) (φ₂ := φ₂) (y * h v) (a := ⟨0, false, n, 0⟩) (b := ⟨0, false, n', 0⟩) rfl).symm; simp
  have lad : ∀ (q : Fin 2 ⊕ ρ) (d : Dressed X Γ K N) {k}, k = Sum.elim (fun a => .inl a) (fun q => .inr (.inl q)) q →
      (F.couple φ₁ φ₂ r m k (.inr (.inr (.inl d))) + conj (F.couple φ₁ φ₂ r m (.inr (.inr (.inl d))) k)) * y * h v + 0 = M.levelRate F φ₁ φ₂ (y * h v) (atomLevel r x γ level k) (dressedLevel x γ d) := fun q d k hk => by
    obtain ⟨k', e1, e2, e3, e4⟩ := low q
    rw [e1, ← hk] at e2 e3 e4
    rw [none_none e3, zero_add, add_zero]
    exact up d e2 e4
  have lad' : ∀ (q : Fin 2 ⊕ ρ) (d : Dressed X Γ K N) {k}, k = Sum.elim (fun a => .inl a) (fun q => .inr (.inl q)) q →
      (F.couple φ₁ φ₂ r m (.inr (.inr (.inl d))) k + conj (F.couple φ₁ φ₂ r m k (.inr (.inr (.inl d))))) * y * h v + 0 = M.levelRate F φ₁ φ₂ (y * h v) (dressedLevel x γ d) (atomLevel r x γ level k) := fun q d k hk => by
    rw [← M.levelRate_symm _ cy, ← lad q d hk]
    simp only [map_add, map_mul, Complex.conj_conj, Complex.conj_ofReal, map_zero]
    rw [show conj y = y by rw [hy, Complex.conj_ofReal]]; ring
  rcases i with a | q | i | f <;> rcases j with b | q' | j | g
  · exact plain rfl rfl rfl rfl
  · exact plain rfl rfl rfl rfl
  · exact lad (.inl a) j rfl
  · exact absurd hb.symm (out g)
  · exact plain rfl rfl rfl rfl
  · exact plain rfl rfl rfl rfl
  · exact lad (.inr q) j rfl
  · exact absurd hb.symm (out g)
  · exact lad' (.inl b) i rfl
  · exact lad' (.inr q') i rfl
  · rw [far_none, far_none, hQ, hy]
    simp only [map_zero, add_zero, zero_mul, zero_add]
    exact M.around_apply (A := A) (photon := photon) (D := D) i j s v
  · rw [atomLevel] at hb; rcases i with i | i <;> exact absurd hb.symm (out g)
  · exact absurd hb (out f)
  · exact absurd hb (out f)
  · rw [atomLevel] at hb; rcases j with i | i <;> exact absurd hb (out f)
  · rw [far_none, far_none, hQ, hy]
    simp only [map_zero, add_zero, zero_mul, zero_add]
    exact M.levels_apply (A := A) (photon := photon') (D := D') (ω := ω) f g s v

/-- What the atom in the field is made of. -/
lemma InField.around_eq : ℓ.around = M.around x γ ℓ.mirror A.χ 0 A.mirror.duration 0 (fun v => √(A.mirrorProfile v)) A ℓ.photon ℓ.mirror.D ∧
    ∀ φ, ℓ.around' φ = M.around x γ ℓ.split (φ + A.freq * A.delay) 0 A.split.duration (A.mirror.duration + A.delay) (fun v => √(A.splitProfile v)) A ℓ.photon ℓ.mirror.D := by
  obtain ⟨F, F', same, R, h, h', rfl⟩ := e
  exact ⟨rfl, fun _ => rfl⟩

omit e in
/-- **The electric field of the beams and the emission of photons**, between the levels `a` and `b`: `y` is the strength of the field. The atom goes from `b` to `a`. -/
noncomputable def _root_.PhyslibColdAtoms.Scattering.FieldModes.dipoleRate (M : FieldModes K) (F : LightFields) (φ₁ φ₂ : ℝ) (y : ℂ) (a b : Level K N) : ℂ := (F.dip φ₁ φ₂ b a + conj (F.dip φ₁ φ₂ a b)) * y + (M.fall b a + conj (M.fall a b))

omit e in
lemma dipoleRate_eq (F : LightFields) (φ₁ φ₂ : ℝ) (y : ℂ) {ι : Type*} (L : ι → Level K N) (i j : ι) : M.dipoleRate F φ₁ φ₂ y (L i) (L j) = M.levelRate F φ₁ φ₂ y (L i) (L j) + counter F φ₁ φ₂ L i j * y := by
  rw [FieldModes.dipoleRate, FieldModes.levelRate, counter, F.dip_eq, F.dip_eq, map_add]; ring

variable [Fintype ρ] [Fintype X] [Fintype Γ] [Fintype J]

/-- **The lasers of the mirror pulse are the electric field of its two beams between all levels**, `w₁ cos(k₁x - ω₁s) + w₂ cos(k₂x - ω₂s)`, and the emission of photons. -/
theorem InField.whole_mirror (out : ∀ f, (level f).block ≠ 0) {D₁ : Set Space3} {B w w' V β Y gM gS : ℝ} (c : (ℓ.whole level M ω).Beams D₁ B w w' V β Y gM gS) (i j : Fin 2 ⊕ (ρ ⊕ (Dressed X Γ K N ⊕ J))) (s : ℝ) (v : Space3) :
    (((ℓ.wholeCounter γ level M ω out).lasers c).mirror ()).strength i j s * (((ℓ.wholeCounter γ level M ω out).lasers c).mirror ()).profile i j v =
      M.dipoleRate ℓ.mirror A.χ 0 (((if s ∈ Ico 0 (0 + A.mirror.duration) then ℓ.mirror.shape (s - 0) / 2 else 0 : ℝ) : ℂ) * ((√(A.mirrorProfile v) : ℝ) : ℂ)) (atomLevel r x γ level i) (atomLevel r x γ level j) := by
  rw [dipoleRate_eq]
  refine ((ℓ.wholeCounter γ level M ω out).mirror_apart.apply (p := fun s => ℓ.mirror.shape s / 2) (s₀ := 0) (T := A.mirror.duration) (h := fun v => √(A.mirrorProfile v)) i j s v).trans ?_
  refine congrArg₂ (· + ·) ?_ (mul_assoc _ _ _)
  exact light_levels (M := M) (F := ℓ.mirror) (A := A) (photon := ℓ.photon) (photon' := ℓ.photon) (D := ℓ.mirror.D) (D' := ℓ.mirror.D) (ω := ω) (E := A.rungEnergy r) (h := fun v => √(A.mirrorProfile v)) (Q := ℓ.around.side (ℓ.furtherLevels level M ω).around) out
    (congrArg (fun P : Lasers (Dressed X Γ K N) Space3 => P.side (ℓ.furtherLevels level M ω).around) e.around_eq.1) i j s v

/-- **The same for the splitting pulse.** -/
theorem InField.whole_split (out : ∀ f, (level f).block ≠ 0) {D₁ : Set Space3} {B w w' V β Y gM gS : ℝ} (c : (ℓ.whole level M ω).Beams D₁ B w w' V β Y gM gS) (φ : ℝ) (i j : Fin 2 ⊕ (ρ ⊕ (Dressed X Γ K N ⊕ J))) (s : ℝ) (v : Space3) :
    (((ℓ.wholeCounter γ level M ω out).lasers c).split () φ).strength i j s * (((ℓ.wholeCounter γ level M ω out).lasers c).split () φ).profile i j v =
      M.dipoleRate ℓ.split (φ + A.freq * A.delay) 0 (((if s ∈ Ico (A.mirror.duration + A.delay) (A.mirror.duration + A.delay + A.split.duration) then ℓ.split.shape (s - (A.mirror.duration + A.delay)) / 2 else 0 : ℝ) : ℂ) * ((√(A.splitProfile v) : ℝ) : ℂ))
        (atomLevel r x γ level i) (atomLevel r x γ level j) := by
  rw [dipoleRate_eq]
  refine (((ℓ.wholeCounter γ level M ω out).split_apart φ).apply (p := fun s => ℓ.split.shape s / 2) (s₀ := A.mirror.duration + A.delay) (T := A.split.duration) (h := fun v => √(A.splitProfile v)) i j s v).trans ?_
  refine congrArg₂ (· + ·) ?_ (mul_assoc _ _ _)
  exact light_levels (M := M) (F := ℓ.split) (A := A) (photon := ℓ.photon) (photon' := ℓ.photon) (D := ℓ.mirror.D) (D' := ℓ.mirror.D) (ω := ω) (E := A.rungEnergy r) (h := fun v => √(A.splitProfile v)) (Q := (ℓ.around' φ).side ((ℓ.furtherLevels level M ω).around' φ)) out
    (congrArg (fun P : Lasers (Dressed X Γ K N) Space3 => P.side ((ℓ.furtherLevels level M ω).around' φ)) (e.around_eq.2 φ)) i j s v

omit e in
variable (A r x γ) in
omit [Fintype ρ] in
/-- The states that don't belong to the plain ladder change at most at a rate `a` that knows nothing of the frequency of the light. One `a` holds for all light within `q` that comes in the fields `F` and `F'`. -/
lemma exists_rate_all (F F' : LightFields) (B q : ℝ) (level : J → Level K N) : ∃ a : ℝ, 0 ≤ a ∧ ∀ {M : FieldModes K} {photon : Space3} {ℓ : LightAtom A r (dressedRung (Γ := Γ) (K := K) (N := N) x)}, ℓ.InField M γ photon → ℓ.mirror = F → ℓ.split = F' → M.Within photon q →
    (∀ κ, A.mirrorBeam.strength κ ≤ B ∧ A.splitBeam.strength κ ≤ B) → ∀ ω s v (y : Dressed X Γ K N ⊕ J → ℂ),
    ‖vec (through (fun e e' => (ℓ.whole level M ω).around.strength e e' s * (ℓ.whole level M ω).around.profile e e' v) y)‖ ≤ a * ‖vec y‖ ∧
      ∀ φ, ‖vec (through (fun e e' => ((ℓ.whole level M ω).around' φ).strength e e' s * ((ℓ.whole level M ω).around' φ).profile e e' v) y)‖ ≤ a * ‖vec y‖ := by
  obtain ⟨Q, eQ⟩ : ∃ Q, Q = |q| * √(N + 1) := ⟨_, rfl⟩
  have Q0 : 0 ≤ Q := by rw [eQ]; positivity
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (F.continuous_shape.continuousOn (s := Icc 0 A.mirror.duration))
  obtain ⟨C', hC'⟩ := isCompact_Icc.exists_bound_of_continuousOn (F'.continuous_shape.continuousOn (s := Icc 0 A.split.duration))
  have root : ∀ {g : ℝ}, g ≤ B → |√g| ≤ √B := fun {g} hg => by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt hg
  have w := add_nonneg F.w₁_nonneg F.w₂_nonneg
  have w' := add_nonneg F'.w₁_nonneg F'.w₂_nonneg
  obtain ⟨b, hb⟩ : ∃ b, b = 2 * (F.w₁ + F.w₂) * (|C| * √B) + 2 * Q := ⟨_, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b', b' = 2 * (F'.w₁ + F'.w₂) * (|C'| * √B) + 2 * Q := ⟨_, rfl⟩
  have b0 : 0 ≤ b := by rw [hb]; positivity
  have b0' : 0 ≤ b' := by rw [hb']; positivity
  obtain ⟨a, ha⟩ : ∃ a, a = (Fintype.card (Dressed X Γ K N) + Fintype.card J : ℝ) * (b + b') := ⟨_, rfl⟩
  have a0 : 0 ≤ a := by rw [ha]; positivity
  have c1 : (Fintype.card (Dressed X Γ K N) : ℝ) * b ≤ a := by rw [ha]; exact mul_le_mul (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (Dressed X Γ K N)), Nat.cast_nonneg (α := ℝ) (Fintype.card J)]) (by linarith) b0 (by positivity)
  have c2 : (Fintype.card J : ℝ) * b ≤ a := by rw [ha]; exact mul_le_mul (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (Dressed X Γ K N)), Nat.cast_nonneg (α := ℝ) (Fintype.card J)]) (by linarith) b0 (by positivity)
  have c3 : (Fintype.card (Dressed X Γ K N) : ℝ) * b' ≤ a := by rw [ha]; exact mul_le_mul (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (Dressed X Γ K N)), Nat.cast_nonneg (α := ℝ) (Fintype.card J)]) (by linarith) b0' (by positivity)
  have c4 : (Fintype.card J : ℝ) * b' ≤ a := by rw [ha]; exact mul_le_mul (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (Dressed X Γ K N)), Nat.cast_nonneg (α := ℝ) (Fintype.card J)]) (by linarith) b0' (by positivity)
  refine ⟨a, a0, fun {M photon ℓ} e hF hF' within hB ω s v y => ?_⟩
  obtain ⟨e1, e2⟩ := e.around_eq
  have hQ : ∀ n : Photons K N × Photons K N, ‖M.emit n.1 n.2‖ ≤ Q := fun n => (within.emit_le n.1 n.2).trans (by rw [eQ]; exact mul_le_mul_of_nonneg_right (le_abs_self q) (Real.sqrt_nonneg _))
  subst hF hF'
  refine ⟨?_, fun φ => ?_⟩
  · have f := FieldModes.norm_field_le (F := ℓ.mirror) (T := A.mirror.duration) (s₀ := 0) (h := fun v => √(A.mirrorProfile v)) (S := |C|) (H := √B) (fun s hs => (hC s hs).trans (le_abs_self C)) (abs_nonneg _) (fun v => root (hB _).1) s v
    refine norm_through_side_le (P := ℓ.around) (Q := (ℓ.furtherLevels level M ω).around) a0 (fun y => ?_) (fun y => ?_) y
    · rw [e1]
      simp only [M.around_apply]
      exact (M.norm_through_levelRate_le (level := dressedLevel x γ) (fun n n' => hQ (n', n)) f y).trans (mul_le_mul_of_nonneg_right (by rw [← hb]; exact c1) (norm_nonneg _))
    · simp only [furtherLevels, M.levels_apply]
      exact (M.norm_through_levelRate_le (level := level) (fun n n' => hQ (n', n)) f y).trans (mul_le_mul_of_nonneg_right (by rw [← hb]; exact c2) (norm_nonneg _))
  · have f := FieldModes.norm_field_le (F := ℓ.split) (T := A.split.duration) (s₀ := A.mirror.duration + A.delay) (h := fun v => √(A.splitProfile v)) (S := |C'|) (H := √B) (fun s hs => (hC' s hs).trans (le_abs_self C')) (abs_nonneg _) (fun v => root (hB _).2) s v
    refine norm_through_side_le (P := ℓ.around' φ) (Q := (ℓ.furtherLevels level M ω).around' φ) a0 (fun y => ?_) (fun y => ?_) y
    · rw [e2]
      simp only [M.around_apply]
      exact (M.norm_through_levelRate_le (level := dressedLevel x γ) (fun n n' => hQ (n', n)) f y).trans (mul_le_mul_of_nonneg_right (by rw [← hb']; exact c3) (norm_nonneg _))
    · simp only [furtherLevels, M.levels_apply]
      exact (M.norm_through_levelRate_le (level := level) (fun n n' => hQ (n', n)) f y).trans (mul_le_mul_of_nonneg_right (by rw [← hb']; exact c4) (norm_nonneg _))

omit [Fintype ρ] e in
/-- The bounds on the light hold for the atom with its further levels. -/
lemma Beams.whole {D₁ : Set Space3} {B w w' V β Y gM gS : ℝ} (c : ℓ.Beams D₁ B w w' V β Y gM gS) (level : J → Level K N) (ω : ℝ) : (ℓ.whole level M ω).Beams D₁ B w w' V β Y gM gS := by
  have root : ∀ {g : ℝ}, g ≤ B → |√g| ≤ max 1 B := fun {g} hg => by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_iff.2 ⟨le_max_of_le_left zero_le_one, (hg.trans (le_max_right 1 B)).trans ?_⟩
    nlinarith [le_max_left 1 B]
  refine c.join (f := ℓ.furtherLevels level M ω) fun φ => ?_
  obtain ⟨m₁, q₁⟩ := M.levels_oneAtom (level := level) (F := ℓ.mirror) (φ₁ := A.χ) (φ₂ := 0) (T := A.mirror.duration) (s₀ := 0) (A := A) (photon := ℓ.photon) (D := ℓ.mirror.D) (ω := ω) (le_max_left 1 B) A.continuous_mirrorProfile.sqrt fun v => root (c.mirror_le _)
  obtain ⟨m₂, q₂⟩ := M.levels_oneAtom (level := level) (F := ℓ.split) (φ₁ := φ + A.freq * A.delay) (φ₂ := 0) (T := A.split.duration) (s₀ := A.mirror.duration + A.delay) (A := A) (photon := ℓ.photon) (D := ℓ.mirror.D) (ω := ω) (le_max_left 1 B) A.continuous_splitProfile.sqrt fun v => root (c.split_le _)
  exact ⟨max m₁ m₂, q₁.mono (le_max_left _ _) le_rfl, q₂.mono (le_max_right _ _) le_rfl⟩

omit [Fintype ρ] [Fintype X] [Fintype Γ] [Fintype J] e in
/-- The profiles stay uniformly continuous. -/
lemma Even.whole (h : ℓ.Even) (level : J → Level K N) (ω : ℝ) : (ℓ.whole level M ω).Even :=
  Even.join (f := ℓ.furtherLevels level M ω) h (fun i j => M.levels_uniform (uniformContinuous_mirrorProfile h.mirror) i j) fun _ i j => M.levels_uniform (uniformContinuous_splitProfile h.split) i j

omit e in
/-- **The same frequency is high enough for all light within `q`** that comes in the fields `F` and `F'`: from there on it is as good as in the rotating-wave approximation, up to any `z > 0`. -/
theorem exists_frequency_all (F F' : LightFields) {D₁ : Set Space3} {B w w' V β Y gM gS R z : ℝ} (q : ℝ) (hR : ∀ κ ∈ D₁, ‖κ‖ ≤ R) (inj : Function.Injective γ) (injl : Function.Injective level) (out : ∀ f, (level f).block ≠ 0) (hz : 0 < z) :
    ∃ ω₀ : ℝ, ∀ {M : FieldModes K} {photon : Space3} {ℓ : LightAtom A r (dressedRung (Γ := Γ) (K := K) (N := N) x)}, ℓ.InField M γ photon → ℓ.mirror = F → ℓ.split = F' → M.Within photon q → ℓ.Beams D₁ B w w' V β Y gM gS →
      ∀ ω ≥ ω₀, ∃ a G : ℝ, (ℓ.wholeCounter γ level M ω out).Fast D₁ a G ∧ Counter.off (ℓ.whole level M ω) w w' V β Y a G ≤ ℓ.off w w' V β Y + z := by
  obtain ⟨a, a0, ha⟩ := exists_rate_all A r x γ F F' B q level
  -- a bound on all energies, without the frequency of the light
  obtain ⟨k₀, hk₀⟩ := FieldModes.exists_energy_le A F.D R q (atomLevel r x γ level)
  obtain ⟨n, hn⟩ : ∃ n, n = 2 * (2 * w + A.mirror.duration * ((2 * (2 * w + a) + w) * w + w')) + 4 * (2 * w + A.split.duration * ((2 * (2 * w + a) + w) * w + w')) := ⟨_, rfl⟩
  refine ⟨k₀ + (|n| / z + 1) / 2, fun {M photon ℓ} e hF hF' within c ω hω => ⟨a, 2 * ω - 2 * k₀, ?_, ?_⟩⟩
  · have R' : Rungs r (dressedRung (Γ := Γ) (K := K) (N := N) x) := by obtain ⟨F, F', same, R, h, h', rfl⟩ := e; exact R.dressed
    have injL := atomLevel_injective R' inj injl out
    have hk : ∀ i, ∀ κ ∈ D₁, |M.levelEnergy A ℓ.photon ℓ.mirror.D 0 (atomLevel r x γ level i) κ| ≤ k₀ := fun i κ hκ => by
      have hp : ℓ.photon = photon := by obtain ⟨_, _, _, _, _, _, rfl⟩ := e; rfl
      rw [hp, hF]; exact hk₀ M photon within i κ (hR κ hκ)
    have G0 : 0 < 2 * ω - 2 * k₀ := by have : 0 ≤ |n| / z := by positivity
                                       linarith
    have gap : ∀ {F : LightFields} {φ₁ φ₂ : ℝ}, ∀ κ ∈ D₁, ∀ i j, counter F φ₁ φ₂ (atomLevel r x γ level) i j ≠ 0 →
        2 * ω - 2 * k₀ ≤ |allEnergies (A.rungEnergy r) (ℓ.whole level M ω).around.energy i κ - allEnergies (A.rungEnergy r) (ℓ.whole level M ω).around.energy j κ| := fun {F φ₁ φ₂} κ hκ i j h => by
      rw [e.energy_eq, e.energy_eq]
      rcases counter_ne_zero F φ₁ φ₂ _ h with h | h
      · rw [abs_sub_comm]
        exact M.gap_of_against F φ₁ φ₂ h (hk _ κ hκ) (hk _ κ hκ)
      · exact M.gap_of_against F φ₁ φ₂ h (hk _ κ hκ) (hk _ κ hκ)
    exact ⟨sum_counter_le _ _ _ _ injL, fun φ => sum_counter_le _ _ _ _ injL, gap, fun φ => gap, fun s v y => (ha e hF hF' within (fun κ => ⟨c.mirror_le κ, c.split_le κ⟩) ω s v y).1, fun φ s v y => (ha e hF hF' within (fun κ => ⟨c.mirror_le κ, c.split_le κ⟩) ω s v y).2 φ, a0, G0⟩
  · have G1 : |n| / z + 1 ≤ 2 * ω - 2 * k₀ := by linarith
    have G0 : 0 < 2 * ω - 2 * k₀ := lt_of_lt_of_le (by positivity) G1
    have e1 : Counter.off (ℓ.whole level M ω) w w' V β Y a (2 * ω - 2 * k₀) = ℓ.off w w' V β Y + n / (2 * ω - 2 * k₀) := by
      rw [Counter.off, farOff, farOff, hn]
      change ℓ.off w w' V β Y + _ = _
      ring
    rw [e1]
    refine add_le_add le_rfl ((div_le_iff₀ G0).2 ((le_abs_self n).trans ?_))
    have h2 : |n| = z * (|n| / z) := by field_simp
    rw [h2]
    exact mul_le_mul_of_nonneg_left (by linarith) hz.le

/-- **Light with a high enough frequency is as good as in the rotating-wave approximation**, up to any `z > 0`, for momenta in a ball. The further levels may be any finite number, in any blocks. -/
theorem InField.exists_frequency {D₁ : Set Space3} {B w w' V β Y gM gS R z : ℝ} (c : ℓ.Beams D₁ B w w' V β Y gM gS) (hR : ∀ κ ∈ D₁, ‖κ‖ ≤ R) (inj : Function.Injective γ) (injl : Function.Injective level) (out : ∀ f, (level f).block ≠ 0) (hz : 0 < z) :
    ∃ ω₀ : ℝ, ∀ ω ≥ ω₀, ∃ a G : ℝ, (ℓ.wholeCounter γ level M ω out).Fast D₁ a G ∧ Counter.off (ℓ.whole level M ω) w w' V β Y a G ≤ ℓ.off w w' V β Y + z := by
  obtain ⟨q, hq⟩ := M.exists_within photon
  obtain ⟨ω₀, h⟩ := exists_frequency_all (A := A) (r := r) (x := x) ℓ.mirror ℓ.split q hR inj injl out hz
  exact ⟨ω₀, h e rfl rfl hq c⟩

end Field

end LightAtom

end PhyslibColdAtoms.Scattering
