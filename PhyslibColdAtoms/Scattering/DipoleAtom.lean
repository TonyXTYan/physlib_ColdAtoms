/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.Virtual

/-!
# A flying atom with the whole electric dipole coupling

## Overview

The atom of `WholeAtom` feels the whole electric field of the beams, and it emits photons near the resonance. This file adds the steps with virtual photons. Then no rotating-wave approximation is left during the pulses: the atom goes up or down, and in each step it takes up a photon from one of the beams or from a mode
of the field, or gives one to it.

## Key results

* `LightAtom.dipoleLasers` : the lasers with all of these steps.
* `LightAtom.InField.dipole_mirror`, `LightAtom.InField.dipole_split` : **they are the coupling to the electric field of the beams and of the modes, between all levels.**
* `LightAtom.exists_frequency_dipole_all` : one frequency is high enough for all light within some `q`.
* `LightAtom.InField.exists_frequency_dipole` : **for light with a high enough frequency the virtual photons change the pulses as little as we like.**
* `SixTail.dipole_trials_two_gaussian_chsh_square` : **two Gaussian atoms reach `S > 2√2 - δ - ε - C' g/l` without the rotating-wave approximation.**
* `exists_dipole_beams` : such light exists.

## Hypotheses

Those of `WholeAtom` without the rotating-wave approximation for the emission. The beams are classical, and the atom has a finite number of levels, with a finite number of modes and photons. The coupling to the modes acts during the times `[0, σ]` and `[ρ₀, ρ']` around the two pulses, and not on the flight between them.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate ENNReal

namespace LightAtom

section Levels

variable {K : Type} [Fintype K] [DecidableEq K] {N : ℕ} {A : FlyingAtom} {ρ X Γ J : Type} {r : ρ → ℤ} {x : X → ℤ} {γ : Γ → ℤ} {level : J → Level K N}
variable [Fintype ρ] [Fintype X] [Fintype Γ] [Fintype J]
variable {ℓ : LightAtom A r (dressedRung (Γ := Γ) (K := K) (N := N) x)} {M : FieldModes K} {ω : ℝ} {D₁ : Set Space3} {B w w' V β Y gM gS : ℝ}

/-! ## A. The lasers -/

omit [Fintype ρ] [Fintype X] [Fintype Γ] [Fintype J] in
/-- The steps with virtual photons join other states than the beams and the emission do. -/
lemma virtual_apart {F : LightFields} {φ₁ φ₂ T s₀ T' s₀' T'' s₀'' D : ℝ} {p : ℝ → ℝ} {h h' h'' : Space3 → ℝ} {photon : Space3} {E : Fin 2 ⊕ ρ → Space3 → ℝ} {Q : Lasers (Dressed X Γ K N) Space3} (out : ∀ f, (level f).block ≠ 0) :
    ((lightLasers F φ₁ φ₂ E (Q.side (M.levels level F φ₁ φ₂ T s₀ h A photon D ω)) r (Sum.elim (dressedRung (Γ := Γ) (K := K) (N := N) x) fun _ : J => none) T' s₀' h').withFar (counter F φ₁ φ₂ (atomLevel r x γ level)) p s₀'' T'' h'').Apart (M.virtual (atomLevel r x γ level)) := by
  have step : ∀ {i j}, M.virtual (atomLevel r x γ level) i j ≠ 0 → (atomLevel r x γ level i).block ≠ (atomLevel r x γ level j).block ∧ (atomLevel r x γ level i).photons ≠ (atomLevel r x γ level j).photons := fun {i j} c => by
    rcases M.virtual_ne_zero c with c | c
    · obtain ⟨-, -, h1, -, h2⟩ := M.rise_ne_zero c; exact ⟨by omega, h2⟩
    · obtain ⟨-, -, h1, -, h2⟩ := M.rise_ne_zero c; exact ⟨by omega, h2.symm⟩
  refine ⟨M.virtual_symm, fun i => by_contra fun c => (step c).1 rfl, fun i j c s => ?_⟩
  obtain ⟨h1, h2⟩ := step c
  have z : counter F φ₁ φ₂ (atomLevel r x γ level) i j = 0 := by
    by_contra c'
    rcases counter_ne_zero F φ₁ φ₂ _ c' with c' | c'
    · exact h2 (against_ne_zero F φ₁ φ₂ c').2.2.2.1
    · exact h2 (against_ne_zero F φ₁ φ₂ c').2.2.2.1.symm
  simp only [Lasers.withFar, z, ite_true]
  exact light_eq_zero (γ := γ) out h1 s

omit [Fintype ρ] [Fintype X] [Fintype Γ] [Fintype J] in
lemma virtual_apart_mirror (out : ∀ f, (level f).block ≠ 0) : ((ℓ.whole level M ω).mirrorLight.withFar (ℓ.wholeCounter γ level M ω out).mirror (fun s => ℓ.mirror.shape s / 2) 0 A.mirror.duration fun v => √(A.mirrorProfile v)).Apart (M.virtual (atomLevel r x γ level)) :=
  virtual_apart (F := ℓ.mirror) (φ₁ := A.χ) (φ₂ := 0) (T := A.mirror.duration) (s₀ := 0) (T' := A.mirror.duration) (s₀' := 0) (D := ℓ.mirror.D) (h := fun v => √(A.mirrorProfile v)) (h' := fun v => √(A.mirrorProfile v)) (photon := ℓ.photon) (E := A.rungEnergy r) (Q := ℓ.around) (ω := ω) (A := A) out

omit [Fintype ρ] [Fintype X] [Fintype Γ] [Fintype J] in
lemma virtual_apart_split (out : ∀ f, (level f).block ≠ 0) (φ : ℝ) :
    (((ℓ.whole level M ω).splitLight φ).withFar ((ℓ.wholeCounter γ level M ω out).split φ) (fun s => ℓ.split.shape s / 2) (A.mirror.duration + A.delay) A.split.duration fun v => √(A.splitProfile v)).Apart (M.virtual (atomLevel r x γ level)) :=
  virtual_apart (F := ℓ.split) (φ₁ := φ + A.freq * A.delay) (φ₂ := 0) (T := A.split.duration) (s₀ := A.mirror.duration + A.delay) (T' := A.split.duration) (s₀' := A.mirror.duration + A.delay) (D := ℓ.mirror.D) (h := fun v => √(A.splitProfile v)) (h' := fun v => √(A.splitProfile v))
    (photon := ℓ.photon) (E := A.rungEnergy r) (Q := ℓ.around' φ) (ω := ω) (A := A) out

variable (γ) in
/-- **The lasers of an atom with the whole electric dipole coupling**: to the field of the beams, and during the times `[0, σ]` and `[ρ₀, ρ']` to the modes of the field. -/
noncomputable def dipoleLasers (out : ∀ f, (level f).block ≠ 0) (c : (ℓ.whole level M ω).Beams D₁ B w w' V β Y gM gS) (σ ρ₀ ρ' : ℝ) : AtomLasers A (ρ ⊕ (Dressed X Γ K N ⊕ J)) Unit (max 1 B) :=
  ((ℓ.wholeCounter γ level M ω out).lasers c).always (M.virtual (atomLevel r x γ level)) σ ρ₀ ρ' (le_max_left _ _) (virtual_apart_mirror out) (virtual_apart_split out)

variable {photon : Space3} (e : ℓ.InField M γ photon)

/-- **The coupling to the electric field of the beams and of the modes** between the levels `a` and `b`. `y` is the strength of the beams. -/
noncomputable def _root_.PhyslibColdAtoms.Scattering.FieldModes.wholeRate (M : FieldModes K) (F : LightFields) (φ₁ φ₂ : ℝ) (y : ℂ) (a b : Level K N) : ℂ := (F.dip φ₁ φ₂ b a + conj (F.dip φ₁ φ₂ a b)) * y + (M.shake b a + conj (M.shake a b))

omit [Fintype ρ] [Fintype X] [Fintype Γ] [Fintype J] in
lemma wholeRate_eq (F : LightFields) (φ₁ φ₂ : ℝ) (y : ℂ) {ι : Type*} (L : ι → Level K N) (i j : ι) : M.wholeRate F φ₁ φ₂ y (L i) (L j) = M.dipoleRate F φ₁ φ₂ y (L i) (L j) + M.virtual L i j := by
  rw [FieldModes.wholeRate, FieldModes.dipoleRate, FieldModes.virtual, M.shake_eq, M.shake_eq, map_add]; ring

include e

/-- **During the mirror pulse the atom has the whole electric dipole coupling.** -/
theorem InField.dipole_mirror (out : ∀ f, (level f).block ≠ 0) (c : (ℓ.whole level M ω).Beams D₁ B w w' V β Y gM gS) {σ ρ₀ ρ' : ℝ} (i j : Fin 2 ⊕ (ρ ⊕ (Dressed X Γ K N ⊕ J))) {s : ℝ} (hs : s ∈ Ico 0 σ) (v : Space3) :
    ((dipoleLasers γ out c σ ρ₀ ρ').mirror ()).strength i j s * ((dipoleLasers γ out c σ ρ₀ ρ').mirror ()).profile i j v =
      M.wholeRate ℓ.mirror A.χ 0 (((if s ∈ Ico 0 (0 + A.mirror.duration) then ℓ.mirror.shape (s - 0) / 2 else 0 : ℝ) : ℂ) * ((√(A.mirrorProfile v) : ℝ) : ℂ)) (atomLevel r x γ level i) (atomLevel r x γ level j) := by
  rw [wholeRate_eq, ← e.whole_mirror out c]
  refine (Lasers.Apart.apply (L := ((ℓ.wholeCounter γ level M ω out).lasers c).mirror ()) (p := fun _ => 1) (s₀ := 0) (T := σ) (h := fun _ => 1) (virtual_apart_mirror out) i j s v).trans ?_
  rw [ite_eq_left (by rwa [zero_add])]
  simp

/-- **The same during the splitting pulse.** -/
theorem InField.dipole_split (out : ∀ f, (level f).block ≠ 0) (c : (ℓ.whole level M ω).Beams D₁ B w w' V β Y gM gS) {σ ρ₀ ρ' : ℝ} (φ : ℝ) (i j : Fin 2 ⊕ (ρ ⊕ (Dressed X Γ K N ⊕ J))) {s : ℝ} (hs : s ∈ Ico ρ₀ ρ') (v : Space3) :
    ((dipoleLasers γ out c σ ρ₀ ρ').split () φ).strength i j s * ((dipoleLasers γ out c σ ρ₀ ρ').split () φ).profile i j v =
      M.wholeRate ℓ.split (φ + A.freq * A.delay) 0 (((if s ∈ Ico (A.mirror.duration + A.delay) (A.mirror.duration + A.delay + A.split.duration) then ℓ.split.shape (s - (A.mirror.duration + A.delay)) / 2 else 0 : ℝ) : ℂ) * ((√(A.splitProfile v) : ℝ) : ℂ))
        (atomLevel r x γ level i) (atomLevel r x γ level j) := by
  rw [wholeRate_eq, ← e.whole_split out c]
  refine (Lasers.Apart.apply (L := ((ℓ.wholeCounter γ level M ω out).lasers c).split () φ) (p := fun _ => 1) (s₀ := ρ₀) (T := ρ' - ρ₀) (h := fun _ => 1) (virtual_apart_split out φ) i j s v).trans ?_
  rw [ite_eq_left (by rwa [add_sub_cancel])]
  simp

/-! ## B. High frequencies -/

omit e in
/-- **The same frequency is high enough for all light within `q`** that comes in the fields `F` and `F'`: from there on the virtual photons do as little as we like. -/
theorem exists_frequency_dipole_all (F F' : LightFields) {R z : ℝ} (q : ℝ) (hR : ∀ κ ∈ D₁, ‖κ‖ ≤ R) (level : J → Level K N) (out : ∀ f, (level f).block ≠ 0) (hz : 0 < z) (σ ρ₀ ρ' : ℝ) :
    ∃ ω₀ : ℝ, ∀ {M : FieldModes K} {photon : Space3} {ℓ : LightAtom A r (dressedRung (Γ := Γ) (K := K) (N := N) x)}, ℓ.InField M γ photon → ℓ.mirror = F → ℓ.split = F' → M.Within photon q → ∀ (c : ℓ.Beams D₁ B w w' V β Y gM gS),
      ∀ ω ≥ ω₀, ∃ a v G : ℝ, ((ℓ.wholeCounter γ level M ω out).lasers (c.whole level ω)).Shaken (M.virtual (atomLevel r x γ level)) D₁ a v G ∧ 2 * farOff a v 0 G σ + 4 * farOff a v 0 G (ρ' - ρ₀) ≤ z := by
  obtain ⟨Q, eQ⟩ : ∃ Q, Q = |q| * √(N + 1) := ⟨_, rfl⟩
  have Q0 : 0 ≤ Q := by rw [eQ]; positivity
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (F.continuous_shape.continuousOn (s := Icc 0 A.mirror.duration))
  obtain ⟨C', hC'⟩ := isCompact_Icc.exists_bound_of_continuousOn (F'.continuous_shape.continuousOn (s := Icc 0 A.split.duration))
  have root : ∀ {g : ℝ}, g ≤ B → |√g| ≤ √B := fun {g} hg => by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt hg
  have w0 := add_nonneg F.w₁_nonneg F.w₂_nonneg
  have w0' := add_nonneg F'.w₁_nonneg F'.w₂_nonneg
  obtain ⟨q', hq⟩ : ∃ q', q' = 2 * (F.w₁ + F.w₂) * (|C| * √B) + 2 * (F'.w₁ + F'.w₂) * (|C'| * √B) + 2 * Q := ⟨_, rfl⟩
  have p1 : 0 ≤ 2 * (F.w₁ + F.w₂) * (|C| * √B) := by positivity
  have p2 : 0 ≤ 2 * (F'.w₁ + F'.w₂) * (|C'| * √B) := by positivity
  have q0 : 0 ≤ q' := by rw [hq]; positivity
  -- a bound on all energies, without the frequency of the light
  obtain ⟨k₀, hk₀⟩ := FieldModes.exists_energy_le A F.D R q (atomLevel r x γ level)
  obtain ⟨a, ha⟩ : ∃ a, a = (Fintype.card (Fin 2 ⊕ (ρ ⊕ (Dressed X Γ K N ⊕ J))) : ℝ) * q' := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = (Fintype.card (Fin 2 ⊕ (ρ ⊕ (Dressed X Γ K N ⊕ J))) : ℝ) * (2 * Q) := ⟨_, rfl⟩
  have a0 : 0 ≤ a := by rw [ha]; positivity
  have v0 : 0 ≤ v := by rw [hv]; positivity
  obtain ⟨n, hn⟩ : ∃ n, n = 2 * (2 * v + σ * ((2 * a + v) * v + 0)) + 4 * (2 * v + (ρ' - ρ₀) * ((2 * a + v) * v + 0)) := ⟨_, rfl⟩
  refine ⟨k₀ + (|n| / z + 1) / 2, fun {M photon ℓ} e hF hF' within c ω hω => ⟨a, v, 2 * ω - 2 * k₀, ?_, ?_⟩⟩
  · have hQ : ∀ n n' : Photons K N, ‖M.emit n' n‖ ≤ Q := fun n n' => (within.emit_le n' n).trans (by rw [eQ]; exact mul_le_mul_of_nonneg_right (le_abs_self q) (Real.sqrt_nonneg _))
    have hk : ∀ i, ∀ κ ∈ D₁, |M.levelEnergy A ℓ.photon ℓ.mirror.D 0 (atomLevel r x γ level i) κ| ≤ k₀ := fun i κ hκ => by
      have hp : ℓ.photon = photon := by obtain ⟨_, _, _, _, _, _, rfl⟩ := e; rfl
      rw [hp, hF]; exact hk₀ M photon within i κ (hR κ hκ)
    subst hF hF'
    -- the rates between any two states
    have rate : ∀ (F : LightFields) (φ₁ φ₂ : ℝ) {y : ℂ} {z : ℝ}, ‖y‖ ≤ z → ∀ a b : Level K N, ‖M.dipoleRate F φ₁ φ₂ y a b‖ ≤ 2 * (F.w₁ + F.w₂) * z + 2 * Q := fun F φ₁ φ₂ {y z} hy a b => by
      have w := add_nonneg F.w₁_nonneg F.w₂_nonneg
      have f : ∀ a b : Level K N, ‖M.fall a b‖ ≤ Q := fun a b => by
        unfold FieldModes.fall; split_ifs
        · exact hQ _ _
        · simpa using Q0
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]
        refine mul_le_mul ((norm_add_le _ _).trans ?_) hy (norm_nonneg _) (by positivity)
        rw [RCLike.norm_conj]
        linarith [norm_dip_le' F φ₁ φ₂ a b, norm_dip_le' F φ₁ φ₂ b a]
      · refine (norm_add_le _ _).trans ?_
        rw [RCLike.norm_conj]
        linarith [f a b, f b a]
    have G0 : 0 < 2 * ω - 2 * k₀ := by
      have : 0 ≤ |n| / z := by positivity
      linarith
    refine ⟨v0, fun i => by rw [hv]; exact M.sum_virtual_le hQ i, a0, G0, fun κ hκ i j h => ?_, fun u s κ y => ?_, fun φ u s κ y => ?_⟩
    · change _ ≤ |allEnergies (A.rungEnergy r) (ℓ.whole level M ω).around.energy i κ - allEnergies (A.rungEnergy r) (ℓ.whole level M ω).around.energy j κ|
      rw [e.energy_eq, e.energy_eq]
      rcases M.virtual_ne_zero h with h | h
      · exact M.gap_of_block (M.rise_ne_zero h).2.2.1 (hk _ κ hκ) (hk _ κ hκ)
      · rw [abs_sub_comm]
        exact M.gap_of_block (M.rise_ne_zero h).2.2.1 (hk _ κ hκ) (hk _ κ hκ)
    · rw [ha]
      refine Lasers.norm_turnRate_le q0 (fun i j s v => ?_) u s κ y
      rw [e.whole_mirror out]
      refine (rate _ _ _ (FieldModes.norm_field_le (F := ℓ.mirror) (T := A.mirror.duration) (s₀ := 0) (h := fun v => √(A.mirrorProfile v)) (S := |C|) (H := √B) (fun s hs => (hC s hs).trans (le_abs_self C)) (abs_nonneg _) (fun v => root (c.mirror_le _)) s v) _ _).trans ?_
      rw [hq]; linarith
    · rw [ha]
      refine Lasers.norm_turnRate_le q0 (fun i j s v => ?_) u s κ y
      rw [e.whole_split out]
      refine (rate _ _ _ (FieldModes.norm_field_le (F := ℓ.split) (T := A.split.duration) (s₀ := A.mirror.duration + A.delay) (h := fun v => √(A.splitProfile v)) (S := |C'|) (H := √B) (fun s hs => (hC' s hs).trans (le_abs_self C')) (abs_nonneg _) (fun v => root (c.split_le _)) s v) _ _).trans ?_
      rw [hq]; linarith
  · have G1 : |n| / z + 1 ≤ 2 * ω - 2 * k₀ := by linarith
    have G0 : 0 < 2 * ω - 2 * k₀ := lt_of_lt_of_le (by positivity) G1
    have e1 : 2 * farOff a v 0 (2 * ω - 2 * k₀) σ + 4 * farOff a v 0 (2 * ω - 2 * k₀) (ρ' - ρ₀) = n / (2 * ω - 2 * k₀) := by
      rw [farOff, farOff, hn]; ring
    rw [e1]
    refine (div_le_iff₀ G0).2 ((le_abs_self n).trans ?_)
    have h2 : |n| = z * (|n| / z) := by field_simp
    rw [h2]
    exact mul_le_mul_of_nonneg_left (by linarith) hz.le

/-- **For light with a high enough frequency the virtual photons do as little as we like.** `z` bounds what they add to the errors of the pulses, for any times `σ`, `ρ₀` and `ρ'` that are fixed before. -/
theorem InField.exists_frequency_dipole {R z : ℝ} (c : ℓ.Beams D₁ B w w' V β Y gM gS) (hR : ∀ κ ∈ D₁, ‖κ‖ ≤ R) (level : J → Level K N) (out : ∀ f, (level f).block ≠ 0) (hz : 0 < z) (σ ρ₀ ρ' : ℝ) :
    ∃ ω₀ : ℝ, ∀ ω ≥ ω₀, ∃ a v G : ℝ, ((ℓ.wholeCounter γ level M ω out).lasers (c.whole level ω)).Shaken (M.virtual (atomLevel r x γ level)) D₁ a v G ∧ 2 * farOff a v 0 G σ + 4 * farOff a v 0 G (ρ' - ρ₀) ≤ z := by
  obtain ⟨q, hq⟩ := M.exists_within photon
  obtain ⟨ω₀, h⟩ := exists_frequency_dipole_all (A := A) (r := r) (x := x) (γ := γ) ℓ.mirror ℓ.split q hR level out hz σ ρ₀ ρ'
  exact ⟨ω₀, h e rfl rfl hq c⟩

end Levels

namespace Counter

variable {A₁ A₂ : FlyingAtom} {ρ₁ ρ₂ ε₁ ε₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [Fintype ε₁] [Fintype ε₂] [DecidableEq ρ₁] [DecidableEq ρ₂] [DecidableEq ε₁] [DecidableEq ε₂] {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {m₁ : ε₁ → Option ℤ} {m₂ : ε₂ → Option ℤ}
  {ℓ₁ : LightAtom A₁ r₁ m₁} {ℓ₂ : LightAtom A₂ r₂ m₂} {x₁ : ℓ₁.Counter} {x₂ : ℓ₂.Counter} {D₁ D₂ : Set Space3} {B w₁ w₁' V₁ β₁ Y₁ gM₁ gS₁ a₁ G₁ w₂ w₂' V₂ β₂ Y₂ gM₂ gS₂ a₂ G₂ b₁ v₁ G₁' b₂ v₂ G₂' σ ρ₀ ρ' : ℝ}

/-- How far the whole light and further couplings are off, for one atom. -/
noncomputable def wholeOff {A : FlyingAtom} {ρ ε : Type} {r : ρ → ℤ} {m : ε → Option ℤ} (ℓ : LightAtom A r m) (w w' V β Y a G b v G' σ T : ℝ) : ℝ := off ℓ w w' V β Y a G + (2 * farOff b v 0 G' σ + 4 * farOff b v 0 G' T)

omit [DecidableEq ρ₁] [DecidableEq ε₁] in
lemma wholeOff_nonneg (c₁ : ℓ₁.Careful D₁ B w₁ w₁' V₁ β₁ Y₁ gM₁ gS₁) (f₁ : x₁.Fast D₁ a₁ G₁) {B' : ℝ} {k : AtomLasers A₁ (ρ₁ ⊕ ε₁) Unit B'} {F : Fin 2 ⊕ (ρ₁ ⊕ ε₁) → Fin 2 ⊕ (ρ₁ ⊕ ε₁) → ℂ} (S₁ : k.Shaken F D₁ b₁ v₁ G₁') (hσ : 0 ≤ σ) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ wholeOff ℓ₁ w₁ w₁' V₁ β₁ Y₁ a₁ G₁ b₁ v₁ G₁' σ T := by
  have := off_nonneg c₁ f₁
  have := PhyslibColdAtoms.Scattering.farOff_nonneg S₁.a_nonneg S₁.v_nonneg le_rfl S₁.G_pos hσ
  have := PhyslibColdAtoms.Scattering.farOff_nonneg S₁.a_nonneg S₁.v_nonneg le_rfl S₁.G_pos hT
  unfold wholeOff; positivity

/-- **The whole light with further couplings is near ideal** for a pair of atoms. -/
theorem near_always (c₁ : ℓ₁.Careful D₁ B w₁ w₁' V₁ β₁ Y₁ gM₁ gS₁) (c₂ : ℓ₂.Careful D₂ B w₂ w₂' V₂ β₂ Y₂ gM₂ gS₂) (f₁ : x₁.Fast D₁ a₁ G₁) (f₂ : x₂.Fast D₂ a₂ G₂) (I : InTime A₁ A₂ B σ ρ₀ ρ') {F₁ : Fin 2 ⊕ (ρ₁ ⊕ ε₁) → Fin 2 ⊕ (ρ₁ ⊕ ε₁) → ℂ}
    {F₂ : Fin 2 ⊕ (ρ₂ ⊕ ε₂) → Fin 2 ⊕ (ρ₂ ⊕ ε₂) → ℂ} (i₁ : ((x₁.lasers c₁.toBeams).mirror ()).Apart F₁) (i₁' : ∀ φ, ((x₁.lasers c₁.toBeams).split () φ).Apart F₁) (i₂ : ((x₂.lasers c₂.toBeams).mirror ()).Apart F₂) (i₂' : ∀ φ, ((x₂.lasers c₂.toBeams).split () φ).Apart F₂)
    (S₁ : (x₁.lasers c₁.toBeams).Shaken F₁ D₁ b₁ v₁ G₁') (S₂ : (x₂.lasers c₂.toBeams).Shaken F₂ D₂ b₂ v₂ G₂') {D : Set (Both Space3 Space3)} (hD : ∀ κ ∈ D, κ.fst ∈ D₁ ∧ κ.snd ∈ D₂) :
    ((x₁.lasers c₁.toBeams).always F₁ σ ρ₀ ρ' (le_max_left _ _) i₁ i₁').Near ((x₂.lasers c₂.toBeams).always F₂ σ ρ₀ ρ' (le_max_left _ _) i₂ i₂') D σ ρ₀ ρ'
      (wholeOff ℓ₁ w₁ w₁' V₁ β₁ Y₁ a₁ G₁ b₁ v₁ G₁' σ (ρ' - ρ₀) + wholeOff ℓ₂ w₂ w₂' V₂ β₂ Y₂ a₂ G₂ b₂ v₂ G₂' σ (ρ' - ρ₀)) := by
  have I' : InTime A₁ A₂ (max 1 B) σ ρ₀ ρ' := ⟨I.ne₁, I.ne₂, fun κ => ⟨(I.beam κ).1.trans (le_max_right _ _), (I.beam κ).2.1.trans (le_max_right _ _), (I.beam κ).2.2.1.trans (le_max_right _ _), (I.beam κ).2.2.2.trans (le_max_right _ _)⟩,
    I.mirror₁, I.mirror₂, I.before₁, I.before₂, I.after₁, I.after₂⟩
  have hσ : 0 ≤ σ := A₁.mirror.duration_nonneg.trans I.mirror₁
  have hρ : ρ₀ ≤ ρ' := I.before₁.trans ((le_add_of_nonneg_right A₁.split.duration_nonneg).trans I.after₁)
  have p₁ := c₁.lightOff_nonneg A₁.mirror.duration_nonneg; have p₂ := c₂.lightOff_nonneg A₂.mirror.duration_nonneg
  have q₁ := c₁.lightOff_nonneg A₁.split.duration_nonneg; have q₂ := c₂.lightOff_nonneg A₂.split.duration_nonneg
  have s₁ := c₁.shift_nonneg; have s₂ := c₂.shift_nonneg
  have k₁ := farOff_nonneg c₁ f₁ A₁.mirror.duration_nonneg; have k₂ := farOff_nonneg c₂ f₂ A₂.mirror.duration_nonneg
  have j₁ := farOff_nonneg c₁ f₁ A₁.split.duration_nonneg; have j₂ := farOff_nonneg c₂ f₂ A₂.split.duration_nonneg
  have n₁ := PhyslibColdAtoms.Scattering.farOff_nonneg S₁.a_nonneg S₁.v_nonneg le_rfl S₁.G_pos hσ; have n₂ := PhyslibColdAtoms.Scattering.farOff_nonneg S₂.a_nonneg S₂.v_nonneg le_rfl S₂.G_pos hσ
  have o₁ := PhyslibColdAtoms.Scattering.farOff_nonneg S₁.a_nonneg S₁.v_nonneg le_rfl S₁.G_pos (sub_nonneg.2 hρ); have o₂ := PhyslibColdAtoms.Scattering.farOff_nonneg S₂.a_nonneg S₂.v_nonneg le_rfl S₂.G_pos (sub_nonneg.2 hρ)
  have e : wholeOff ℓ₁ w₁ w₁' V₁ β₁ Y₁ a₁ G₁ b₁ v₁ G₁' σ (ρ' - ρ₀) + wholeOff ℓ₂ w₂ w₂' V₂ β₂ Y₂ a₂ G₂ b₂ v₂ G₂' σ (ρ' - ρ₀) =
      2 * ((lightOff w₁ w₁' |ℓ₁.mirror.D| (V₁ + 5 * A₁.recoil + β₁) A₁.recoil A₁.mirror.duration + Y₁ + farOff (2 * w₁ + a₁) w₁ w₁' G₁ A₁.mirror.duration + farOff b₁ v₁ 0 G₁' σ) +
        (lightOff w₂ w₂' |ℓ₂.mirror.D| (V₂ + 5 * A₂.recoil + β₂) A₂.recoil A₂.mirror.duration + Y₂ + farOff (2 * w₂ + a₂) w₂ w₂' G₂ A₂.mirror.duration + farOff b₂ v₂ 0 G₂' σ)) +
      4 * ((lightOff w₁ w₁' |ℓ₁.mirror.D| (V₁ + 5 * A₁.recoil + β₁) A₁.recoil A₁.split.duration + Y₁ + farOff (2 * w₁ + a₁) w₁ w₁' G₁ A₁.split.duration + farOff b₁ v₁ 0 G₁' (ρ' - ρ₀)) +
        (lightOff w₂ w₂' |ℓ₂.mirror.D| (V₂ + 5 * A₂.recoil + β₂) A₂.recoil A₂.split.duration + Y₂ + farOff (2 * w₂ + a₂) w₂ w₂' G₂ A₂.split.duration + farOff b₂ v₂ 0 G₂' (ρ' - ρ₀))) := by
    rw [wholeOff, wholeOff, off, off, LightAtom.off, LightAtom.off]; ring
  rw [e]
  intro t ht φ₁ φ₂ x hx a₂ b₂ h start ε hε
  exact ((ideal c₁ f₁ I.mirror₁ I.before₁ I.after₁).always (hB := le_max_left _ _) (hM := i₁) (hS := i₁') hσ hρ S₁).near ((ideal c₂ f₂ I.mirror₂ I.before₂ I.after₂).always (hB := le_max_left _ _) (hM := i₂) (hS := i₂') hσ hρ S₂) (by positivity) (by positivity) I' hD ht hx h start hε

end Counter

end LightAtom

/-! ## C. Two atoms that collide -/

namespace SixTail

variable {L : LongTail} {D R κ₀ : ℝ} (H : SixTail L D R κ₀)
include H

/-- **Two Gaussian atoms reach `S > 2√2 - δ - ε - C' g/l` without the rotating-wave approximation.** The atoms are those of `whole_light_trials_two_gaussian_chsh_square` with further couplings `F₁` and `F₂` that act during the whole times `[0, σ]` and `[ρ₀, ρ']` around the two pulses. For the steps with virtual photons, `FieldModes.virtual`,
the lasers are then the whole electric dipole coupling to the beams and to the modes of the field. -/
theorem dipole_trials_two_gaussian_chsh_square (h0 : L.outerSin 0 ≠ 0) (ha : L.scatteringLength ≠ 0) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 5) :
    ∃ ε₀ > (0 : ℝ), ∃ k₀ > (0 : ℝ), ∀ k ∈ Ioo 0 k₀, ∀ (M : TwoMasses) {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (q₁ q₂ x₁ x₂ : Space3) (n₀ n n' : Direction) {w : ℝ},
      0 < w → 2 * w < ‖k • (n' : Space3) - k • (n : Space3)‖ → M.μ₂ • q₁ - M.μ₁ • q₂ = k • (n₀ : Space3) → w < ‖k • (n : Space3) - k • (n₀ : Space3)‖ → w < ‖k • (n' : Space3) - k • (n₀ : Space3)‖ → (x₁ ≠ x₂ → w < k) →
      ∃ C' : ℝ, 0 ≤ C' ∧ ∃ D₀ > (0 : ℝ), ∃ l₀ > (0 : ℝ), ∀ {l : ℝ} (hl : 0 < l), l₀ < l → ∀ E : PulseErrors,
      E.cost (M.ħ * ‖k • (n' : Space3) - k • (n : Space3)‖ * w / M.total) ≤ ε₀ → E.mismatch ^ 2 ≤ ε₀ → ∀ (χ : ℝ) {r₀ : ℝ}, 0 < r₀ → ∀ T₁ T₂ : ℝ, |T₁ - T₂| < D₀ →
      ∃ η₀ > (0 : ℝ), ∀ η ∈ Ioo 0 η₀, ∃ α : ℝ, ∀ ε > (0 : ℝ), ∀ g ≥ (0 : ℝ), ∀ B : BraggBeams,
        (B.sequence M).Fits E χ (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) (Metric.ball (q₁ + q₂) w) r₀ →
        ∀ {ρ₁ ρ₂ ε₁ ε₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [Fintype ε₁] [Fintype ε₂] [DecidableEq ρ₁] [DecidableEq ρ₂] [DecidableEq ε₁] [DecidableEq ε₂] {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {m₁ : ε₁ → Option ℤ} {m₂ : ε₂ → Option ℤ}
          {ℓ₁ : LightAtom (B.flying₁ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₁) r₁ m₁} {ℓ₂ : LightAtom (B.flying₂ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₂) r₂ m₂}
          {y₁ : ℓ₁.Counter} {y₂ : ℓ₂.Counter} {C w₁ w₁' V₁ β₁ Y₁ gM₁ gS₁ a₁ G₁ w₂ w₂' V₂ β₂ Y₂ gM₂ gS₂ a₂ G₂ : ℝ}, ℓ₁.Even → ℓ₂.Even →
          y₁.Fast ((fun κ => κ.fst) '' bothIn (M.selected (Metric.ball (q₁ + q₂) w) (Metric.ball 0 η))) a₁ G₁ → y₂.Fast ((fun κ => κ.snd) '' bothIn (M.selected (Metric.ball (q₁ + q₂) w) (Metric.ball 0 η))) a₂ G₂ →
        ∀ (c₁ : ℓ₁.Beams ((fun κ => κ.fst) '' bothIn (M.selected (Metric.ball (q₁ + q₂) w) (Metric.ball 0 η))) C w₁ w₁' V₁ β₁ Y₁ gM₁ gS₁)
          (c₂ : ℓ₂.Beams ((fun κ => κ.snd) '' bothIn (M.selected (Metric.ball (q₁ + q₂) w) (Metric.ball 0 η))) C w₂ w₂' V₂ β₂ Y₂ gM₂ gS₂),
        ∀ {σ ρ₀ ρ' : ℝ}, B.lasers.mirror₁.duration ≤ σ → B.lasers.mirror₂.duration ≤ σ → ρ₀ ≤ B.lasers.mirror₁.duration + T₁ → ρ₀ ≤ B.lasers.mirror₂.duration + T₂ →
          B.lasers.mirror₁.duration + T₁ + B.lasers.split₁.duration ≤ ρ' → B.lasers.mirror₂.duration + T₂ + B.lasers.split₂.duration ≤ ρ' →
        ∀ {F₁ : Fin 2 ⊕ (ρ₁ ⊕ ε₁) → Fin 2 ⊕ (ρ₁ ⊕ ε₁) → ℂ} {F₂ : Fin 2 ⊕ (ρ₂ ⊕ ε₂) → Fin 2 ⊕ (ρ₂ ⊕ ε₂) → ℂ} (i₁ : ((y₁.lasers c₁).mirror ()).Apart F₁) (i₁' : ∀ φ, ((y₁.lasers c₁).split () φ).Apart F₁) (i₂ : ((y₂.lasers c₂).mirror ()).Apart F₂) (i₂' : ∀ φ, ((y₂.lasers c₂).split () φ).Apart F₂) {b₁ v₁ G₁' b₂ v₂ G₂' : ℝ},
          (y₁.lasers c₁).Shaken F₁ ((fun κ => κ.fst) '' bothIn (M.selected (Metric.ball (q₁ + q₂) w) (Metric.ball 0 η))) b₁ v₁ G₁' → (y₂.lasers c₂).Shaken F₂ ((fun κ => κ.snd) '' bothIn (M.selected (Metric.ball (q₁ + q₂) w) (Metric.ball 0 η))) b₂ v₂ G₂' →
          (LightAtom.Counter.wholeOff ℓ₁ w₁ w₁' V₁ β₁ Y₁ a₁ G₁ b₁ v₁ G₁' σ (ρ' - ρ₀) + LightAtom.Counter.wholeOff ℓ₂ w₂ w₂' V₂ β₂ Y₂ a₂ G₂ b₂ v₂ G₂' σ (ρ' - ρ₀)) ^ 2 ≤ δ / 60 →
        ∀ {t : ℕ → ℝ}, Tendsto t atTop atTop → ∀ {Φ : ℕ → Space3 → Space3 → ℂ}, (∀ m, IsWaveOfPair M (t m) (fun P => LongTail.flight H.core_lt H.tail_le M.c_pos (t m)
            (((isPairWave_twoAtomsAt (mul_pos hl h₁) (mul_pos hl h₂) M.μ_add q₁ q₂ x₁ x₂).memLp P).toLp (twoAtomsAt (l * s₁) (l * s₂) M.μ₁ M.μ₂ q₁ q₂ x₁ x₂ P))) (Φ m)) →
        ∀ {χ' : ℕ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)}, (∀ m i, χ' m i =ᵐ[volume] fun κ =>
            ph (t m * (![0, (B.flying₁ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₁).freq] i.1 +
              ![0, (B.flying₂ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₂).freq] i.2)) *
            nearSelected (k • (n : Space3)) (k • (n' : Space3)) (cell M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) i) (Φ m) i κ) →
        ∀ (W : PairForce (Fin 2 ⊕ (ρ₁ ⊕ ε₁)) (Fin 2 ⊕ (ρ₂ ⊕ ε₂))) (d₁ : ρ₁ ⊕ ε₁ → ℤ) (d₂ : ρ₂ ⊕ ε₂ → ℤ) {a c b : ℝ → ℝ → ℕ → ℝ → (Fin 2 ⊕ (ρ₁ ⊕ ε₁)) × (Fin 2 ⊕ (ρ₂ ⊕ ε₂)) → Packet (Both Space3 Space3)},
          (∀ φ₁ φ₂ m, ((y₁.lasers c₁).always F₁ σ ρ₀ ρ' (le_max_left _ _) i₁ i₁').ForcedFlight ((y₂.lasers c₂).always F₂ σ ρ₀ ρ' (le_max_left _ _) i₂ i₂') W () () (t m) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ m) (c φ₁ φ₂ m) (b φ₁ φ₂ m)) → (∀ φ₁ φ₂ m, a φ₁ φ₂ m 0 = extend (χ' m)) →
        ∀ᶠ m in atTop, ∀ ρ : Measure ℕ, meanPairs ρ ≠ 0 → meanPairs ρ ≠ ⊤ → meanOthers ρ ≤ ENNReal.ofReal g * meanPairs ρ → ∀ e₁ e₂ : ℝ≥0∞, e₁ ≠ 0 → e₁ ≠ ⊤ → e₂ ≠ 0 → e₂ ≠ ⊤ →
          2 * √2 - δ - ε - C' * g / l <
            trialS (Measure.dirac ()) ρ e₁ e₂ (fun φ₁ φ₂ _ => pairLaw d₁ d₂ (b φ₁ φ₂ m ρ')) (rungSet (M.selected (Metric.ball (q₁ + q₂) w) (Metric.ball 0 η)))
            α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) := by
  obtain ⟨ε₀, hε₀, k₀, hk₀, hmain⟩ := H.near_trials_two_gaussian_chsh_square h0 ha hδ hδ'
  refine ⟨ε₀, hε₀, k₀, hk₀, fun k hk M s₁ s₂ h₁ h₂ q₁ q₂ x₁ x₂ n₀ n n' w hw hw2 hq hn hn' hwk => ?_⟩
  have hnn : n ≠ n' := fun h => by rw [h, sub_self, norm_zero] at hw2; linarith
  have hp : k • (n : Space3) ≠ k • (n' : Space3) := fun h => hnn (Subtype.ext (smul_right_injective Space3 hk.1.ne' h))
  obtain ⟨C', C0, D₀, hD₀, l₀, hl₀, h3⟩ := hmain k hk M h₁ h₂ q₁ q₂ x₁ x₂ n₀ n n' hw hw2 hq hn hn' hwk
  refine ⟨C', C0, D₀, hD₀, l₀, hl₀, fun {l} hl hlt E hE hE' χ r₀ hr₀ T₁ T₂ hT => ?_⟩
  obtain ⟨η₀, hη₀, h4⟩ := h3 hl hlt E hE hE' χ hr₀ T₁ T₂ hT
  refine ⟨min η₀ ((‖k • (n' : Space3) - k • (n : Space3)‖ - 2 * w) / 2), lt_min hη₀ (by linarith), fun η hη => ?_⟩
  obtain ⟨α, h5⟩ := h4 η ⟨hη.1, hη.2.trans_le (min_le_left _ _)⟩
  have hη2 : 2 * (w + η) ≤ ‖k • (n' : Space3) - k • (n : Space3)‖ := by have := hη.2.trans_le (min_le_right _ _); linarith
  refine ⟨α, fun ε hε g g0 B hB ρ₁ ρ₂ ε₁ ε₂ _ _ _ _ _ _ _ _ r₁ r₂ m₁ m₂ ℓ₁ ℓ₂ y₁ y₂ C w₁ w₁' V₁ β₁ Y₁ gM₁ gS₁ a₁ G₁ w₂ w₂' V₂ β₂ Y₂ gM₂ gS₂ a₂ G₂ e₁ e₂ f₁ f₂ c₁ c₂ σ ρ₀ ρ' g₁ g₂ j₁ j₂ g₃ g₄ F₁ F₂ i₁ i₁' i₂ i₂' b₁ v₁ G₁' b₂ v₂ G₂' S₁ S₂ off t ht Φ hΦ χ' start W d₁ d₂ a c b fly begins => ?_⟩
  have beam := fun κ => (⟨c₁.mirror_le κ, c₁.split_le κ, c₂.mirror_le κ, c₂.split_le κ⟩ : _ ∧ _ ∧ _ ∧ _)
  obtain ⟨u₁, u₂⟩ := careful_of_beams hp hη2 c₁ c₂
  have hσ : 0 ≤ σ := B.lasers.mirror₁.duration_nonneg.trans g₁
  have hρ : ρ₀ ≤ ρ' := j₁.trans ((le_add_of_nonneg_right B.lasers.split₁.duration_nonneg).trans g₃)
  exact h5 ε hε g g0 B hB (AtomLasers.uniform_always (LightAtom.Counter.uniform c₁ e₁)) (AtomLasers.uniform_always (LightAtom.Counter.uniform c₂ e₂)) (FlyingAtom.c_pos _) ℓ₁.kinetic₁_energies ℓ₂.kinetic₁_energies beam g₁ g₂ j₁ j₂ g₃ g₄
    (add_nonneg (LightAtom.Counter.wholeOff_nonneg u₁ f₁ S₁ hσ (sub_nonneg.2 hρ)) (LightAtom.Counter.wholeOff_nonneg u₂ f₂ S₂ hσ (sub_nonneg.2 hρ))) off
    (LightAtom.Counter.near_always u₁ u₂ f₁ f₂ ⟨hp, fun h => hp (neg_injective h), beam, g₁, g₂, j₁, j₂, g₃, g₄⟩ i₁ i₁' i₂ i₂' S₁ S₂ fun κ hκ => ⟨⟨κ, hκ, rfl⟩, κ, hκ, rfl⟩) ht hΦ start W d₁ d₂ fly begins

end SixTail

/-! ## D. Such light exists -/

/-- **Light that is good enough without any rotating-wave approximation exists**, for any `ε > 0`. The first part is that of `exists_light_beams`. The atoms may have any finite number of further levels. Then from some frequency on the light is off by at most `ε` with its whole electric field and with all virtual
photons in the modes `M₁` and `M₂`: `LightAtom.InField.dipole_mirror` and `LightAtom.InField.dipole_split` give the lasers of these atoms. The times `σ`, `ρ₀` and `ρ'` may be as long as we like. -/
theorem exists_dipole_beams {ε : ℝ} (hε : 0 < ε) : ∃ θ₀ > (0 : ℝ), ∀ (M : TwoMasses) (P₀ : Space3) {p p' : Space3} {w : ℝ}, p ≠ p' → 0 < w → w ≤ θ₀ * ‖p' - p‖ →
    ∃ E : PulseErrors, E.cost (M.ħ * ‖p' - p‖ * w / M.total) ≤ ε ∧ E.mismatch ^ 2 ≤ ε ∧
      ∀ {r₀ : ℝ}, 0 < r₀ → ∀ (η : ℝ) (photon₁ photon₂ : Space3) (red₁ red₂ : Bool) {K₁ K₂ : Type} [Fintype K₁] [Fintype K₂] [DecidableEq K₁] [DecidableEq K₂] (M₁ : FieldModes K₁) (M₂ : FieldModes K₂), ∃ B : BraggBeams, B.IsGaussian M P₀ p p' ∧ B.Uniform ∧ (B.sequence M).Fits E 0 P₀ p p' (Metric.ball P₀ w) r₀ ∧
        ∀ (T₁ T₂ σ ρ₀ ρ' : ℝ) {ρ₁ ρ₂ X₁ X₂ Γ₁ Γ₂ J₁ J₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [Fintype X₁] [Fintype X₂] [Fintype Γ₁] [Fintype Γ₂] [Fintype J₁] [Fintype J₂] {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {x₁ : X₁ → ℤ} {x₂ : X₂ → ℤ} {γ₁ : Γ₁ → ℤ} {γ₂ : Γ₂ → ℤ} (N₁ N₂ : ℕ)
          (level₁ : J₁ → Level K₁ N₁) (level₂ : J₂ → Level K₂ N₂) (out₁ : ∀ f, (level₁ f).block ≠ 0) (out₂ : ∀ f, (level₂ f).block ≠ 0),
          Rungs r₁ (fun b => some (x₁ b)) → Rungs r₂ (fun b => some (x₂ b)) → Function.Injective γ₁ → Function.Injective γ₂ → Function.Injective level₁ → Function.Injective level₂ →
          ∃ (ℓ₁ : LightAtom (B.flying₁ M P₀ p p' T₁) r₁ (dressedRung (Γ := Γ₁) (K := K₁) (N := N₁) x₁)) (ℓ₂ : LightAtom (B.flying₂ M P₀ p p' T₂) r₂ (dressedRung (Γ := Γ₂) (K := K₂) (N := N₂) x₂)) (w₁ V₁ Y w₂ V₂ ω₀ : ℝ),
            ℓ₁.InField M₁ γ₁ photon₁ ∧ ℓ₂.InField M₂ γ₂ photon₂ ∧ (ℓ₁.mirror.D < 0 ↔ red₁ = true) ∧ (ℓ₂.mirror.D < 0 ↔ red₂ = true) ∧ ∀ ω₁ ≥ ω₀, ∀ ω₂ ≥ ω₀, (ℓ₁.whole level₁ M₁ ω₁).Even ∧ (ℓ₂.whole level₂ M₂ ω₂).Even ∧
              ∃ (c₁ : (ℓ₁.whole level₁ M₁ ω₁).Beams ((fun κ => κ.fst) '' bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) 1 w₁ 0 V₁ M₁.rate Y 1 1)
                (c₂ : (ℓ₂.whole level₂ M₂ ω₂).Beams ((fun κ => κ.snd) '' bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) 1 w₂ 0 V₂ M₂.rate Y 1 1) (a₁ G₁ a₂ G₂ b₁ v₁ G₁' b₂ v₂ G₂' : ℝ),
                (ℓ₁.wholeCounter γ₁ level₁ M₁ ω₁ out₁).Fast ((fun κ => κ.fst) '' bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) a₁ G₁ ∧
                (ℓ₂.wholeCounter γ₂ level₂ M₂ ω₂ out₂).Fast ((fun κ => κ.snd) '' bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) a₂ G₂ ∧
                ((ℓ₁.wholeCounter γ₁ level₁ M₁ ω₁ out₁).lasers c₁).Shaken (M₁.virtual (LightAtom.atomLevel r₁ x₁ γ₁ level₁)) ((fun κ => κ.fst) '' bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) b₁ v₁ G₁' ∧
                ((ℓ₂.wholeCounter γ₂ level₂ M₂ ω₂ out₂).lasers c₂).Shaken (M₂.virtual (LightAtom.atomLevel r₂ x₂ γ₂ level₂)) ((fun κ => κ.snd) '' bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) b₂ v₂ G₂' ∧
                LightAtom.Counter.wholeOff (ℓ₁.whole level₁ M₁ ω₁) w₁ 0 V₁ M₁.rate Y a₁ G₁ b₁ v₁ G₁' σ (ρ' - ρ₀) + LightAtom.Counter.wholeOff (ℓ₂.whole level₂ M₂ ω₂) w₂ 0 V₂ M₂.rate Y a₂ G₂ b₂ v₂ G₂' σ (ρ' - ρ₀) ≤ ε := by
  obtain ⟨θ₀, hθ, h⟩ := exists_light_beams (ε := ε / 2) (by positivity)
  refine ⟨θ₀, hθ, fun M P₀ p p' w hp hw hwq => ?_⟩
  obtain ⟨E, cost, mis, h⟩ := h M P₀ hp hw hwq
  refine ⟨E, by linarith, by linarith, fun {r₀} hr₀ η photon₁ photon₂ red₁ red₂ K₁ K₂ _ _ _ _ M₁ M₂ => ?_⟩
  obtain ⟨B, gB, uB, fits, h⟩ := h hr₀ η photon₁ photon₂ red₁ red₂ M₁ M₂
  refine ⟨B, gB, uB, fits, fun T₁ T₂ σ ρ₀ ρ' ρ₁ ρ₂ X₁ X₂ Γ₁ Γ₂ J₁ J₂ _ _ _ _ _ _ _ _ r₁ r₂ x₁ x₂ γ₁ γ₂ N₁ N₂ level₁ level₂ out₁ out₂ R₁ R₂ inj₁ inj₂ il₁ il₂ => ?_⟩
  obtain ⟨ℓ₁, ℓ₂, w₁, V₁, Y, w₂, V₂, e₁, e₂, d₁, d₂, c₁, c₂, small⟩ := h T₁ T₂ N₁ N₂ R₁ R₂ inj₁ inj₂
  have ball₁ : ∀ κ ∈ (fun κ : Both Space3 Space3 => κ.fst) '' bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)), ‖κ‖ ≤ ‖P₀‖ + w + |η| := by rintro _ ⟨κ, hκ, rfl⟩; exact (M.norm_selected_le hκ).1
  have ball₂ : ∀ κ ∈ (fun κ : Both Space3 Space3 => κ.snd) '' bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)), ‖κ‖ ≤ ‖P₀‖ + w + |η| := by rintro _ ⟨κ, hκ, rfl⟩; exact (M.norm_selected_le hκ).2
  obtain ⟨o₁, k₁⟩ := e₁.exists_frequency (z := ε / 8) c₁ ball₁ inj₁ il₁ out₁ (by positivity)
  obtain ⟨o₂, k₂⟩ := e₂.exists_frequency (z := ε / 8) c₂ ball₂ inj₂ il₂ out₂ (by positivity)
  obtain ⟨u₁, n₁⟩ := e₁.exists_frequency_dipole (z := ε / 8) c₁ ball₁ level₁ out₁ (by positivity) σ ρ₀ ρ'
  obtain ⟨u₂, n₂⟩ := e₂.exists_frequency_dipole (z := ε / 8) c₂ ball₂ level₂ out₂ (by positivity) σ ρ₀ ρ'
  refine ⟨ℓ₁, ℓ₂, w₁, V₁, Y, w₂, V₂, max (max o₁ o₂) (max u₁ u₂), e₁, e₂, d₁, d₂, fun ω₁ h₁ ω₂ h₂ => ⟨(e₁.even ?_ ?_).whole level₁ ω₁, (e₂.even ?_ ?_).whole level₂ ω₂, c₁.whole level₁ ω₁, c₂.whole level₂ ω₂, ?_⟩⟩
  any_goals first | exact uB.mirror₁ | exact uB.split₁ | exact uB.mirror₂ | exact uB.split₂
  obtain ⟨a₁, G₁, f₁, s₁⟩ := k₁ ω₁ (((le_max_left _ _).trans (le_max_left _ _)).trans h₁)
  obtain ⟨a₂, G₂, f₂, s₂⟩ := k₂ ω₂ (((le_max_right _ _).trans (le_max_left _ _)).trans h₂)
  obtain ⟨b₁, v₁, G₁', S₁, t₁⟩ := n₁ ω₁ (((le_max_left _ _).trans (le_max_right _ _)).trans h₁)
  obtain ⟨b₂, v₂, G₂', S₂, t₂⟩ := n₂ ω₂ (((le_max_right _ _).trans (le_max_right _ _)).trans h₂)
  refine ⟨a₁, G₁, a₂, G₂, b₁, v₁, G₁', b₂, v₂, G₂', f₁, f₂, S₁, S₂, ?_⟩
  unfold LightAtom.Counter.wholeOff
  linarith

end PhyslibColdAtoms.Scattering
