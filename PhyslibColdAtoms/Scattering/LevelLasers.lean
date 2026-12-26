/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.WholeLight

/-!
# The lasers between any levels of an atom

## Overview

The steps near the resonance keep the block of a level, and so does the emission of photons into other modes. This file gives them for any finite number of levels. The levels in the block `0` are those of `LightField`.

## Key results

* `LightFields.dip_eq` : the electric field of the beams is the sum of the steps near the resonance, `LightFields.along`, and those far from it, `LightFields.against`.
* `FieldModes.levels` : the lasers for any levels, `FieldModes.levels_oneAtom`, `FieldModes.around_apply` : for those of `LightField` they are the lasers there.
* `FieldModes.norm_levels_le` : a bound that knows nothing of the frequency of the light.

## Hypotheses

A finite number of levels and of modes, and the emission near the resonance only.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate

variable {K : Type} [Fintype K] {N : ℕ}

/-! ## A. The steps that keep the block -/

/-- **The step near the resonance**: the atom goes up and takes up a photon. -/
noncomputable def LightFields.along (F : LightFields) (φ₁ φ₂ : ℝ) (a b : Level K N) : ℂ := if a.up then 0 else F.dip φ₁ φ₂ a b

section Steps

variable (F : LightFields) (φ₁ φ₂ : ℝ)

/-- **The field of the beams is both kinds of steps together.** -/
lemma LightFields.dip_eq (a b : Level K N) : F.dip φ₁ φ₂ a b = F.along φ₁ φ₂ a b + F.against φ₁ φ₂ a b := by
  unfold along against; split_ifs <;> simp

lemma along_ne_zero {a b : Level K N} (h : F.along φ₁ φ₂ a b ≠ 0) : a.up = false ∧ b.up = true ∧ b.block = a.block ∧ b.photons = a.photons := by
  unfold LightFields.along at h
  split_ifs at h with u
  · exact absurd rfl h
  · obtain ⟨h1, h2, h3⟩ := dip_ne_zero F φ₁ φ₂ h
    have u' : a.up = false := by simpa using u
    have ub : b.up = true := by rw [u'] at h1; simpa using h1
    have he : b.emitted = a.emitted := by unfold Level.emitted; rw [h2]
    simp only [Level.site₁, Level.site₂, u', ub, he, ite_true, Bool.false_eq_true, ite_false] at h3
    exact ⟨u', ub, by omega, h2.symm⟩

lemma norm_dip_le' (a b : Level K N) : ‖F.dip φ₁ φ₂ a b‖ ≤ F.w₁ + F.w₂ := by
  refine (norm_dip_le F φ₁ φ₂ a b).trans (add_le_add ?_ ?_) <;> split_ifs <;> first | exact le_rfl | exact F.w₁_nonneg | exact F.w₂_nonneg

lemma norm_along_le (a b : Level K N) : ‖F.along φ₁ φ₂ a b‖ ≤ F.w₁ + F.w₂ := by
  unfold LightFields.along
  split_ifs
  · rw [norm_zero]; exact add_nonneg F.w₁_nonneg F.w₂_nonneg
  · exact norm_dip_le' F φ₁ φ₂ a b

/-- On the rungs of a block these are the couplings of `LightBeams`. -/
lemma along_eq (b k n : ℤ) (p q : Photons K N) : F.along φ₁ φ₂ ⟨b, false, n, p⟩ ⟨b, true, k, q⟩ = if p = q then F.amp φ₁ φ₂ k n else 0 := by
  unfold LightFields.along LightFields.dip
  rw [ite_eq_right (by simp)]
  by_cases h : p = q
  · subst h
    have s1 : (⟨b, true, k, p⟩ : Level K N).site₁ = (⟨b, false, n, p⟩ : Level K N).site₁ + 1 ↔ n = k := by
      simp only [Level.site₁, Level.emitted, ite_true, Bool.false_eq_true, ite_false]; omega
    have s2 : (⟨b, true, k, p⟩ : Level K N).site₂ = (⟨b, false, n, p⟩ : Level K N).site₂ ↔ n = k := by simp only [Level.site₂]; omega
    have s3 : (⟨b, true, k, p⟩ : Level K N).site₁ = (⟨b, false, n, p⟩ : Level K N).site₁ ↔ n = k + 1 := by
      simp only [Level.site₁, Level.emitted, ite_true, Bool.false_eq_true, ite_false]; omega
    have s4 : (⟨b, true, k, p⟩ : Level K N).site₂ = (⟨b, false, n, p⟩ : Level K N).site₂ + 1 ↔ n = k + 1 := by simp only [Level.site₂]; omega
    rw [ite_eq_left (by simp), ite_eq_left rfl]
    simp only [s1, s2, s3, s4, and_self, LightFields.amp]
  · rw [ite_eq_right (by simp [h]), ite_eq_right h]

end Steps

variable [DecidableEq K]

namespace FieldModes

variable (M : FieldModes K)

/-- **The emission of a photon** takes the atom from the level `a` to the level `b`. The atom goes down, and the beams keep their photons. -/
noncomputable def fall (a b : Level K N) : ℂ := if a.up = true ∧ b.up = false ∧ b.block = a.block ∧ b.rung = a.rung then M.emit b.photons a.photons else 0

lemma fall_ne_zero {a b : Level K N} (h : M.fall a b ≠ 0) : a.up = true ∧ b.up = false ∧ b.block = a.block ∧ b.rung = a.rung ∧ b.photons ≠ a.photons := by
  unfold fall at h
  split_ifs at h with c
  · exact ⟨c.1, c.2.1, c.2.2.1, c.2.2.2, fun e => h (by rw [e, emit_self])⟩
  · exact absurd rfl h

/-- When it emits a photon the atom keeps the numbers of photons of the beams. -/
lemma site_of_fall {a b : Level K N} (h : M.fall a b ≠ 0) : b.site₁ = a.site₁ ∧ b.site₂ = a.site₂ := by
  obtain ⟨u, v, hb, hr, -⟩ := M.fall_ne_zero h
  have h' : M.emit b.photons a.photons ≠ 0 := by rwa [fall, ite_eq_left ⟨u, v, hb, hr⟩] at h
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h'
  have ad : Added k b.photons a.photons := by by_contra c; exact hk (ite_eq_right c)
  have e : b.emitted = a.emitted + 1 := by
    have s : ∑ j : K, (if j = k then (1 : ℤ) else 0) = 1 := by simp
    rw [Level.emitted, Level.emitted, ← s, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [ad j]; push_cast; rfl
  simp only [Level.site₁, Level.site₂, u, v, hb, hr, e, ite_true, Bool.false_eq_true, ite_false]
  exact ⟨by ring, trivial⟩

/-- **The rates between the levels** at one time and place, where the field of the beams has the strength `y`: the steps near the resonance and the emission of photons. -/
noncomputable def levelRate (F : LightFields) (φ₁ φ₂ : ℝ) (y : ℂ) (a b : Level K N) : ℂ := (F.along φ₁ φ₂ b a + conj (F.along φ₁ φ₂ a b)) * y + (M.fall b a + conj (M.fall a b))

variable {ι : Type*} (level : ι → Level K N)

/-- **The lasers for the levels `level`**: a pulse with the profile `h` of the fields, and the emission of photons. -/
noncomputable def levels (F : LightFields) (φ₁ φ₂ T s₀ : ℝ) (h : Space3 → ℝ) (A : FlyingAtom) (photon : Space3) (D ω : ℝ) : Lasers ι Space3 where
  energy i := M.levelEnergy A photon D ω (level i)
  strength i j s := (F.along φ₁ φ₂ (level j) (level i) + conj (F.along φ₁ φ₂ (level i) (level j))) * ((if s ∈ Ico s₀ (s₀ + T) then F.shape (s - s₀) / 2 else 0 : ℝ) : ℂ) + (M.fall (level j) (level i) + conj (M.fall (level i) (level j)))
  profile i j v := ((if (level i).photons = (level j).photons then h v else 1 : ℝ) : ℂ)

variable {level} {F : LightFields} {φ₁ φ₂ T s₀ : ℝ} {h : Space3 → ℝ} {A : FlyingAtom} {photon : Space3} {D ω : ℝ}

/-- The strength with the profile. -/
lemma levels_apply (i j : ι) (s : ℝ) (v : Space3) : (M.levels level F φ₁ φ₂ T s₀ h A photon D ω).strength i j s * (M.levels level F φ₁ φ₂ T s₀ h A photon D ω).profile i j v =
    M.levelRate F φ₁ φ₂ (((if s ∈ Ico s₀ (s₀ + T) then F.shape (s - s₀) / 2 else 0 : ℝ) : ℂ) * h v) (level i) (level j) := by
  unfold levels levelRate
  dsimp only
  by_cases c : (level i).photons = (level j).photons
  · have z1 : M.fall (level j) (level i) = 0 := by by_contra k; exact (M.fall_ne_zero k).2.2.2.2 c
    have z2 : M.fall (level i) (level j) = 0 := by by_contra k; exact (M.fall_ne_zero k).2.2.2.2 c.symm
    rw [z1, z2, ite_eq_left c]; simp only [map_zero, add_zero]; ring
  · have z1 : F.along φ₁ φ₂ (level j) (level i) = 0 := by by_contra k; exact c (along_ne_zero F φ₁ φ₂ k).2.2.2
    have z2 : F.along φ₁ φ₂ (level i) (level j) = 0 := by by_contra k; exact c (along_ne_zero F φ₁ φ₂ k).2.2.2.symm
    rw [z1, z2, ite_eq_right c]; simp

/-- **The lasers don't leave a block.** -/
lemma levels_eq_zero {i j : ι} (hb : (level i).block ≠ (level j).block) (s : ℝ) : (M.levels level F φ₁ φ₂ T s₀ h A photon D ω).strength i j s = 0 := by
  have z1 : F.along φ₁ φ₂ (level j) (level i) = 0 := by by_contra k; exact hb (along_ne_zero F φ₁ φ₂ k).2.2.1
  have z2 : F.along φ₁ φ₂ (level i) (level j) = 0 := by by_contra k; exact hb (along_ne_zero F φ₁ φ₂ k).2.2.1.symm
  have z3 : M.fall (level j) (level i) = 0 := by by_contra k; exact hb (M.fall_ne_zero k).2.2.1
  have z4 : M.fall (level i) (level j) = 0 := by by_contra k; exact hb (M.fall_ne_zero k).2.2.1.symm
  simp only [levels, z1, z2, z3, z4, map_zero, add_zero, zero_mul]

lemma levelRate_symm (y : ℂ) (hy : conj y = y) (a b : Level K N) : conj (M.levelRate F φ₁ φ₂ y a b) = M.levelRate F φ₁ φ₂ y b a := by
  simp only [levelRate, map_add, map_mul, Complex.conj_conj, hy]; ring

/-- A bound for all levels, phases, times and places. -/
lemma norm_levelRate_le {Q Y : ℝ} (hQ : ∀ n n' : Photons K N, ‖M.emit n' n‖ ≤ Q) {y : ℂ} (hy : ‖y‖ ≤ Y) (a b : Level K N) : ‖M.levelRate F φ₁ φ₂ y a b‖ ≤ 2 * (F.w₁ + F.w₂) * Y + 2 * Q := by
  have w := add_nonneg F.w₁_nonneg F.w₂_nonneg
  have Q0 : 0 ≤ Q := (norm_nonneg _).trans (hQ 0 0)
  have f : ∀ a b : Level K N, ‖M.fall a b‖ ≤ Q := fun a b => by
    unfold fall; split_ifs
    · exact hQ _ _
    · simpa using Q0
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    refine mul_le_mul ((norm_add_le _ _).trans ?_) hy (norm_nonneg _) (by positivity)
    rw [RCLike.norm_conj]
    linarith [norm_along_le F φ₁ φ₂ a b, norm_along_le F φ₁ φ₂ b a]
  · refine (norm_add_le _ _).trans ?_
    rw [RCLike.norm_conj]
    linarith [f a b, f b a]

/-- The field of the pulse is bounded. -/
lemma norm_field_le {S H : ℝ} (hS : ∀ s ∈ Icc 0 T, |F.shape s| ≤ S) (S0 : 0 ≤ S) (hh : ∀ v, |h v| ≤ H) (s : ℝ) (v : Space3) : ‖((if s ∈ Ico s₀ (s₀ + T) then F.shape (s - s₀) / 2 else 0 : ℝ) : ℂ) * h v‖ ≤ S * H := by
  rw [norm_mul, Complex.norm_real, Complex.norm_real]
  refine mul_le_mul ?_ (hh v) (norm_nonneg _) S0
  split_ifs with hs
  · have := hS (s - s₀) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [Real.norm_eq_abs, abs_div, abs_two]; linarith [abs_nonneg (F.shape (s - s₀))]
  · simpa using S0

/-- **These are proper lasers.** -/
lemma levels_oneAtom [Fintype ι] {B : ℝ} (hB : 1 ≤ B) (ch : Continuous h) (hh : ∀ v, |h v| ≤ B) : ∃ A₀, (M.levels level F φ₁ φ₂ T s₀ h A photon D ω).OneAtom A₀ B := by
  have B0 : 0 ≤ B := zero_le_one.trans hB
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (F.continuous_shape.continuousOn (s := Icc 0 T))
  obtain ⟨Q, hQ⟩ := Finite.exists_le fun n : Photons K N × Photons K N => ‖M.emit n.1 n.2‖
  have Q0 : 0 ≤ Q := (norm_nonneg _).trans (hQ (0, 0))
  have w := add_nonneg F.w₁_nonneg F.w₂_nonneg
  have st : ∀ i j s, ‖(M.levels level F φ₁ φ₂ T s₀ h A photon D ω).strength i j s‖ ≤ 2 * (F.w₁ + F.w₂) * |C| + 2 * Q := fun i j s => by
    have := M.norm_levelRate_le (F := F) (φ₁ := φ₁) (φ₂ := φ₂) (fun n n' => hQ (n', n)) (norm_field_le (F := F) (s₀ := s₀) (T := T) (h := fun _ => 1) (H := 1) (S := |C|) (fun s hs => (hC s hs).trans (le_abs_self C)) (abs_nonneg _) (fun _ => by simp) s (0 : Space3)) (level i) (level j)
    simpa [levels, levelRate] using this
  refine ⟨2 * (F.w₁ + F.w₂) * |C| + 2 * Q, ⟨⟨⟨fun i => ?_, fun i j => ?_, st, fun i j v => ?_⟩, by positivity, fun i j s v => ?_, ?_⟩, B0, fun i s => ?_⟩⟩
  · change Continuous fun κ => M.levelEnergy A photon D ω (level i) κ
    unfold levelEnergy; fun_prop
  · simp only [levels]; split_ifs <;> fun_prop
  · simp only [levels, Complex.norm_real]
    split_ifs
    · exact hh v
    · simpa using hB
  · rw [levels_apply, levels_apply]
    exact M.levelRate_symm _ (by rw [map_mul, Complex.conj_ofReal, Complex.conj_ofReal]) _ _
  · exact (Lasers.switched_cut (p := fun s => F.shape (s - s₀) / 2) ((F.continuous_shape.comp (by fun_prop)).div_const 2) s₀ (s₀ + T)).map
      (u := fun y : ℝ => fun i j => (F.along φ₁ φ₂ (level j) (level i) + conj (F.along φ₁ φ₂ (level i) (level j))) * (y : ℂ) + (M.fall (level j) (level i) + conj (M.fall (level i) (level j)))) (by fun_prop)
  · have z1 : F.along φ₁ φ₂ (level i) (level i) = 0 := by
      by_contra k
      obtain ⟨u, v, -⟩ := along_ne_zero F φ₁ φ₂ k
      rw [u] at v; exact absurd v (by simp)
    have z2 : M.fall (level i) (level i) = 0 := by by_contra k; exact (M.fall_ne_zero k).2.2.2.2 rfl
    simp only [levels, z1, z2, map_zero, add_zero, zero_mul]

lemma levels_uniform (uh : UniformContinuous h) (i j : ι) : UniformContinuous ((M.levels level F φ₁ φ₂ T s₀ h A photon D ω).profile i j) := by
  simp only [levels]
  split_ifs
  · exact Complex.isometry_ofReal.uniformContinuous.comp uh
  · exact uniformContinuous_const

omit [DecidableEq K] in
/-- In each level the atom has the kinetic energy of the same mass. -/
lemma kinetic₁_levelEnergy (a : Level K N) : FlyingAtom.Kinetic₁ A.c (M.levelEnergy A photon D ω a) := by
  obtain ⟨b, c, h⟩ := FlyingAtom.kinetic₁_shift A.c (A.p + (a.rung : ℝ) • (A.p' - A.p) + (if a.up then photon else 0) + M.recoiled photon a.photons + (2 * a.block : ℝ) • photon)
    (-(a.rung * A.freq) - (if a.up then D else 0) + M.photonEnergy D a.photons - 2 * a.block * ω)
  refine ⟨b, c, fun κ => Eq.trans ?_ (h κ)⟩
  simp only [levelEnergy, ← add_assoc]; ring

/-! ## B. The levels of the block `0` -/

omit [Fintype K] [DecidableEq K] in
/-- The levels of the states in `LightField`. -/
def _root_.PhyslibColdAtoms.Scattering.dressedLevel {X Γ : Type} (x : X → ℤ) (γ : Γ → ℤ) : Dressed X Γ K N → Level K N := Sum.elim (fun e => ⟨0, true, x e.1, e.2⟩) fun a => ⟨0, false, γ a.1, a.2.1⟩

variable {X Γ : Type} {x : X → ℤ} {γ : Γ → ℤ}

lemma levelRate_same (y : ℂ) {a b : Level K N} (h : a.up = b.up) : M.levelRate F φ₁ φ₂ y a b = 0 := by
  have a1 : F.along φ₁ φ₂ b a = 0 := by by_contra k; have := along_ne_zero F φ₁ φ₂ k; simp_all
  have a2 : F.along φ₁ φ₂ a b = 0 := by by_contra k; have := along_ne_zero F φ₁ φ₂ k; simp_all
  have a3 : M.fall a b = 0 := by by_contra k; have := M.fall_ne_zero k; simp_all
  have a4 : M.fall b a = 0 := by by_contra k; have := M.fall_ne_zero k; simp_all
  simp only [levelRate, a1, a2, a3, a4, map_zero, add_zero, zero_mul]

lemma link_apply (s : ℝ) (y : ℂ) (hy : y = ((if s ∈ Ico s₀ (s₀ + T) then F.shape (s - s₀) / 2 else 0 : ℝ) : ℂ)) (z : ℝ) (e : X × Photons K N) (a : Γ × {n : Photons K N // n ≠ 0}) :
    M.link x γ F φ₁ φ₂ T s₀ s e a * ((if e.2 = a.2.1 then z else 1 : ℝ) : ℂ) = M.levelRate F φ₁ φ₂ (y * z) (dressedLevel x γ (.inl e)) (dressedLevel x γ (.inr a)) := by
  have z1 : F.along φ₁ φ₂ (⟨0, true, x e.1, e.2⟩ : Level K N) ⟨0, false, γ a.1, a.2.1⟩ = 0 := by simp [LightFields.along]
  have z2 : M.fall (⟨0, false, γ a.1, a.2.1⟩ : Level K N) ⟨0, true, x e.1, e.2⟩ = 0 := by simp [fall]
  have z3 : M.fall (⟨0, true, x e.1, e.2⟩ : Level K N) ⟨0, false, γ a.1, a.2.1⟩ = if γ a.1 = x e.1 then M.emit a.2.1 e.2 else 0 := by simp [fall]
  simp only [levelRate, dressedLevel, Sum.elim_inl, Sum.elim_inr, z1, z2, z3, along_eq, link, map_zero, add_zero, zero_add, ← hy]
  by_cases c : e.2 = a.2.1
  · simp only [c, emit_self, ite_true, ite_self, map_zero, add_zero]; ring
  · have c' : ¬a.2.1 = e.2 := fun k => c k.symm
    simp only [ite_eq_right c, ite_eq_right c', zero_mul, zero_add, Complex.ofReal_one, mul_one]
    split_ifs
    · rfl
    · rw [map_zero]

/-- **The lasers of `LightField` are those for the levels of the block `0`.** -/
lemma around_apply (i j : Dressed X Γ K N) (s : ℝ) (v : Space3) : (M.around x γ F φ₁ φ₂ T s₀ h A photon D).strength i j s * (M.around x γ F φ₁ φ₂ T s₀ h A photon D).profile i j v =
    M.levelRate F φ₁ φ₂ (((if s ∈ Ico s₀ (s₀ + T) then F.shape (s - s₀) / 2 else 0 : ℝ) : ℂ) * h v) (dressedLevel x γ i) (dressedLevel x γ j) := by
  obtain ⟨y, hy⟩ : ∃ y : ℂ, y = ((if s ∈ Ico s₀ (s₀ + T) then F.shape (s - s₀) / 2 else 0 : ℝ) : ℂ) := ⟨_, rfl⟩
  have cy : conj (y * h v) = y * h v := by rw [hy, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
  rw [← hy]
  rcases i with e | a <;> rcases j with e' | a'
  · rw [levelRate_same M _ (by simp only [dressedLevel, Sum.elim_inl])]; simp only [around, zero_mul]
  · rw [← M.link_apply s y hy]; simp only [around]
  · rw [← M.levelRate_symm _ cy, ← M.link_apply s y hy, map_mul, Complex.conj_ofReal]; simp only [around]
  · rw [levelRate_same M _ (by simp only [dressedLevel, Sum.elim_inr])]; simp only [around, zero_mul]

omit [DecidableEq K] in
/-- The same for the energies. The frequency of the light plays no part in the block `0`. -/
lemma energies_eq (i : Dressed X Γ K N) (κ : Space3) : M.energies x γ A photon D i κ = M.levelEnergy A photon D ω (dressedLevel x γ i) κ := by
  rcases i with e | a <;> simp [energies, levelEnergy, dressedLevel]

/-- **A bound on how fast such lasers change the states** that is the same for all phases, times and places, and for all frequencies of the light. -/
lemma norm_through_levelRate_le [Fintype ι] {Q Y : ℝ} (hQ : ∀ n n' : Photons K N, ‖M.emit n' n‖ ≤ Q) {y : ℂ} (hy : ‖y‖ ≤ Y) (z : ι → ℂ) :
    ‖vec (through (fun i j => M.levelRate F φ₁ φ₂ y (level i) (level j)) z)‖ ≤ Fintype.card ι * (2 * (F.w₁ + F.w₂) * Y + 2 * Q) * ‖vec z‖ := by
  have b := fun i j => M.norm_levelRate_le (F := F) (φ₁ := φ₁) (φ₂ := φ₂) hQ hy (level i) (level j)
  have w := add_nonneg F.w₁_nonneg F.w₂_nonneg
  have Q0 : 0 ≤ Q := (norm_nonneg _).trans (hQ 0 0)
  have Y0 : 0 ≤ Y := (norm_nonneg _).trans hy
  have row : ∀ f : ι → ℂ, (∀ i, ‖f i‖ ≤ 2 * (F.w₁ + F.w₂) * Y + 2 * Q) → ∑ i, ‖f i‖ ≤ Fintype.card ι * (2 * (F.w₁ + F.w₂) * Y + 2 * Q) := fun f hf => by
    refine (Finset.sum_le_sum fun i _ => hf i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have k := (band_of_sums (c := fun i j => M.levelRate F φ₁ φ₂ y (level i) (level j)) (by positivity) (fun i => row _ fun j => b i j) fun j => row _ fun i => b i j).norm_le (q := fun i j => M.levelRate F φ₁ φ₂ y (level i) (level j)) (r := 1) z (fun i j => by rw [one_mul, norm_mul]) zero_le_one
  rw [one_mul] at k
  refine le_trans (le_of_eq ?_) k
  have e : vec (through (fun i j => M.levelRate F φ₁ φ₂ y (level i) (level j)) z) = (-Complex.I) • vec fun i => ∑ j, M.levelRate F φ₁ φ₂ y (level i) (level j) * z j := by ext i; rfl
  rw [e, norm_smul, norm_neg, Complex.norm_I, one_mul]

end FieldModes

end PhyslibColdAtoms.Scattering
