/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.DipoleAtom
import PhyslibColdAtoms.Scattering.NearFlightBell

/-!
# The light as a sum of plane waves

## Overview

After a flight of a given time the place of an atom follows from its momentum only up to an error. To bound this error the profile of a laser beam is written as a sum of plane waves (`WaveSum`). This file does so for all lasers of an atom in the field of the light, with the same bounds for every phase of the splitting pulse.

## Key results

* `Planar` : lasers that are bounded sums of plane waves, with the same bounds for all their settings.
* `planar_light` : the lasers of the whole atom are.
* `FieldModes.planar_around`, `FieldModes.planar_levels` : so are the couplings among the excited states, the states with photons and the further levels.

## Hypotheses

The field of the beam, the root of its profile, is a sum of plane waves. The number of states is finite.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate ENNReal

/-! ## A. Lasers that are sums of plane waves -/

section Planar

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι Φ : Type*}

/-- The same strength everywhere is a plane wave, that with the wave vector zero. -/
lemma waveSum_one {m n : ℝ} (hm : 1 ≤ m) (hn : 0 ≤ n) : WaveSum (fun _ : S => (1 : ℂ)) m n := by
  refine ⟨Measure.dirac 0, fun _ => 1, inferInstance, integrable_const _, ?_, ?_, ?_, ?_, fun x => ?_⟩
  all_goals simp [integrable_dirac, ph_zero, hm, hn]

/-- **Lasers with any choice `φ` of their settings that are bounded sums of plane waves**, with the same bounds for all settings. -/
def Planar (L : Φ → Lasers ι S) : Prop := (∃ M, ∀ φ i j s, ‖(L φ).strength i j s‖ ≤ M) ∧ ∃ m n, ∀ φ i j, WaveSum ((L φ).profile i j) m n

omit [FiniteDimensional ℝ S] [BorelSpace S] in
lemma WaveSum.nonneg {g : S → ℂ} {m n : ℝ} (h : WaveSum g m n) : 0 ≤ m ∧ 0 ≤ n := by
  obtain ⟨μ, G, -, -, -, -, h1, h2, -⟩ := h
  exact ⟨(integral_nonneg fun η => by positivity).trans h1, (integral_nonneg fun η => by positivity).trans h2⟩

omit [FiniteDimensional ℝ S] [BorelSpace S] in
lemma Planar.side {ε₁ ε₂ : Type*} {P : Φ → Lasers ε₁ S} {Q : Φ → Lasers ε₂ S} (hP : Planar P) (hQ : Planar Q) : Planar fun φ => (P φ).side (Q φ) := by
  obtain ⟨⟨A, a⟩, m, n, w⟩ := hP
  obtain ⟨⟨A', a'⟩, m', n', w'⟩ := hQ
  refine ⟨⟨max 0 (max A A'), fun φ i j s => ?_⟩, max 0 (max m m'), max 0 (max n n'), fun φ i j => ?_⟩
  · rcases i with i | i <;> rcases j with j | j
    · exact (a φ i j s).trans ((le_max_left _ _).trans (le_max_right _ _))
    · simp [Lasers.side]
    · simp [Lasers.side]
    · exact (a' φ i j s).trans ((le_max_right _ _).trans (le_max_right _ _))
  · rcases i with i | i <;> rcases j with j | j
    · exact (w φ i j).mono ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_left _ _).trans (le_max_right _ _))
    · exact WaveSum.zero (le_max_left _ _) (le_max_left _ _)
    · exact WaveSum.zero (le_max_left _ _) (le_max_left _ _)
    · exact (w' φ i j).mono ((le_max_right _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))

/-- A bounded strength that is on for some time. -/
lemma exists_window_le {p : ℝ → ℝ} (cp : Continuous p) (T : ℝ) : ∃ C, 0 ≤ C ∧ ∀ s₀ s, ‖((if s ∈ Ico s₀ (s₀ + T) then p (s - s₀) else 0 : ℝ) : ℂ)‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (cp.continuousOn (s := Icc 0 T))
  refine ⟨|C|, abs_nonneg C, fun s₀ s => ?_⟩
  rw [Complex.norm_real]
  split_ifs with h
  · exact (hC _ ⟨by linarith [h.1], by linarith [h.2]⟩).trans (le_abs_self C)
  · simp

omit [FiniteDimensional ℝ S] [BorelSpace S] in
lemma Planar.withFar {L : Φ → Lasers ι S} (hL : Planar L) {C : Φ → ι → ι → ℂ} {c : ℝ} (hC : ∀ φ i j, ‖C φ i j‖ ≤ c) {p : ℝ → ℝ} (cp : Continuous p) (s₀ T : ℝ) {h : S → ℝ} {m n : ℝ} (hh : WaveSum (fun v => (h v : ℂ)) m n) :
    Planar fun φ => (L φ).withFar (C φ) p s₀ T h := by
  obtain ⟨⟨A, a⟩, m', n', w⟩ := hL
  obtain ⟨P, P0, hP⟩ := exists_window_le cp T
  refine ⟨⟨max A (c * P), fun φ i j s => ?_⟩, max m' m, max n' n, fun φ i j => ?_⟩
  · unfold Lasers.withFar; dsimp only
    by_cases h0 : C φ i j = 0
    · rw [ite_eq_left h0]
      exact (a φ i j s).trans (le_max_left _ _)
    · rw [ite_eq_right h0, norm_mul]
      exact (mul_le_mul (hC φ i j) (hP s₀ s) (norm_nonneg _) ((norm_nonneg _).trans (hC φ i j))).trans (le_max_right _ _)
  · unfold Lasers.withFar; dsimp only
    split_ifs with h0
    · exact (w φ i j).mono (le_max_left _ _) (le_max_left _ _)
    · exact hh.mono (le_max_right _ _) (le_max_right _ _)

end Planar

/-! ## B. The light -/

section Light

variable {ρ ε K J X Γ Φ : Type} {N : ℕ} {F : LightFields}

/-- The profile of a beam, or one where only the modes act. -/
lemma waveSum_ite {h : Space3 → ℝ} {m n : ℝ} (hh : WaveSum (fun v => (h v : ℂ)) m n) (c : Prop) [Decidable c] : WaveSum (fun v => ((if c then h v else 1 : ℝ) : ℂ)) (max 1 m) (max 0 n) := by
  by_cases hc : c
  · simp only [ite_eq_left hc]
    exact hh.mono (le_max_right _ _) (le_max_right _ _)
  · simp only [ite_eq_right hc, Complex.ofReal_one]
    exact waveSum_one (le_max_left _ _) (le_max_left _ _)

/-- **The lasers of the whole atom are sums of plane waves**, if the profile of the field and all that couples the excited states are. -/
lemma planar_light {φ₁ : Φ → ℝ} {φ₂ T s₀ : ℝ} {E : Fin 2 ⊕ ρ → Space3 → ℝ} {Q : Φ → Lasers ε Space3} (hQ : Planar Q) (r : ρ → ℤ) (m : ε → Option ℤ) {h : Space3 → ℝ} {m₀ n₀ : ℝ} (hh : WaveSum (fun v => (h v : ℂ)) m₀ n₀) :
    Planar fun φ => lightLasers F (φ₁ φ) φ₂ E (Q φ) r m T s₀ h := by
  obtain ⟨⟨A, a⟩, m', n', w⟩ := hQ
  obtain ⟨P, P0, hP⟩ := exists_window_le (F.continuous_shape.div_const 2) T
  have w0 := add_nonneg F.w₁_nonneg F.w₂_nonneg
  have q : ∀ φ i j, ‖F.couple (φ₁ φ) φ₂ r m i j‖ ≤ F.w₁ + F.w₂ := fun φ i j => by
    refine (norm_couple_le F _ _ i j).trans (add_le_add ?_ ?_) <;> split_ifs <;> first | exact le_rfl | exact F.w₁_nonneg | exact F.w₂_nonneg
  refine ⟨⟨(F.w₁ + F.w₂ + (F.w₁ + F.w₂)) * P + max 0 A, fun φ i j s => ?_⟩, max m₀ m', max n₀ n', fun φ i j => ?_⟩
  · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      refine mul_le_mul ((norm_add_le _ _).trans (add_le_add (q φ i j) ?_)) (hP s₀ s) (norm_nonneg _) (by positivity)
      rw [RCLike.norm_conj]; exact q φ j i
    · rcases i with i | i | i <;> rcases j with j | j | j
      all_goals first | exact (a φ i j s).trans (le_max_right _ _) | exact (norm_zero.le).trans (le_max_left _ _)
  · rcases i with i | i | i <;> rcases j with j | j | j
    all_goals first | exact hh.mono (le_max_left _ _) (le_max_left _ _) | exact (w φ i j).mono (le_max_right _ _) (le_max_right _ _)

namespace FieldModes

variable [Fintype K] [DecidableEq K] (M : FieldModes K)

/-- The couplings to the modes are bounded. -/
lemma exists_emit_le (N : ℕ) : ∃ Q, 0 ≤ Q ∧ ∀ n n' : Photons K N, ‖M.emit n n'‖ ≤ Q := by
  obtain ⟨Q, hQ⟩ := Finite.exists_le fun n : Photons K N × Photons K N => ‖M.emit n.1 n.2‖
  exact ⟨Q, (norm_nonneg _).trans (hQ (0, 0)), fun n n' => hQ (n, n')⟩

/-- The same for many fields and photon momenta at once, if the couplings to the modes have one bound `Q`. -/
lemma planar_around_all (x : X → ℤ) (γ : Γ → ℤ) {φ₁ : Φ → ℝ} {φ₂ T s₀ D : ℝ} {A : FlyingAtom} {photon : Φ → Space3} {M : Φ → FieldModes K} {Q : ℝ} (Q0 : 0 ≤ Q) (hQ : ∀ φ (n n' : Photons K N), ‖(M φ).emit n n'‖ ≤ Q) {h : Space3 → ℝ} {m₀ n₀ : ℝ} (hh : WaveSum (fun v => (h v : ℂ)) m₀ n₀) :
    Planar fun φ => (M φ).around (N := N) x γ F (φ₁ φ) φ₂ T s₀ h A (photon φ) D := by
  obtain ⟨P, P0, hP⟩ := exists_window_le (F.continuous_shape.div_const 2) T
  have w0 := add_nonneg F.w₁_nonneg F.w₂_nonneg
  have q : ∀ φ a b, ‖F.amp (φ₁ φ) φ₂ a b‖ ≤ F.w₁ + F.w₂ := fun φ a b => by
    refine (F.norm_amp_le _ _ a b).trans (add_le_add ?_ ?_) <;> split_ifs <;> first | exact le_rfl | exact F.w₁_nonneg | exact F.w₂_nonneg
  have l : ∀ φ s e a, ‖(M φ).link (N := N) x γ F (φ₁ φ) φ₂ T s₀ s e a‖ ≤ (F.w₁ + F.w₂) * P + Q := fun φ s e a => by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · by_cases c : e.2 = a.2.1
      · rw [ite_eq_left c, norm_mul]
        exact mul_le_mul (q φ _ _) (hP s₀ s) (norm_nonneg _) w0
      · rw [ite_eq_right c, norm_zero]; positivity
    · by_cases c : γ a.1 = x e.1
      · rw [ite_eq_left c, RCLike.norm_conj]; exact hQ _ _ _
      · rw [ite_eq_right c, norm_zero]; exact Q0
  have b0 : 0 ≤ (F.w₁ + F.w₂) * P + Q := by positivity
  refine ⟨⟨(F.w₁ + F.w₂) * P + Q, fun φ i j s => ?_⟩, max 1 m₀, max 0 n₀, fun φ i j => ?_⟩
  · rcases i with i | i <;> rcases j with j | j
    · exact norm_zero.le.trans b0
    · exact l φ s i j
    · exact (RCLike.norm_conj _).le.trans (l φ s j i)
    · exact norm_zero.le.trans b0
  · rcases i with i | i <;> rcases j with j | j
    · exact WaveSum.zero (zero_le_one.trans (le_max_left _ _)) (le_max_left _ _)
    · exact waveSum_ite hh _
    · exact waveSum_ite hh _
    · exact WaveSum.zero (zero_le_one.trans (le_max_left _ _)) (le_max_left _ _)

/-- So is all that couples the excited states and what they go on to. -/
lemma planar_around (x : X → ℤ) (γ : Γ → ℤ) {φ₁ : Φ → ℝ} {φ₂ T s₀ D : ℝ} {A : FlyingAtom} {photon : Space3} {h : Space3 → ℝ} {m₀ n₀ : ℝ} (hh : WaveSum (fun v => (h v : ℂ)) m₀ n₀) :
    Planar fun φ => M.around (N := N) x γ F (φ₁ φ) φ₂ T s₀ h A photon D := by
  obtain ⟨Q, Q0, hQ⟩ := M.exists_emit_le N
  exact planar_around_all (M := fun _ => M) (photon := fun _ => photon) x γ Q0 (fun _ => hQ) hh

/-- The same for many fields at once. -/
lemma planar_levels_all (level : J → Level K N) {φ₁ ω : Φ → ℝ} {φ₂ T s₀ D : ℝ} {A : FlyingAtom} {photon : Φ → Space3} {M : Φ → FieldModes K} {Q : ℝ} (Q0 : 0 ≤ Q) (hQ : ∀ φ (n n' : Photons K N), ‖(M φ).emit n n'‖ ≤ Q) {h : Space3 → ℝ} {m₀ n₀ : ℝ} (hh : WaveSum (fun v => (h v : ℂ)) m₀ n₀) :
    Planar fun φ => (M φ).levels level F (φ₁ φ) φ₂ T s₀ h A (photon φ) D (ω φ) := by
  obtain ⟨P, P0, hP⟩ := exists_window_le (F.continuous_shape.div_const 2) T
  have w0 := add_nonneg F.w₁_nonneg F.w₂_nonneg
  have f : ∀ φ, ∀ a b : Level K N, ‖(M φ).fall a b‖ ≤ Q := fun φ a b => by
    unfold FieldModes.fall; split_ifs
    · exact hQ _ _ _
    · simpa using Q0
  refine ⟨⟨(F.w₁ + F.w₂ + (F.w₁ + F.w₂)) * P + (Q + Q), fun φ i j s => ?_⟩, max 1 m₀, max 0 n₀, fun φ i j => waveSum_ite hh _⟩
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_add_le _ _).trans (add_le_add (f _ _ _) ?_)))
  · rw [norm_mul]
    refine mul_le_mul ((norm_add_le _ _).trans (add_le_add (norm_along_le F _ _ _ _) ?_)) (hP s₀ s) (norm_nonneg _) (by positivity)
    rw [RCLike.norm_conj]; exact norm_along_le F _ _ _ _
  · rw [RCLike.norm_conj]; exact f _ _ _

/-- And all that couples the further levels, for any frequencies `ω` of the light. -/
lemma planar_levels (level : J → Level K N) {φ₁ ω : Φ → ℝ} {φ₂ T s₀ D : ℝ} {A : FlyingAtom} {photon : Space3} {h : Space3 → ℝ} {m₀ n₀ : ℝ} (hh : WaveSum (fun v => (h v : ℂ)) m₀ n₀) :
    Planar fun φ => M.levels level F (φ₁ φ) φ₂ T s₀ h A photon D (ω φ) := by
  obtain ⟨Q, Q0, hQ⟩ := M.exists_emit_le N
  exact planar_levels_all (M := fun _ => M) (photon := fun _ => photon) level Q0 (fun _ => hQ) hh

end FieldModes

end Light

end PhyslibColdAtoms.Scattering
