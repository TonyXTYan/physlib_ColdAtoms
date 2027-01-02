/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.PhotonDispersion
import Physlib.Electromagnetism.Vacuum.HarmonicWave

/-!
# Vacuum waves for the photon momenta of a Bragg pulse

## Overview

The two lasers give an atom the kick `p' - p`. Their photon momenta are `q` and `q - (p' - p)`.
For each nonzero momentum choose coordinates with the local positive x-axis along it.
Physlib's monochromatic vacuum wave then has the electric phase
`ωt - ⟪q, X⟫/ħ + φ` at the point `X` in the atom's coordinates.

## Key results

* `vacuumPhoton_iff` matches the angular frequency and momentum of a vacuum wave.
* `FlyingAtom.Dispersion.vacuumLight` matches both lasers and every field mode.
* `FlyingAtom.exists_vacuumLight` gives these waves for fast enough light.

## Hypotheses

The speed of light is `𝓕.c` in the specified free space. The coefficient `FlyingAtom.c` in the
kinetic energy is separate. Use `v = 𝓕.c / ħ` and a positive reduced Planck constant `ħ`.
The relation between photon momentum and wave number is the model's input. Each carrier
has its own frame. The model's beam envelopes and quantum couplings are prescribed separately.
-/

namespace PhyslibColdAtoms.Scattering

open Electromagnetism ElectromagneticPotential
open scoped InnerProductSpace

/-- A monochromatic carrier with photon momentum `q` and angular frequency `ω`.
The isometry `R` gives the local frame in the atom's coordinates. In that frame the potential
solves the vacuum equations and propagates along positive x for all transverse amplitudes
and phases. Its electric phase uses the point `R x` in the atom's coordinates. -/
def VacuumPhoton (𝓕 : FreeSpace) (hbar : ℝ) (q : Space3) (ω : ℝ) : Prop :=
  0 < hbar ∧ ∃ (R : Space 3 ≃ₗᵢ[ℝ] Space3) (k : ℝ), 0 < k ∧
    q = (hbar * k) • R (Space.basis 0) ∧ ω = 𝓕.c.val * k ∧
    ∀ E₀ φ : Fin 2 → ℝ,
      IsExtrema 𝓕 (harmonicWaveX 𝓕 k E₀ φ) 0 ∧
      IsPlaneWave 𝓕 (harmonicWaveX 𝓕 k E₀ φ) ⟨Space.basis 0, by simp⟩ ∧
      ∀ (t : Time) (x : Space 3) (i : Fin 2),
        (harmonicWaveX 𝓕 k E₀ φ).electricField 𝓕.c t x i.succ =
          E₀ i * Real.cos (ω * t.val - ⟪q, R x⟫_ℝ / hbar + φ i)

/-- With positive `ħ` a carrier exists exactly at the positive angular frequency `c‖q‖/ħ`.
In particular the zero momentum admitted by the scalar dispersion equation is excluded. -/
theorem vacuumPhoton_iff {𝓕 : FreeSpace} {hbar ω : ℝ} {q : Space3} :
    VacuumPhoton 𝓕 hbar q ω ↔ 0 < hbar ∧ 0 < ω ∧ ω = 𝓕.c.val / hbar * ‖q‖ := by
  constructor
  · rintro ⟨hh, R, k, hk, rfl, rfl, _⟩
    refine ⟨hh, mul_pos 𝓕.c.val_pos hk, ?_⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hh hk), R.norm_map]
    simp
    field_simp
  · rintro ⟨hh, hω, hw⟩
    rw [hw] at hω
    have hq := pos_of_mul_pos_right hω (div_pos 𝓕.c.val_pos hh).le
    let k := ‖q‖ / hbar
    have hk : 0 < k := div_pos hq hh
    let P : Space 3 ≃ₗᵢ[ℝ] Space3 := Space.basis.repr
    let p := P ((hbar * k) • Space.basis 0)
    have hp : ‖p‖ = ‖q‖ := by
      dsimp [p]
      rw [P.norm_map, norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hh hk)]
      simp [k, mul_div_cancel₀ _ hh.ne']
    let R := P.trans (ℝ ∙ (p - q))ᗮ.reflection
    have hr : q = (hbar * k) • R (Space.basis 0) := by
      rw [← map_smul]
      exact (Submodule.reflection_sub hp).symm
    have hf : ω = 𝓕.c.val * k := by
      rw [hw]
      unfold k
      ring
    refine ⟨hh, R, k, hk, hr, hf, fun E₀ φ =>
      ⟨harmonicWaveX_isExtrema 𝓕 k hk.ne' E₀ φ,
       harmonicWaveX_isPlaneWave 𝓕 k hk.ne' E₀ φ, ?_⟩⟩
    intro t x i
    rw [harmonicWaveX_electricField_succ _ _ hk.ne', hf, hr, real_inner_smul_left,
      R.inner_map_map, Space.basis_inner]
    congr 2
    field_simp

/-- Both laser carriers and every field mode at the frequencies of `FlyingAtom.Dispersion`.
The second photon momentum is the first minus the kick. The difference in angular
frequencies is the signed Bragg frequency `A.freq`. -/
structure FlyingAtom.VacuumLight {K : Type} (A : FlyingAtom) (M : FieldModes K)
    (photon : Space3) (𝓕 : FreeSpace) (hbar k₀ D : ℝ) : Prop
    extends A.Dispersion M photon (𝓕.c.val / hbar) k₀ D where
  firstWave : VacuumPhoton 𝓕 hbar photon (𝓕.c.val / hbar * k₀ + D)
  secondWave : VacuumPhoton 𝓕 hbar (photon - (A.p' - A.p)) (𝓕.c.val / hbar * k₀ + D - A.freq)
  modeWave : ∀ j, VacuumPhoton 𝓕 hbar (M.momentum j) (𝓕.c.val / hbar * k₀ + M.offset j)

/-- For any fixed light speed and `ħ > 0`, dispersion gives a vacuum carrier for each
beam and mode provided all their angular frequencies are strictly positive. -/
theorem FlyingAtom.Dispersion.vacuumLight {K : Type} {A : FlyingAtom} {M : FieldModes K}
    {photon : Space3} {𝓕 : FreeSpace} {hbar k₀ D : ℝ}
    (h : A.Dispersion M photon (𝓕.c.val / hbar) k₀ D) (hh : 0 < hbar)
    (h₁ : 0 < 𝓕.c.val / hbar * k₀ + D)
    (h₂ : 0 < 𝓕.c.val / hbar * k₀ + D - A.freq)
    (hm : ∀ j, 0 < 𝓕.c.val / hbar * k₀ + M.offset j) :
    A.VacuumLight M photon 𝓕 hbar k₀ D :=
  ⟨h, vacuumPhoton_iff.mpr ⟨hh, h₁, h.first⟩,
    vacuumPhoton_iff.mpr ⟨hh, h₂, h.second⟩,
    fun j => vacuumPhoton_iff.mpr ⟨hh, hm j, h.modes j⟩⟩

/-- For `0 < ‖p' - p‖ < 2k₀` and `ħ > 0`, sufficiently fast light admits two vacuum
carriers with the required kick and frequency difference. The modes may have arbitrary
couplings, bounded offsets and prescribed unit directions. Every mode momentum is a
strictly positive multiple of its direction. -/
theorem FlyingAtom.exists_vacuumLight (A : FlyingAtom) {k₀ hbar : ℝ} (D b : ℝ)
    (hh : 0 < hbar) (hd : A.p ≠ A.p') (hk : ‖A.p' - A.p‖ < 2 * k₀) :
    ∃ c₀ > (0 : ℝ), ∀ 𝓕 : FreeSpace, c₀ ≤ 𝓕.c.val →
      ∀ {K : Type} (g : K → ℂ) (offset : K → ℝ) (n : K → Space3),
        (∀ j, |offset j| ≤ b) → (∀ j, ‖n j‖ = 1) →
        ∃ (M : FieldModes K) (photon : Space3), A.VacuumLight M photon 𝓕 hbar k₀ D ∧
          M.g = g ∧ M.offset = offset ∧ ∀ j, ∃ r : ℝ, 0 < r ∧ M.momentum j = r • n j := by
  obtain ⟨v₀, hv₀, light⟩ := A.exists_dispersion D b hd hk
  have hk₀ : 0 < k₀ := by linarith [norm_nonneg (A.p' - A.p)]
  obtain ⟨w, _, _, _, _, beam, mode⟩ := exists_fast (|A.freq| + 1) D (-b) 0 hk₀ hk₀
  refine ⟨max v₀ w * hbar, mul_pos (lt_of_lt_of_le hv₀ (le_max_left _ _)) hh, ?_⟩
  intro 𝓕 hc K g offset n ho hn
  obtain ⟨hv, hs⟩ := max_le_iff.mp ((le_div_iff₀ hh).2 hc)
  have hbeam := beam _ hs
  have hmode := mode _ hs
  obtain ⟨M, photon, h, hg, hoff, hdir⟩ := light _ hv g offset n ho hn
  have h₁ : 0 < 𝓕.c.val / hbar * k₀ + D := by
    linarith [abs_nonneg A.freq]
  have h₂ : 0 < 𝓕.c.val / hbar * k₀ + D - A.freq := by
    linarith [le_abs_self A.freq]
  have hm (j : K) : 0 < 𝓕.c.val / hbar * k₀ + M.offset j := by
    rw [hoff]
    linarith [(abs_le.mp (ho j)).1, abs_nonneg A.freq]
  refine ⟨M, photon, h.vacuumLight hh h₁ h₂ hm, hg, hoff, fun j => ?_⟩
  obtain ⟨r, hr, he⟩ := hdir j
  refine ⟨r, hr.lt_of_ne ?_, he⟩
  intro hr₀
  have hp := hm j
  rw [h.modes, he, ← hr₀, zero_smul, norm_zero, mul_zero] at hp
  exact lt_irrefl _ hp

/- Every positive speed, including the threshold above, occurs in a free space. -/
example (c : ℝ) (hc : 0 < c) : ∃ 𝓕 : FreeSpace, 𝓕.c.val = c := by
  refine ⟨⟨1, c⁻¹ ^ 2, one_pos, by positivity⟩, ?_⟩
  simp [FreeSpace.c, Real.sqrt_sq hc.le]

/- In units c = ħ = 1, two opposite unit momenta drive a kick of length two.
The resonance momentum is two. Each beam and the one field mode has angular frequency one. -/
example (q : Space3) (hq : ‖q‖ = 1) :
    let A : FlyingAtom := ⟨1, one_pos, -q, q, 0, .square zero_le_one zero_le_one,
      .square zero_le_one zero_le_one, .flat, .flat, 0, 0⟩
    let M : FieldModes Unit := ⟨fun _ => q, fun _ => -1, fun _ => 1⟩
    let 𝓕 : FreeSpace := ⟨1, 1, one_pos, one_pos⟩
    ‖A.p' - A.p‖ < 2 * 2 ∧ A.VacuumLight M q 𝓕 1 2 (-1) := by
  intro A M 𝓕
  have hc : 𝓕.c.val = 1 := by simp [𝓕, FreeSpace.c]
  have hf : A.freq = 0 := by simp [FlyingAtom.freq, FlyingAtom.kinetic, FlyingAtom.site, A]
  have he : q - (A.p' - A.p) = -q := by
    change q - (q - -q) = -q
    abel
  constructor
  · change ‖q - -q‖ < 2 * 2
    rw [sub_neg_eq_add, ← two_smul ℝ, norm_smul, hq]
    norm_num
  · apply FlyingAtom.Dispersion.vacuumLight
    · constructor <;> norm_num [hc, hf, he, hq, M]
    all_goals norm_num [hc, hf, M]

end PhyslibColdAtoms.Scattering
