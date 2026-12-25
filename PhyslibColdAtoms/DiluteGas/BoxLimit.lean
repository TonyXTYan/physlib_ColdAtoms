/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.DiluteGas.BoxUpper

/-!
# `N` atoms in a large box have the coupling `4πħ²a/m`

## Overview

The lowest energy `E₀(N, ℓ)` of `N` bosons in a cube of side `ℓ`, with a repulsion of short range and any
strength, or with a hard core, obeys

  `ℓ³ E₀(N, ℓ) → (g/2) N(N-1)`, `g = 4πħ²a/m`,

when the box grows. This is the energy that the contact interaction with the coupling `g` gives to `N`
atoms in one constant state. The coupling is that of the scattering length of two atoms, not the Born
value `∫V d³x`. Here it is proved for any number of atoms, for the true many-body energy, without
assuming that the atoms share a state.

The number `N` is fixed while the box grows. A gas of any number
of atoms at a low density is in `GasEnergy`, where the bound from below is proved.

## Key results

* `boxGround` : the lowest energy of `N` bosons in the cube, as an infimum.
* `tendsto_boxGround` : **the limit above.**
-/

namespace PhyslibColdAtoms.DiluteGas

open MeasureTheory Finset Function Filter Constants
open ManyAtoms (Pos)
open Scattering (ShortRange Space3)
open scoped ENNReal Topology

variable {S : ShortRange} {ℓ m : ℝ} {N : ℕ}

/-- The energies that `N` bosons can have in the cube of side `ℓ`: waves that do not change under
exchange, with norm one. -/
def boxEnergies (m : ℝ) (S : ShortRange) (N : ℕ) (ℓ : ℝ) : Set ℝ :=
  {E | ∃ Ψ : (Fin N → Pos 3) → ℂ, IsWave S Ψ ∧ (∀ (σ : Equiv.Perm (Fin N)) X, Ψ (X ∘ σ) = Ψ X) ∧
    ∫ X in boxes (Fin N) ℓ, ‖Ψ X‖ ^ 2 = 1 ∧ boxEnergy m S ℓ Ψ = E}

/-- **The lowest energy of `N` bosons in the cube**, as an infimum. -/
noncomputable def boxGround (m : ℝ) (S : ShortRange) (N : ℕ) (ℓ : ℝ) : ℝ := sInf (boxEnergies m S N ℓ)

/-! ## A. Waves of any norm -/

section Scale

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma IsWave.const_mul {Ψ : (ι → Pos 3) → ℂ} (h : IsWave S Ψ) (c : ℂ) :
    IsWave S fun X => c * Ψ X where
  contDiff := contDiff_const.mul h.contDiff
  core X i j hij hX := by rw [h.core X i j hij hX, mul_zero]

lemma atomDensity_const_mul {Ψ : (ι → Pos 3) → ℂ} (h : IsWave S Ψ) (c : ℂ) (i : ι) (X : ι → Pos 3) :
    atomDensity S (fun X => c * Ψ X) i X = ‖c‖ ^ 2 * atomDensity S Ψ i X := by
  rw [atomDensity, atomDensity, gradAt_eq (h.const_mul c).contDiff, gradAt_eq h.contDiff, mul_add,
    mul_sum, mul_sum]
  have h1 : fderiv ℝ (fun X => c * Ψ X) X = c • fderiv ℝ Ψ X :=
    ((h.contDiff.differentiable one_ne_zero X).hasFDerivAt.const_mul c).fderiv
  congr 1
  · refine sum_congr rfl fun a _ => ?_
    rw [h1, _root_.smul_apply, smul_eq_mul, norm_mul, mul_pow]
  · refine sum_congr rfl fun j _ => ?_
    rw [norm_mul, mul_pow]
    ring

lemma boxEnergy_const_mul {Ψ : (ι → Pos 3) → ℂ} (h : IsWave S Ψ) (c : ℂ) :
    boxEnergy m S ℓ (fun X => c * Ψ X) = ‖c‖ ^ 2 * boxEnergy m S ℓ Ψ := by
  rw [boxEnergy_eq m (h.const_mul c), boxEnergy_eq m h]
  simp only [atomDensity_const_mul h, ← mul_sum]
  rw [integral_const_mul]
  ring

end Scale

lemma boxEnergy_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (hm : 0 < m)
    (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r) {Ψ : (ι → Pos 3) → ℂ} (h : IsWave S Ψ) :
    0 ≤ boxEnergy m S ℓ Ψ := by
  rw [boxEnergy_eq m h]
  refine mul_nonneg (by positivity) (integral_nonneg fun X => sum_nonneg fun i _ => ?_)
  exact (gradAt_nonneg Ψ i X).trans (atomDensity_ge hU h i X)

/-- The energy of any symmetric wave, divided by its norm, is an energy of the bosons. -/
lemma div_mem_boxEnergies {Ψ : (Fin N → Pos 3) → ℂ} (h : IsWave S Ψ)
    (hs : ∀ (σ : Equiv.Perm (Fin N)) X, Ψ (X ∘ σ) = Ψ X)
    (hn : 0 < ∫ X in boxes (Fin N) ℓ, ‖Ψ X‖ ^ 2) :
    boxEnergy m S ℓ Ψ / ∫ X in boxes (Fin N) ℓ, ‖Ψ X‖ ^ 2 ∈ boxEnergies m S N ℓ := by
  set n := ∫ X in boxes (Fin N) ℓ, ‖Ψ X‖ ^ 2
  have hc : ‖(((√n)⁻¹ : ℝ) : ℂ)‖ ^ 2 = n⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hn.le]
  refine ⟨fun X => (((√n)⁻¹ : ℝ) : ℂ) * Ψ X, h.const_mul _, fun σ X => by simp only [hs], ?_, ?_⟩
  · simp only [norm_mul, mul_pow, hc]
    rw [integral_const_mul, inv_mul_cancel₀ hn.ne']
  · rw [boxEnergy_const_mul h, hc, div_eq_inv_mul]

/-- The energies are bounded from below. -/
lemma bddBelow_boxEnergies (hm : 0 < m) (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r) :
    BddBelow (boxEnergies m S N ℓ) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨Ψ, h, _, _, rfl⟩
  exact boxEnergy_nonneg hm hU h

/-! ## B. The two bounds -/

/-- **From above**: the lowest energy is at most that of the product wave. -/
theorem boxGround_le (hm : 0 < m) (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r) {η : ℝ} (hη : 0 < η)
    (hη4 : 4 * η < 1) (hℓ : 0 < ℓ)
    (hn : (N : ℝ) ^ 2 * (4 / 3 * Real.pi * (trialRange S η + 1) ^ 3 / ℓ ^ 3) < 1) :
    (boxEnergies m S N ℓ).Nonempty ∧ ℓ ^ 3 * boxGround m S N ℓ ≤
      (pairCoupling m S / 2 * (N * (N - 1)) * (1 / (1 - 4 * η)) ^ 2 +
        ℏ ^ 2 / (2 * m) * N ^ 3 * slopeMass S η ^ 2 / ℓ ^ 3) /
      (1 - (N : ℝ) ^ 2 * (4 / 3 * Real.pi * (trialRange S η + 1) ^ 3 / ℓ ^ 3)) := by
  have hw := isWave_jastrow (ι := Fin N) S hU hη hη4
  have h1 := mean_jastrow_energy_le (ι := Fin N) S hU hη hη4 hℓ
  have h2 := mean_jastrow_norm_ge (ι := Fin N) S hU hη hη4 hℓ
  rw [integral_mean hℓ] at h1 h2
  simp only [Fintype.card_fin] at h1 h2
  set V := ((ℓ ^ 3) ^ N)⁻¹ with hV
  have hV0 : 0 < V := by positivity
  set n := ∫ X in boxes (Fin N) ℓ, ‖(jastrow S η X : ℂ)‖ ^ 2 with hndef
  set d := 1 - (N : ℝ) ^ 2 * (4 / 3 * Real.pi * (trialRange S η + 1) ^ 3 / ℓ ^ 3) with hd
  have hd0 : 0 < d := sub_pos.2 hn
  have hVn : 0 < V * n := hd0.trans_le h2
  have hn0 : 0 < n := pos_of_mul_pos_right hVn hV0.le
  have hmem := div_mem_boxEnergies (m := m) hw (fun σ X => by rw [jastrow_symm]) hn0
  refine ⟨⟨_, hmem⟩, ?_⟩
  have h3 : boxGround m S N ℓ ≤ _ := csInf_le (bddBelow_boxEnergies hm hU) hmem
  have h4 : 0 ≤ ℏ ^ 2 / (2 * m) := by positivity
  have hD0 : 0 ≤ boxEnergy m S ℓ fun X : Fin N → Pos 3 => (jastrow S η X : ℂ) := boxEnergy_nonneg hm hU hw
  have h5 : V * boxEnergy m S ℓ (fun X : Fin N → Pos 3 => (jastrow S η X : ℂ)) ≤
      ℏ ^ 2 / (2 * m) * (N * (N - 1) * (4 * Real.pi * ((1 / (1 - 4 * η)) ^ 2 * S.scatteringLength) / ℓ ^ 3) +
        (N : ℝ) ^ 3 * (slopeMass S η / ℓ ^ 3) ^ 2) := by
    rw [boxEnergy_eq m hw, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h1 h4
  have hℓ3 : 0 < ℓ ^ 3 := by positivity
  calc ℓ ^ 3 * boxGround m S N ℓ
      ≤ ℓ ^ 3 * (boxEnergy m S ℓ (fun X : Fin N → Pos 3 => (jastrow S η X : ℂ)) / n) :=
        mul_le_mul_of_nonneg_left h3 hℓ3.le
    _ = ℓ ^ 3 * (V * boxEnergy m S ℓ (fun X : Fin N → Pos 3 => (jastrow S η X : ℂ))) / (V * n) := by
        field_simp
    _ ≤ ℓ ^ 3 * (ℏ ^ 2 / (2 * m) * (N * (N - 1) *
          (4 * Real.pi * ((1 / (1 - 4 * η)) ^ 2 * S.scatteringLength) / ℓ ^ 3) +
        (N : ℝ) ^ 3 * (slopeMass S η / ℓ ^ 3) ^ 2)) / d := by
        refine div_le_div₀ ?_ (mul_le_mul_of_nonneg_left h5 hℓ3.le) hd0 h2
        exact mul_nonneg hℓ3.le ((mul_nonneg hV0.le hD0).trans h5)
    _ = _ := by
        congr 1
        rw [pairCoupling]
        field_simp

/-- **From below**, for the lowest energy. -/
theorem boxGround_ge (hm : 0 < m) (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r) {R : ℝ} (hR : S.range < R)
    (hℓ : 2 * R ≤ ℓ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : 3 * S.scatteringLength * N * ℓ ^ 2 / (ε * (R ^ 3 - S.range ^ 3)) ≤ 1)
    (hne : (boxEnergies m S N ℓ).Nonempty) :
    pairCoupling m S / 2 * (N * (N - 1)) *
        ((1 - ε) * (1 - 3 * S.scatteringLength * N * ℓ ^ 2 / (ε * (R ^ 3 - S.range ^ 3))) *
          ((1 - 2 * R / ℓ) ^ 3 - (N - 2) * (4 / 3 * Real.pi * (R / ℓ) ^ 3))) ≤
      ℓ ^ 3 * boxGround m S N ℓ := by
  have h0 : 0 < R := (S.core_nonneg.trans S.core_le).trans_lt hR
  have hℓ0 : 0 < ℓ := by linarith
  have hℓ3 : 0 < ℓ ^ 3 := by positivity
  rw [← div_le_iff₀' hℓ3]
  refine le_csInf hne ?_
  rintro _ ⟨Ψ, h, _, h1, rfl⟩
  have h2 := boxEnergy_ge hm hU hR hℓ h hε hε1 (by simpa using hδ)
  rw [h1, mul_one, lossFactor] at h2
  simp only [Fintype.card_fin] at h2
  refine le_trans (le_of_eq ?_) h2
  ring

/-! ## C. The limit of a large box -/

/-- **The coupling `4πħ²a/m` for `N` atoms.** The lowest energy of `N` bosons in a cube of side `ℓ`, times
the volume, tends to `(g/2) N(N-1)` with `g = 4πħ²a/m`, for every repulsive potential of short range, of
any strength and with or without a hard core. Nothing is assumed about the state of the atoms. -/
theorem tendsto_boxGround (hm : 0 < m) (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r) (N : ℕ) :
    Tendsto (fun ℓ => ℓ ^ 3 * boxGround m S N ℓ) atTop
      (𝓝 (pairCoupling m S / 2 * (N * (N - 1)))) := by
  set G := pairCoupling m S / 2 * (N * (N - 1) : ℝ) with hG
  have hinv : Tendsto (fun ℓ : ℝ => (ℓ ^ 3)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop three_ne_zero)
  -- the norm of the product wave
  have hsmall : ∀ K : ℝ, Tendsto (fun ℓ : ℝ => (N : ℝ) ^ 2 * (K / ℓ ^ 3)) atTop (𝓝 0) := fun K => by
    have := (hinv.const_mul K).const_mul ((N : ℝ) ^ 2)
    simpa [div_eq_mul_inv] using this
  have hne : ∀ᶠ ℓ in atTop, (boxEnergies m S N ℓ).Nonempty := by
    filter_upwards [(hsmall _).eventually (gt_mem_nhds one_pos), eventually_gt_atTop 0] with ℓ h1 h2
    exact (boxGround_le hm hU (η := 1 / 8) (by norm_num) (by norm_num) h2 h1).1
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · -- from below: `ε` and `R/ℓ` small, then `ℓ` large
    have hc : Continuous fun t : ℝ => G * ((1 - t) * 1 *
        ((1 - 2 * t) ^ 3 - ((N : ℝ) - 2) * (4 / 3 * Real.pi * t ^ 3))) := by fun_prop
    have h1 := hc.tendsto 0
    rw [show G * ((1 - 0) * 1 * ((1 - 2 * 0) ^ 3 - ((N : ℝ) - 2) * (4 / 3 * Real.pi * 0 ^ 3))) = G by
      ring] at h1
    obtain ⟨t, ⟨ht, ht2⟩, ht0⟩ := (((h1.eventually (lt_mem_nhds hb)).and
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).filter_mono nhdsWithin_le_nhds
        |>.and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
    have ht0 : 0 < t := ht0
    have hδ := tendsto_price (S.range) (3 * S.scatteringLength * N) ht0
    have h3 : Tendsto (fun ℓ : ℝ => G * ((1 - t) * (1 - 3 * S.scatteringLength * N * ℓ ^ 2 /
        (t * ((t * ℓ) ^ 3 - S.range ^ 3))) *
          ((1 - 2 * t) ^ 3 - ((N : ℝ) - 2) * (4 / 3 * Real.pi * t ^ 3)))) atTop
        (𝓝 (G * ((1 - t) * (1 - 0) *
          ((1 - 2 * t) ^ 3 - ((N : ℝ) - 2) * (4 / 3 * Real.pi * t ^ 3))))) :=
      (((hδ.const_sub 1).const_mul _).mul_const _).const_mul _
    rw [sub_zero] at h3
    have hR : ∀ᶠ ℓ : ℝ in atTop, S.range < t * ℓ :=
      (tendsto_id.const_mul_atTop ht0).eventually (eventually_gt_atTop S.range)
    filter_upwards [h3.eventually (lt_mem_nhds ht), hδ.eventually (gt_mem_nhds one_pos), hR,
      hne, eventually_gt_atTop 0] with ℓ h4 h5 h6 h7 hℓ
    refine h4.trans_le ?_
    have h8 := boxGround_ge hm hU h6 (by nlinarith : 2 * (t * ℓ) ≤ ℓ) ht0 (by linarith) h5.le h7
    have e1 : 2 * (t * ℓ) / ℓ = 2 * t := by field_simp
    have e2 : t * ℓ / ℓ = t := by field_simp
    rwa [e1, e2] at h8
  · -- from above: `η` small, then `ℓ` large
    have hd : Continuous fun η : ℝ => 1 - 4 * η := by fun_prop
    have hc : ContinuousAt (fun η : ℝ => G * (1 / (1 - 4 * η)) ^ 2) 0 :=
      continuousAt_const.mul ((continuousAt_const.div hd.continuousAt (by norm_num)).pow 2)
    have h1 := hc.tendsto
    simp only [mul_zero, sub_zero, div_one, one_pow, mul_one] at h1
    obtain ⟨η, ⟨hη, hη2⟩, hη0⟩ := (((h1.eventually (gt_mem_nhds hb)).and
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).filter_mono nhdsWithin_le_nhds
        |>.and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
    have hη0 : 0 < η := hη0
    have h2 : Tendsto (fun ℓ : ℝ => (G * (1 / (1 - 4 * η)) ^ 2 +
        ℏ ^ 2 / (2 * m) * N ^ 3 * slopeMass S η ^ 2 / ℓ ^ 3) /
          (1 - (N : ℝ) ^ 2 * (4 / 3 * Real.pi * (trialRange S η + 1) ^ 3 / ℓ ^ 3))) atTop
        (𝓝 ((G * (1 / (1 - 4 * η)) ^ 2 + 0) / (1 - 0))) := by
      refine Tendsto.div (Tendsto.const_add _ ?_) ((hsmall _).const_sub 1) (by norm_num)
      have := hinv.const_mul (ℏ ^ 2 / (2 * m) * N ^ 3 * slopeMass S η ^ 2 : ℝ)
      rw [mul_zero] at this
      exact this.congr fun ℓ => (div_eq_mul_inv _ _).symm
    rw [add_zero, sub_zero, div_one] at h2
    filter_upwards [h2.eventually (gt_mem_nhds hη), (hsmall _).eventually (gt_mem_nhds one_pos),
      eventually_gt_atTop 0] with ℓ h3 h4 hℓ
    exact (boxGround_le hm hU hη0 (by linarith) hℓ h4).2.trans_lt h3

end PhyslibColdAtoms.DiluteGas
