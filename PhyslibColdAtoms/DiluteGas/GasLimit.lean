/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Geometry.Manifold.PartitionOfUnity
import PhyslibColdAtoms.DiluteGas.GasEnergy
import PhyslibColdAtoms.DiluteGas.GasTrial

/-!
# The energy of a dilute gas is that of the coupling `4πħ²a/m`

## Overview

For `N` bosons in a cube of side `L`, let `ρ = N/L³` and `g = 4πħ²a/m`. For every `ε > 0`
the lowest energy obeys `|E₀/(ρN) - g/2| ≤ ε` for sufficiently small positive density and
sufficiently many atoms. With no condition at the walls, one lower bound on `N` works for
all these densities. The bosons repel each
other by a potential of short range and any strength, or with a hard core. This is the theorem of Lieb and
Yngvason (1998). The bound from below is in `GasEnergy`, and the bound from above uses the wave of
`GasTrial`. Nothing is assumed about the state of the atoms.

For waves that vanish at the walls, first fix a sufficiently small positive density and then
take enough atoms. The required number can depend on that density. The simultaneous limit along
arbitrary sequences with `N → ∞` and `ρ → 0` is proved only without a wall condition.

## Key results

* `boxGround_dilute_le` : the bound from above, for any number of atoms, one density for all of them.
* `dilute_gas_energy` : **both bounds, for walls that put no condition on the wave.**
* `tendsto_dilute_gas` : the same along any sequence of gases with `N → ∞` and `ρ → 0`.
* `wallGround`, `dilute_gas_energy_walls` : **both bounds, for waves that vanish at the walls.**

## What is not proved

That the energy per atom has a limit for `N → ∞` at one fixed density: it is only shown to stay as close to
`(g/2)ρ` as one likes. The rate at which the error vanishes with the density is not given either. The
potential is bounded outside the hard core and vanishes beyond a finite range.

## References

* F. J. Dyson, Phys. Rev. 106, 20 (1957).
* E. H. Lieb, J. Yngvason, Phys. Rev. Lett. 80, 2504 (1998).
-/

namespace PhyslibColdAtoms.DiluteGas

open MeasureTheory Finset Function Filter Constants
open ManyAtoms (Pos partialD gradSq)
open Scattering (ShortRange Space3)
open scoped ENNReal Topology

variable {S : ShortRange} {m : ℝ}

/-! ## A. How small the density has to be -/

/-- What the pairs cost per atom and per density in the wave of the gas, when an atom finds at least the
share `β` of the cube without the others. -/
noncomputable def pairPrice (m : ℝ) (S : ShortRange) (η β ρ : ℝ) : ℝ :=
  ℏ ^ 2 / (2 * m) * ((1 + η) * (4 * Real.pi * ((1 / (1 - 4 * η)) ^ 2 * S.scatteringLength) /
    (β - ρ * pairVolume S η) + ρ * (slopeMass S η / (β - ρ * pairVolume S η)) ^ 2))

/-- For a dilute gas the price is `g/2`. -/
lemma exists_pairPrice_le (m : ℝ) (S : ShortRange) {ε : ℝ} (hε : 0 < ε) : ∃ η : ℝ, 0 < η ∧ 4 * η < 1 ∧ ∃ ρ₀ > 0,
    ∀ ρ, 0 ≤ ρ → ρ ≤ ρ₀ → ρ * pairVolume S η < (1 - 2 * η) ^ 3 ∧
      pairPrice m S η ((1 - 2 * η) ^ 3) ρ ≤ pairCoupling m S / 2 + ε := by
  -- first `η`
  have h1 : ContinuousAt (fun η : ℝ => ℏ ^ 2 / (2 * m) * ((1 + η) *
      (4 * Real.pi * ((1 / (1 - 4 * η)) ^ 2 * S.scatteringLength) / (1 - 2 * η) ^ 3))) 0 := by
    have hd : Continuous fun η : ℝ => 1 - 4 * η := by fun_prop
    have hd2 : Continuous fun η : ℝ => (1 - 2 * η) ^ 3 := by fun_prop
    have hd3 : Continuous fun η : ℝ => 1 + η := by fun_prop
    have h0 : (1 - 2 * (0 : ℝ)) ^ 3 ≠ 0 := by rw [mul_zero, sub_zero, one_pow]; exact one_ne_zero
    exact continuousAt_const.mul (hd3.continuousAt.mul ((continuousAt_const.mul
      (((continuousAt_const.div hd.continuousAt (by norm_num)).pow 2).mul continuousAt_const)).div
        hd2.continuousAt h0))
  have h2 := h1.tendsto
  rw [show ℏ ^ 2 / (2 * m) * ((1 + 0) * (4 * Real.pi * ((1 / (1 - 4 * 0)) ^ 2 * S.scatteringLength) /
      (1 - 2 * 0) ^ 3)) = pairCoupling m S / 2 by rw [pairCoupling]; norm_num; ring] at h2
  obtain ⟨η, ⟨hη, hη2⟩, hη0⟩ := (((h2.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).and
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).filter_mono nhdsWithin_le_nhds
      |>.and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  have hη0 : 0 < η := hη0
  refine ⟨η, hη0, by linarith, ?_⟩
  -- then the density
  have hβ : 0 < (1 - 2 * η) ^ 3 := pow_pos (by linarith) 3
  have hr : Continuous fun ρ : ℝ => (1 - 2 * η) ^ 3 - ρ * pairVolume S η := by fun_prop
  have hr0 : (1 - 2 * η) ^ 3 - 0 * pairVolume S η ≠ 0 := by rw [zero_mul, sub_zero]; exact hβ.ne'
  have h3 : ContinuousAt (fun ρ => pairPrice m S η ((1 - 2 * η) ^ 3) ρ) 0 := by
    unfold pairPrice
    exact continuousAt_const.mul (continuousAt_const.mul ((continuousAt_const.div hr.continuousAt hr0).add
      (continuousAt_id.mul ((continuousAt_const.div hr.continuousAt hr0).pow 2))))
  have h4 := h3.tendsto
  have h5 : pairPrice m S η ((1 - 2 * η) ^ 3) 0 < pairCoupling m S / 2 + ε := by
    simpa [pairPrice] using hη
  have h6 := hr.tendsto 0
  obtain ⟨r, hr1, hr2⟩ := Metric.eventually_nhds_iff.1 ((h4.eventually (gt_mem_nhds h5)).and
    (h6.eventually (lt_mem_nhds (by rw [zero_mul, sub_zero]; exact hβ))))
  refine ⟨r / 2, by positivity, fun ρ h0 hρ => ?_⟩
  obtain ⟨h7, h8⟩ := hr2 (y := ρ) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]; linarith)
  exact ⟨by linarith, h7.le⟩

/-- `gasPrice` in terms of the density. -/
lemma gasPrice_eq {η D β ρ N L : ℝ} (hL : 0 < L) (hN : N = ρ * L ^ 3) (hβ : 0 < β - ρ * pairVolume S η) :
    ℏ ^ 2 / (2 * m) * gasPrice S η η D (L ^ 3 * (β - ρ * pairVolume S η)) N =
      ℏ ^ 2 / (2 * m) * ((1 + η⁻¹) * (D / (L ^ 3 * (β - ρ * pairVolume S η)))) +
        ρ * pairPrice m S η β ρ := by
  rw [gasPrice, pairPrice, hN]
  have h1 := hβ.ne'
  field_simp

/-- **A wave of one atom gives a bound on the energy of the gas.** -/
lemma exists_gasWave_energy {N : ℕ} {L η β D : ℝ} {χ : Pos 3 → ℝ} (hm : 0 < m)
    (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r) (hη : 0 < η) (hη4 : 4 * η < 1) (hχ : ContDiff ℝ 1 χ)
    (h0 : ∀ x, 0 ≤ χ x) (h1 : ∀ x, χ x ≤ 1) (hL : 0 < L) (hI : β * L ^ 3 ≤ ∫ x in cube L, χ x ^ 2)
    (hD : ∫ x in cube L, gradSq (fun y => (χ y : ℂ)) x ≤ D)
    (hβ : N / L ^ 3 * pairVolume S η < β) :
    0 < ∫ X in boxes (Fin N) L, ‖gasWave S η χ X‖ ^ 2 ∧
      boxEnergy m S L (gasWave (ι := Fin N) S η χ) / ∫ X in boxes (Fin N) L, ‖gasWave S η χ X‖ ^ 2 ≤
        N * (ℏ ^ 2 / (2 * m) * ((1 + η⁻¹) * (D / (L ^ 3 * (β - N / L ^ 3 * pairVolume S η)))) +
          N / L ^ 3 * pairPrice m S η β (N / L ^ 3)) := by
  have hL3 : 0 < L ^ 3 := by positivity
  have hN : (N : ℝ) = N / L ^ 3 * L ^ 3 := by field_simp
  have hJ : 0 < L ^ 3 * (β - N / L ^ 3 * pairVolume S η) := mul_pos hL3 (sub_pos.2 hβ)
  have hJN : L ^ 3 * (β - N / L ^ 3 * pairVolume S η) ≤
      (∫ x in cube L, χ x ^ 2) - Fintype.card (Fin N) * pairVolume S η := by
    rw [Fintype.card_fin]
    have : L ^ 3 * (N / L ^ 3 * pairVolume S η) = N * pairVolume S η := by field_simp
    rw [mul_sub, this]
    linarith
  have h2 := gasWave_norm_pos (ι := Fin N) S hU hη hη4 hχ h0 h1 hJ hJN hL
  have h3 := gasWave_energy_le (ι := Fin N) S hU hη hη4 hχ h0 h1 hm hη hJ hJN
  refine ⟨h2, (div_le_iff₀ h2).2 (h3.trans (mul_le_mul_of_nonneg_right ?_ h2.le))⟩
  rw [← gasPrice_eq hL hN (sub_pos.2 hβ), Fintype.card_fin, mul_left_comm]
  have hh : 0 ≤ ℏ ^ 2 / (2 * m) := by positivity
  unfold gasPrice
  gcongr

/-! ## B. Walls that put no condition on the wave -/

lemma gradSq_const (c : ℝ) (x : Pos 3) : gradSq (fun _ => (c : ℂ)) x = 0 := by
  simp [gradSq, partialD]

/-- **The bound from above.** For every `ε > 0` there is a density `ρ₀` such that the lowest energy of `N`
bosons at a density `ρ = N/L³ ≤ ρ₀` is at most `(g/2 + ε) ρ N`, for every number of atoms. -/
theorem boxGround_dilute_le (hm : 0 < m) (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ₀ > 0, ∀ N : ℕ, ∀ L : ℝ, 0 < L → N / L ^ 3 ≤ ρ₀ → (boxEnergies m S N L).Nonempty ∧
      boxGround m S N L ≤ (pairCoupling m S / 2 + ε) * (N / L ^ 3 * N) := by
  obtain ⟨η, hη, hη4, ρ₀, hρ₀, h⟩ := exists_pairPrice_le m S hε
  refine ⟨ρ₀, hρ₀, fun N L hL hρ => ?_⟩
  obtain ⟨h1, h2⟩ := h (N / L ^ 3) (by positivity) hρ
  have hβ1 : (1 - 2 * η) ^ 3 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  obtain ⟨h3, h4⟩ := exists_gasWave_energy (m := m) (N := N) (χ := fun _ => 1) (D := 0) hm hU hη hη4
    contDiff_const (fun _ => zero_le_one) (fun _ => le_rfl) hL (by
      simp only [one_pow, setIntegral_const, smul_eq_mul, mul_one, Measure.real, volume_cube L hL.le]
      rw [ENNReal.toReal_ofReal (by positivity)]
      exact mul_le_of_le_one_left (by positivity) hβ1) (by simp only [gradSq_const, integral_zero, le_refl]) h1
  have hmem := div_mem_boxEnergies (m := m) (isWave_gasWave (ι := Fin N) S hU hη hη4 contDiff_const)
    (fun σ X => gasWave_symm S σ X) h3
  refine ⟨⟨_, hmem⟩, (csInf_le (bddBelow_boxEnergies hm hU) hmem).trans (h4.trans ?_)⟩
  rw [zero_div, mul_zero, mul_zero, zero_add]
  calc (N : ℝ) * (N / L ^ 3 * pairPrice m S η ((1 - 2 * η) ^ 3) (N / L ^ 3))
      = pairPrice m S η ((1 - 2 * η) ^ 3) (N / L ^ 3) * (N / L ^ 3 * N) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by positivity)

/-- The bound from below, for the lowest energy. -/
lemma boxGround_dilute_ge (hm : 0 < m) (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ₀ > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ L : ℝ, 0 < L → N / L ^ 3 ≤ ρ₀ → (boxEnergies m S N L).Nonempty →
      (pairCoupling m S / 2 - ε) * (N / L ^ 3 * N) ≤ boxGround m S N L := by
  have ha : 0 ≤ S.scatteringLength := S.core_nonneg.trans (S.core_le_scatteringLength hU)
  have hg : 0 ≤ pairCoupling m S / 2 := by unfold pairCoupling; positivity
  obtain ⟨ρ₀, hρ₀, N₀, h⟩ := dilute_gas_ge hm hU (θ := ε / (pairCoupling m S / 2 + 1)) (by positivity)
  refine ⟨ρ₀, hρ₀, N₀, fun N hN L hL hρ hne => le_csInf hne ?_⟩
  rintro _ ⟨Ψ, hΨ, _, h1, rfl⟩
  have h2 := h N hN L hL hρ Ψ hΨ
  rw [h1, mul_one] at h2
  refine le_trans ?_ h2
  have h3 : ε / (pairCoupling m S / 2 + 1) * (pairCoupling m S / 2) ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  calc (pairCoupling m S / 2 - ε) * (N / L ^ 3 * N)
      ≤ (pairCoupling m S / 2 - ε / (pairCoupling m S / 2 + 1) * (pairCoupling m S / 2)) *
          (N / L ^ 3 * N) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

/-- **The energy of a dilute Bose gas** (Lieb and Yngvason 1998). For every repulsive potential of short
range, of any strength and with or without a hard core, and every `ε > 0`, there is a density `ρ₀` such
that the lowest energy `E₀` of `N` bosons in a cube at a density `ρ = N/L³ ≤ ρ₀` obeys
`|E₀/(ρN) - g/2| ≤ ε` with `g = 4πħ²a/m`. The density `ρ₀` does not depend on the number of atoms, which
only has to be larger than some `N₀`. -/
theorem dilute_gas_energy (hm : 0 < m) (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ₀ > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ L : ℝ, 0 < L → N / L ^ 3 ≤ ρ₀ →
      |boxGround m S N L / (N / L ^ 3 * N) - pairCoupling m S / 2| ≤ ε := by
  obtain ⟨ρ₁, h1, h2⟩ := boxGround_dilute_le hm hU hε
  obtain ⟨ρ₂, h3, N₀, h4⟩ := boxGround_dilute_ge hm hU hε
  refine ⟨min ρ₁ ρ₂, lt_min h1 h3, max N₀ 1, fun N hN L hL hρ => ?_⟩
  have hN1 : 0 < N := (le_max_right _ _).trans hN
  obtain ⟨h5, h6⟩ := h2 N L hL (hρ.trans (min_le_left _ _))
  have h7 := h4 N ((le_max_left _ _).trans hN) L hL (hρ.trans (min_le_right _ _)) h5
  have hp : 0 < (N : ℝ) / L ^ 3 * N := by positivity
  rw [abs_le]
  constructor
  · linarith [(le_div_iff₀ hp).2 h7]
  · linarith [(div_le_iff₀ hp).2 h6]

/-- **The same as a limit**: along any sequence of gases with more and more atoms and a density that tends
to zero, `E₀/(ρN) → g/2`. -/
theorem tendsto_dilute_gas (hm : 0 < m) (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r) {N : ℕ → ℕ} {L : ℕ → ℝ}
    (hN : Tendsto N atTop atTop) (hL : ∀ k, 0 < L k)
    (hρ : Tendsto (fun k => (N k : ℝ) / L k ^ 3) atTop (𝓝 0)) :
    Tendsto (fun k => boxGround m S (N k) (L k) / (N k / L k ^ 3 * N k)) atTop
      (𝓝 (pairCoupling m S / 2)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨ρ₀, h1, N₀, h2⟩ := dilute_gas_energy hm hU (half_pos hε)
  filter_upwards [hN.eventually (eventually_ge_atTop N₀), hρ.eventually (gt_mem_nhds h1)] with k h3 h4
  rw [Real.dist_eq]
  exact (h2 _ h3 _ (hL k) h4.le).trans_lt (half_lt_self hε)

/-! ## C. Waves that vanish at the walls -/

/-- The cube without its walls. -/
def openCube (ℓ : ℝ) : Set (Pos 3) := Set.univ.pi fun _ => Set.Ioo 0 ℓ

/-- The energies of `N` bosons in the cube of side `ℓ` in waves that are zero as soon as one atom is at a
wall or outside. -/
def wallEnergies (m : ℝ) (S : ShortRange) (N : ℕ) (ℓ : ℝ) : Set ℝ :=
  {E | ∃ Ψ : (Fin N → Pos 3) → ℂ, IsWave S Ψ ∧ (∀ (σ : Equiv.Perm (Fin N)) X, Ψ (X ∘ σ) = Ψ X) ∧
    (∀ X i, X i ∉ openCube ℓ → Ψ X = 0) ∧ ∫ X in boxes (Fin N) ℓ, ‖Ψ X‖ ^ 2 = 1 ∧ boxEnergy m S ℓ Ψ = E}

/-- **The lowest energy of `N` bosons in a cube with hard walls**, as an infimum. -/
noncomputable def wallGround (m : ℝ) (S : ShortRange) (N : ℕ) (ℓ : ℝ) : ℝ := sInf (wallEnergies m S N ℓ)

lemma wallEnergies_subset (m : ℝ) (S : ShortRange) (N : ℕ) (ℓ : ℝ) :
    wallEnergies m S N ℓ ⊆ boxEnergies m S N ℓ := by
  rintro E ⟨Ψ, h1, h2, _, h3, h4⟩
  exact ⟨Ψ, h1, h2, h3, h4⟩

/-- Hard walls cost energy. -/
lemma boxGround_le_wallGround {N : ℕ} {ℓ : ℝ} (hm : 0 < m) (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r)
    (hne : (wallEnergies m S N ℓ).Nonempty) : boxGround m S N ℓ ≤ wallGround m S N ℓ :=
  csInf_le_csInf (bddBelow_boxEnergies hm hU) hne (wallEnergies_subset m S N ℓ)

/-- A wave of one atom in a cube of side one that vanishes at the walls and is one farther than `η` from
them. -/
lemma exists_wallWave {η : ℝ} (hη : 0 < η) : ∃ χ : Pos 3 → ℝ, ContDiff ℝ 1 χ ∧ (∀ x, 0 ≤ χ x) ∧
    (∀ x, χ x ≤ 1) ∧ (∀ x ∉ openCube 1, χ x = 0) ∧
      ∀ x ∈ Set.univ.pi fun _ : Fin 3 => Set.Icc η (1 - η), χ x = 1 := by
  have h1 : IsClosed (openCube 1)ᶜ := (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo).isClosed_compl
  have h2 : IsClosed (Set.univ.pi fun _ : Fin 3 => Set.Icc η (1 - η)) := isClosed_set_pi fun _ _ => isClosed_Icc
  have h3 : Disjoint (openCube 1)ᶜ (Set.univ.pi fun _ : Fin 3 => Set.Icc η (1 - η)) := by
    refine Set.disjoint_left.2 fun x hx hx2 => hx fun a _ => ?_
    have := hx2 a (Set.mem_univ a)
    exact ⟨hη.trans_le this.1, this.2.trans_lt (by linarith)⟩
  obtain ⟨χ, h4, h5, h6, h7⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n := 1) h1 h2 h3
  have h8 : ∀ x, χ x ∈ Set.Icc 0 1 := fun x => h5 (Set.mem_range_self x)
  exact ⟨χ, h4, fun x => (h8 x).1, fun x => (h8 x).2, fun x hx => (h6 x).1 hx, fun x hx => (h7 x).1 hx⟩

/-- The gradient of a wave that is stretched by the factor `L`. -/
lemma gradSq_stretch {χ : Pos 3 → ℝ} (hχ : ContDiff ℝ 1 χ) (L : ℝ) (x : Pos 3) :
    gradSq (fun y => ((χ (L⁻¹ • y) : ℝ) : ℂ)) x = (L⁻¹) ^ 2 * gradSq (fun y => (χ y : ℂ)) (L⁻¹ • x) := by
  have h1 : HasFDerivAt (fun y : Pos 3 => χ (L⁻¹ • y))
      ((fderiv ℝ χ (L⁻¹ • x)).comp (L⁻¹ • ContinuousLinearMap.id ℝ (Pos 3))) x :=
    (hχ.differentiable one_ne_zero _).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul L⁻¹)
  simp only [gradSq]
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [partialD_ofReal h1.differentiableAt, partialD_ofReal (hχ.differentiable one_ne_zero _), h1.fderiv]
  simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, ContinuousLinearMap.id_apply, map_smul,
    smul_eq_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

/-- **The bound from above with hard walls.** Here the number of atoms has to be large, and how large
depends on the density: the walls cost each atom an energy of the order `ħ²/mL²`. -/
theorem wallGround_dilute_le (hm : 0 < m) (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ L : ℝ, 0 < L → N / L ^ 3 = ρ →
      (wallEnergies m S N L).Nonempty ∧
        wallGround m S N L ≤ (pairCoupling m S / 2 + ε) * (ρ * N) := by
  obtain ⟨η, hη, hη4, ρ₀, hρ₀, h⟩ := exists_pairPrice_le m S (half_pos hε)
  obtain ⟨χ, c1, c2, c3, c4, c5⟩ := exists_wallWave hη
  obtain ⟨C, hC⟩ := (isCompact_cube (ℓ := 1)).exists_bound_of_continuousOn
    (continuous_gradSq_ofReal c1).continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 fun _ _ => ⟨le_rfl, zero_le_one⟩)
  refine ⟨ρ₀, hρ₀, fun ρ hρ0 hρ => ?_⟩
  obtain ⟨h1, h2⟩ := h ρ hρ0.le hρ
  set κ := (1 - 2 * η) ^ 3 - ρ * pairVolume S η with hκ
  have hκ0 : 0 < κ := sub_pos.2 h1
  set Q := ℏ ^ 2 / (2 * m) * ((1 + η⁻¹) * (C / κ)) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set B := max 1 (Q / (ε / 2 * ρ)) with hB
  have hB1 : 1 ≤ B := le_max_left _ _
  refine ⟨⌈ρ * B ^ 3⌉₊, fun N hN L hL hNL => ?_⟩
  have hL3 : 0 < L ^ 3 := by positivity
  have hBL : B ≤ L := by
    refine le_of_pow_le_pow_left₀ three_ne_zero hL.le ?_
    have h3 : ρ * B ^ 3 ≤ N := Nat.ceil_le.1 hN
    rw [← hNL, div_mul_eq_mul_div, div_le_iff₀ hL3] at h3
    have hN0 : (0 : ℝ) < N := by
      have := hNL ▸ hρ0
      exact (div_pos_iff_of_pos_right hL3).1 this
    exact le_of_mul_le_mul_left h3 hN0
  -- the wave of one atom, stretched to the cube
  have d1 : ContDiff ℝ 1 fun x : Pos 3 => χ (L⁻¹ • x) := c1.comp (contDiff_const_smul L⁻¹)
  have hscale : ∀ x ∈ cube L, L⁻¹ • x ∈ cube 1 := fun x hx a _ => by
    have h3 := hx a (Set.mem_univ a)
    simp only [Pi.smul_apply, smul_eq_mul]
    exact ⟨mul_nonneg (inv_nonneg.2 hL.le) h3.1, by rw [inv_mul_le_iff₀ hL, mul_one]; exact h3.2⟩
  have hI : (1 - 2 * η) ^ 3 * L ^ 3 ≤ ∫ x in cube L, χ (L⁻¹ • x) ^ 2 := by
    set T : Set (Pos 3) := Set.univ.pi fun _ : Fin 3 => Set.Icc (η * L) ((1 - η) * L) with hT
    have hTm : MeasurableSet T := MeasurableSet.univ_pi fun _ => measurableSet_Icc
    have hTs : T ⊆ cube L := fun x hx a ha => by
      have h3 := hx a ha
      exact ⟨(by positivity : 0 ≤ η * L).trans h3.1, h3.2.trans (by nlinarith)⟩
    have hTv : volume.real T = (1 - 2 * η) ^ 3 * L ^ 3 := by
      rw [Measure.real, hT, volume_pi, Measure.pi_pi]
      simp only [Real.volume_Icc, prod_const, card_univ, Fintype.card_fin]
      rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (by nlinarith)]
      ring
    have hc : Continuous fun x : Pos 3 => χ (L⁻¹ • x) ^ 2 := d1.continuous.pow 2
    calc (1 - 2 * η) ^ 3 * L ^ 3 = ∫ x in T, χ (L⁻¹ • x) ^ 2 := by
          rw [← hTv, setIntegral_congr_fun hTm (g := fun _ => (1 : ℝ)) fun x hx => ?_]
          · simp
          · have h3 : χ (L⁻¹ • x) = 1 := c5 _ fun a ha => by
              have h4 := hx a ha
              simp only [Pi.smul_apply, smul_eq_mul]
              rw [Set.mem_Icc, le_inv_mul_iff₀ hL, inv_mul_le_iff₀ hL, mul_comm L, mul_comm L]
              exact h4
            simp only [h3, one_pow]
      _ ≤ _ := setIntegral_mono_set (hc.continuousOn.integrableOn_compact isCompact_cube)
          (ae_of_all _ fun x => sq_nonneg _) (ae_of_all _ hTs)
  have hD : ∫ x in cube L, gradSq (fun y => ((χ (L⁻¹ • y) : ℝ) : ℂ)) x ≤ C * L := by
    have h3 : ∀ x ∈ cube L, gradSq (fun y => ((χ (L⁻¹ • y) : ℝ) : ℂ)) x ≤ (L⁻¹) ^ 2 * C := fun x hx => by
      rw [gradSq_stretch c1]
      exact mul_le_mul_of_nonneg_left ((Real.le_norm_self _).trans (hC _ (hscale x hx))) (sq_nonneg _)
    calc ∫ x in cube L, gradSq (fun y => ((χ (L⁻¹ • y) : ℝ) : ℂ)) x ≤ ∫ _ in cube L, (L⁻¹) ^ 2 * C :=
          setIntegral_mono_on ((continuous_gradSq_ofReal d1).continuousOn.integrableOn_compact
            isCompact_cube) (integrableOn_const (isCompact_cube.measure_lt_top.ne)) measurableSet_cube h3
      _ = C * L := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, volume_cube L hL.le,
            ENNReal.toReal_ofReal hL3.le]
          field_simp
  obtain ⟨h3, h4⟩ := exists_gasWave_energy (m := m) (N := N) hm hU hη hη4 d1 (fun x => c2 _)
    (fun x => c3 _) hL hI hD (by rw [hNL]; exact h1)
  have hw := isWave_gasWave (ι := Fin N) S hU hη hη4 d1
  -- normalise
  set Φ : (Fin N → Pos 3) → ℂ := gasWave S η fun x => χ (L⁻¹ • x) with hΦ
  set n := ∫ X in boxes (Fin N) L, ‖Φ X‖ ^ 2 with hn
  have hΦ0 : ∀ X i, X i ∉ openCube L → Φ X = 0 := fun X i hi => by
    have h5 : χ (L⁻¹ • X i) = 0 := c4 _ fun h5 => hi fun a ha => by
      have h6 := h5 a ha
      simp only [Pi.smul_apply, smul_eq_mul, Set.mem_Ioo] at h6
      rw [inv_mul_lt_iff₀ hL, mul_one] at h6
      exact ⟨(pos_iff_pos_of_mul_pos h6.1).1 (inv_pos.2 hL), h6.2⟩
    rw [hΦ, gasWave, prod_eq_zero (mem_univ i) h5, zero_mul, Complex.ofReal_zero]
  have hc : ‖(((√n)⁻¹ : ℝ) : ℂ)‖ ^ 2 = n⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt h3.le]
  have hmem : boxEnergy m S L Φ / n ∈ wallEnergies m S N L := by
    refine ⟨fun X => (((√n)⁻¹ : ℝ) : ℂ) * Φ X, hw.const_mul _,
      fun σ X => by simp only [hΦ, gasWave_symm S σ X], fun X i hi => by simp only [hΦ0 X i hi, mul_zero],
      ?_, ?_⟩
    · simp only [norm_mul, mul_pow, hc]
      rw [integral_const_mul, inv_mul_cancel₀ h3.ne']
    · rw [boxEnergy_const_mul hw, hc, div_eq_inv_mul]
  have hbdd : BddBelow (wallEnergies m S N L) :=
    (bddBelow_boxEnergies hm hU).mono (wallEnergies_subset m S N L)
  refine ⟨⟨_, hmem⟩, (csInf_le hbdd hmem).trans (h4.trans ?_)⟩
  rw [hNL, ← hκ]
  -- the walls
  have h5 : ℏ ^ 2 / (2 * m) * ((1 + η⁻¹) * (C * L / (L ^ 3 * κ))) ≤ ε / 2 * ρ := by
    have h6 : ℏ ^ 2 / (2 * m) * ((1 + η⁻¹) * (C * L / (L ^ 3 * κ))) = Q / L ^ 2 := by
      rw [hQ]; field_simp
    rw [h6, div_le_iff₀ (by positivity)]
    have h7 : Q ≤ B * (ε / 2 * ρ) := by
      rw [← div_le_iff₀ (by positivity)]; exact le_max_right _ _
    have h8 : B ≤ L ^ 2 := hBL.trans (by nlinarith)
    calc Q ≤ B * (ε / 2 * ρ) := h7
      _ ≤ L ^ 2 * (ε / 2 * ρ) := by gcongr
      _ = _ := by ring
  calc (N : ℝ) * (ℏ ^ 2 / (2 * m) * ((1 + η⁻¹) * (C * L / (L ^ 3 * κ))) +
        ρ * pairPrice m S η ((1 - 2 * η) ^ 3) ρ)
      ≤ N * (ε / 2 * ρ + ρ * (pairCoupling m S / 2 + ε / 2)) := by gcongr
    _ = _ := by ring

/-- **The energy of a dilute Bose gas with hard walls.** For every `ε > 0` there is a density `ρ₀` such
that at every density `ρ ≤ ρ₀` a large enough gas has `|E₀/(ρN) - g/2| ≤ ε`, with `g = 4πħ²a/m`, where
`E₀` is the lowest energy in waves that vanish at the walls. The required number of atoms can depend on `ρ`. -/
theorem dilute_gas_energy_walls (hm : 0 < m) (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ L : ℝ, 0 < L → N / L ^ 3 = ρ →
      |wallGround m S N L / (ρ * N) - pairCoupling m S / 2| ≤ ε := by
  obtain ⟨ρ₁, h1, h2⟩ := wallGround_dilute_le hm hU hε
  obtain ⟨ρ₂, h3, N₂, h4⟩ := boxGround_dilute_ge hm hU hε
  refine ⟨min ρ₁ ρ₂, lt_min h1 h3, fun ρ hρ0 hρ => ?_⟩
  obtain ⟨N₁, h5⟩ := h2 ρ hρ0 (hρ.trans (min_le_left _ _))
  refine ⟨max (max N₁ N₂) 1, fun N hN L hL hNL => ?_⟩
  have hN1 : 0 < N := (le_max_right _ _).trans hN
  have hN2 := (le_max_left _ _).trans hN
  obtain ⟨h6, h7⟩ := h5 N ((le_max_left _ _).trans hN2) L hL hNL
  have h8 := h4 N ((le_max_right _ _).trans hN2) L hL (hNL.le.trans (hρ.trans (min_le_right _ _)))
    (h6.mono (wallEnergies_subset m S N L))
  rw [hNL] at h8
  have h9 := h8.trans (boxGround_le_wallGround hm hU h6)
  have hp : 0 < ρ * N := by positivity
  rw [abs_le]
  constructor
  · linarith [(le_div_iff₀ hp).2 h9]
  · linarith [(div_le_iff₀ hp).2 h7]

end PhyslibColdAtoms.DiluteGas
