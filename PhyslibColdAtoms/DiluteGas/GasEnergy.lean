/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.DiluteGas.GasCells

/-!
# A dilute gas has at least the energy of the coupling `4πħ²a/m`

## Overview

Any number `N` of atoms at the density `ρ = N/L³`, in a cube of side `L`, repel each other by a potential
of short range and any strength, or with a hard core. With the coupling `g = 4πħ²a/m` of two atoms, their
energy is at least

  `(g/2) ρ N (1 - small)`,

where the error is small when the density is small. The error does not grow with the number of atoms.
This is the lower half of the theorem of Lieb and Yngvason (1998) on the energy of the dilute Bose gas. It
holds for every wave of the `N` atoms, with or without symmetry under exchange.

The other half, a wave of a large gas that comes this close to `(g/2)ρN`, is in `GasTrial`, and both are
joined in `GasLimit`.

## Key results

* `gasEnergy_ge` : the bound with all its errors.
* `dilute_gas_ge` : **for every `θ > 0`, a gas that is dilute enough has at least `(1-θ)(g/2)ρN`.**

## References

* E. H. Lieb, J. Yngvason, Phys. Rev. Lett. 80, 2504 (1998).
-/

namespace PhyslibColdAtoms.DiluteGas

open MeasureTheory Finset Function Filter Constants
open ManyAtoms (Pos)
open Scattering (ShortRange Space3)
open scoped ENNReal Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ShortRange} {ℓ : ℝ}

omit [Fintype ι] in
/-- **A group of at most `p` atoms in a cube**, with one factor for all sizes of the group. -/
lemma small_group_ge (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r) {R : ℝ} (hR : S.range < R) (hℓ : 2 * R ≤ ℓ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) {p : ℕ}
    (hδ : 3 * S.scatteringLength * p * ℓ ^ 2 / (ε * (R ^ 3 - S.range ^ 3)) ≤ 1)
    (hq : 0 ≤ (1 - 2 * R / ℓ) ^ 3 - ((p : ℝ) - 2) * (4 / 3 * Real.pi * (R / ℓ) ^ 3)) {d : ℝ} (hd0 : 0 ≤ d) (hdε : d ≤ 1 - ε)
    (A : Finset ι) (hA : A.card ≤ p) (Φ : (A → Pos 3) → ℂ) (hΦ : IsWave S Φ) :
    4 * Real.pi * S.scatteringLength / ℓ ^ 3 * lossFactor S ℓ R ε p * (A.card * (A.card - 1)) *
      ∫ Y in boxes A ℓ, ‖Φ Y‖ ^ 2 ≤ ∫ Y in boxes A ℓ, ∑ i, partDensity S d R Φ i Y := by
  have h0 : 0 ≤ S.range := S.core_nonneg.trans S.core_le
  have hR0 : 0 < R := h0.trans_lt hR
  have hℓ0 : 0 < ℓ := by linarith
  have hd := cube_sub_pos h0 hR
  have ha : 0 ≤ S.scatteringLength := S.core_nonneg.trans (S.core_le_scatteringLength hU)
  have hdens : 0 ≤ ∫ Y in boxes A ℓ, ∑ i, partDensity S d R Φ i Y :=
    integral_nonneg fun Y => sum_nonneg fun i _ =>
      partDensity_nonneg hU hΦ (by linarith) R i Y
  rcases Nat.eq_zero_or_pos A.card with hA0 | hA0
  · simpa [hA0] using hdens
  have hAp : (A.card : ℝ) ≤ p := by exact_mod_cast hA
  have hA1 : (1 : ℝ) ≤ A.card := by exact_mod_cast hA0
  have hδA : 3 * S.scatteringLength * A.card * ℓ ^ 2 / (ε * (R ^ 3 - S.range ^ 3)) ≤
      3 * S.scatteringLength * p * ℓ ^ 2 / (ε * (R ^ 3 - S.range ^ 3)) := by gcongr
  have h2 := boxDensity_ge (ι := A) hU hR hℓ hΦ hε hε1 (by
    rw [Fintype.card_coe]; exact hδA.trans hδ) hd0 hdε
  rw [Fintype.card_coe] at h2
  refine le_trans ?_ h2
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
    (by positivity)) (mul_nonneg (by linarith) (by linarith))) (integral_nonneg fun Y => sq_nonneg _)
  refine mul_le_mul (mul_le_mul_of_nonneg_left (sub_le_sub_left hδA 1) (sub_nonneg.2 hε1)) ?_ hq
    (mul_nonneg (sub_nonneg.2 hε1) (sub_nonneg.2 (hδA.trans hδ)))
  refine sub_le_sub_left (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) _

/-- **The energy of a gas in `M³` cells of side `ℓ`.** With `k = N/M³` atoms per cell and `p ≥ 2k`, every
wave of `N` atoms has at least the energy `(g/2) (N/ℓ³) (k - 1)` times the loss factor of `p` atoms in one
cell. In terms of the density `ρ = k/ℓ³` this is `(g/2) ρ N (1 - 1/k)` times that factor. -/
theorem gasEnergy_ge {m : ℝ} (hm : 0 < m) (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r) {Ψ : (ι → Pos 3) → ℂ}
    (hΨ : IsWave S Ψ) {M : ℕ} (hM : 0 < M) {R : ℝ} (hR : S.range < R) (hℓ : 2 * R ≤ ℓ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) {p : ℕ} (hp : 0 < p) (hkp : 2 * (Fintype.card ι / (M : ℝ) ^ 3) ≤ p)
    (hδ : 3 * S.scatteringLength * p * ℓ ^ 2 / (ε * (R ^ 3 - S.range ^ 3)) ≤ 1)
    (hq : 0 ≤ (1 - 2 * R / ℓ) ^ 3 - ((p : ℝ) - 2) * (4 / 3 * Real.pi * (R / ℓ) ^ 3)) :
    pairCoupling m S / 2 * (Fintype.card ι / ℓ ^ 3 * (Fintype.card ι / (M : ℝ) ^ 3 - 1)) *
        lossFactor S ℓ R ε p * ∫ X in boxes ι (M * ℓ), ‖Ψ X‖ ^ 2 ≤ boxEnergy m S (M * ℓ) Ψ := by
  have h0 : 0 ≤ S.range := S.core_nonneg.trans S.core_le
  have hR0 : 0 < R := h0.trans_lt hR
  have hℓ0 : 0 < ℓ := by linarith
  have hd := cube_sub_pos h0 hR
  have ha : 0 ≤ S.scatteringLength := S.core_nonneg.trans (S.core_le_scatteringLength hU)
  have hF : 0 ≤ lossFactor S ℓ R ε p :=
    mul_nonneg (mul_nonneg (sub_nonneg.2 hε1) (sub_nonneg.2 hδ)) hq
  have hκ : 0 ≤ 4 * Real.pi * S.scatteringLength / ℓ ^ 3 * lossFactor S ℓ R ε p := by positivity
  have h1 := gas_ge (ι := ι) hU (R := R) le_rfl zero_le_one hΨ hℓ0 hM hκ hp hkp
    (small_group_ge hU hR hℓ hε hε1 hδ hq le_rfl (sub_nonneg.2 hε1))
  simp only [partDensity_zero] at h1
  rw [boxEnergy_eq m hΨ]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ℏ ^ 2 / (2 * m)))
  rw [pairCoupling]
  ring

/-- A cube that holds between `K` and `8K` atoms per cell. -/
lemma exists_cells {K N : ℕ} (hK : 0 < K) (hN : K ≤ N) : ∃ M : ℕ, 0 < M ∧ K * M ^ 3 ≤ N ∧ N < 8 * K * M ^ 3 := by
  classical
  set M := Nat.findGreatest (fun M => K * M ^ 3 ≤ N) N with hM
  have h1 : K * M ^ 3 ≤ N := Nat.findGreatest_spec (P := fun M => K * M ^ 3 ≤ N) (hK.trans_le hN)
    (by simpa using hN)
  have h2 : 1 ≤ M := Nat.le_findGreatest (hK.trans_le hN) (by simpa using hN)
  refine ⟨M, h2, h1, ?_⟩
  have h3 : N < K * (M + 1) ^ 3 := by
    by_contra h
    push Not at h
    have h4 : M + 1 ≤ N := by
      calc M + 1 ≤ (M + 1) ^ 3 := Nat.le_self_pow three_ne_zero _
        _ ≤ K * (M + 1) ^ 3 := Nat.le_mul_of_pos_left _ hK
        _ ≤ N := h
    have := Nat.le_findGreatest (P := fun M => K * M ^ 3 ≤ N) h4 h
    omega
  calc N < K * (M + 1) ^ 3 := h3
    _ ≤ K * (2 * M) ^ 3 := by gcongr; omega
    _ = 8 * K * M ^ 3 := by ring

/-- **The energy of a dilute gas is at least that of the coupling `g = 4πħ²a/m`.** For every repulsive
potential of short range, of any strength and with or without a hard core, and every `θ > 0`, there is a
density `ρ₀` such that every wave of `N` atoms in a cube at a density `ρ = N/L³ ≤ ρ₀` has at least the
energy `(1-θ) (g/2) ρ N`. The density `ρ₀` does not depend on the number of atoms, which only has to be
larger than some `N₀`. This is the lower half of the theorem of Lieb and Yngvason. -/
theorem dilute_gas_ge {m : ℝ} (hm : 0 < m) (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r) {θ : ℝ} (hθ : 0 < θ) :
    ∃ ρ₀ > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ L : ℝ, 0 < L → N / L ^ 3 ≤ ρ₀ →
      ∀ Ψ : (Fin N → Pos 3) → ℂ, IsWave S Ψ →
        (1 - θ) * (pairCoupling m S / 2 * (N / L ^ 3) * N) * ∫ X in boxes (Fin N) L, ‖Ψ X‖ ^ 2 ≤
          boxEnergy m S L Ψ := by
  have ha : 0 ≤ S.scatteringLength := S.core_nonneg.trans (S.core_le_scatteringLength hU)
  have hg : 0 ≤ pairCoupling m S := by unfold pairCoupling; positivity
  set τ := min (θ / 4) (1 / 4) with hτ
  have hτ0 : 0 < τ := lt_min (by positivity) (by norm_num)
  have hτ1 : τ ≤ 1 / 4 := min_le_right _ _
  have hτθ : 1 - θ ≤ (1 - τ) ^ 3 := by
    have h1 : τ ≤ θ / 4 := min_le_left _ _
    nlinarith [sq_nonneg τ, mul_nonneg hτ0.le (sq_nonneg τ)]
  -- atoms per cell
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / τ)
  have hK0 : (0 : ℝ) < K := (by positivity : (0 : ℝ) < 1 / τ).trans hK
  have hK0' : 0 < K := by exact_mod_cast hK0
  set p := 16 * K with hp
  -- the share `t = ε = R/ℓ`
  have hc : Continuous fun t : ℝ => (1 - t) *
      ((1 - 2 * t) ^ 3 - ((p : ℝ) - 2) * (4 / 3 * Real.pi * t ^ 3)) := by fun_prop
  have h1 := hc.tendsto 0
  simp only [sub_zero, mul_zero, one_mul, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at h1
  obtain ⟨t, ⟨ht, ht2⟩, ht0⟩ := (((h1.eventually (lt_mem_nhds (by linarith : 1 - τ < 1))).and
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).filter_mono nhdsWithin_le_nhds
      |>.and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  have ht0 : 0 < t := ht0
  -- how large the cells have to be
  have h2 := (tendsto_price S.range (3 * S.scatteringLength * p) ht0).eventually (gt_mem_nhds hτ0)
  have h3 : ∀ᶠ ℓ : ℝ in atTop, S.range < t * ℓ :=
    (tendsto_id.const_mul_atTop ht0).eventually (eventually_gt_atTop S.range)
  obtain ⟨ℓ₀, hℓ₀⟩ := eventually_atTop.1 (h2.and (h3.and (eventually_gt_atTop 0)))
  have hℓ₀0 : 0 < ℓ₀ := (hℓ₀ ℓ₀ le_rfl).2.2
  refine ⟨K / ℓ₀ ^ 3, by positivity, K, fun N hN L hL hρ Ψ hΨ => ?_⟩
  obtain ⟨M, hM, hM1, hM2⟩ := exists_cells hK0' hN
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hN0 : (0 : ℝ) < N := hK0.trans_le (by exact_mod_cast hN)
  have hM1' : (K : ℝ) * M ^ 3 ≤ N := by exact_mod_cast hM1
  have hM2' : (N : ℝ) < 8 * K * M ^ 3 := by exact_mod_cast hM2
  set ℓ := L / M with hℓ
  have hℓL : M * ℓ = L := by rw [hℓ]; field_simp
  have hℓ0 : 0 < ℓ := by positivity
  have hℓℓ₀ : ℓ₀ ≤ ℓ := by
    refine le_of_pow_le_pow_left₀ three_ne_zero hℓ0.le ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at hρ
    rw [hℓ, div_pow, le_div_iff₀ (by positivity)]
    have h4 : (K : ℝ) * (ℓ₀ ^ 3 * M ^ 3) ≤ K * L ^ 3 := by
      calc (K : ℝ) * (ℓ₀ ^ 3 * M ^ 3) = K * M ^ 3 * ℓ₀ ^ 3 := by ring
        _ ≤ N * ℓ₀ ^ 3 := by gcongr
        _ ≤ _ := hρ
    exact le_of_mul_le_mul_left h4 hK0
  obtain ⟨h5, h6, -⟩ := hℓ₀ ℓ hℓℓ₀
  have e1 : 2 * (t * ℓ) / ℓ = 2 * t := by field_simp
  have e2 : t * ℓ / ℓ = t := by field_simp
  have hq0 : 0 < (1 - 2 * t) ^ 3 - ((p : ℝ) - 2) * (4 / 3 * Real.pi * t ^ 3) :=
    pos_of_mul_pos_right ((by linarith : (0 : ℝ) < 1 - τ).trans ht) (by linarith)
  have hk : (K : ℝ) ≤ N / (M : ℝ) ^ 3 := (le_div_iff₀ (by positivity)).2 hM1'
  have hk2 : (N : ℝ) / (M : ℝ) ^ 3 < 8 * K := (div_lt_iff₀ (by positivity)).2 hM2'
  have h7 := gasEnergy_ge (ι := Fin N) (ℓ := ℓ) (R := t * ℓ) (ε := t) (p := p) hm hU hΨ hM h6
    (by nlinarith) ht0 (by linarith) (by omega)
    (by rw [Fintype.card_fin, hp]; push_cast; linarith) (h5.le.trans (by linarith))
    (by rw [e1, e2]; exact hq0.le)
  rw [hℓL, Fintype.card_fin] at h7
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun X => sq_nonneg _)) h7
  -- the three small losses
  set k : ℝ := N / (M : ℝ) ^ 3 with hkdef
  have hk0 : 0 < k := hK0.trans_le hk
  have h8 : (1 - τ) * k ≤ k - 1 := by
    have h9 : 1 < τ * K := by rwa [div_lt_iff₀' hτ0] at hK
    have := mul_le_mul_of_nonneg_left hk hτ0.le
    linarith
  have h9 : (1 - τ) * (1 - τ) ≤ lossFactor S ℓ (t * ℓ) t p := by
    rw [lossFactor, e1, e2, mul_right_comm]
    exact mul_le_mul ht.le (by linarith) (by linarith)
      (mul_nonneg (by linarith) hq0.le)
  have e3 : (N : ℝ) / L ^ 3 = k / ℓ ^ 3 := by
    rw [hkdef, ← hℓL]
    field_simp
  rw [e3]
  have h10 : (0 : ℝ) ≤ pairCoupling m S / 2 * (N / ℓ ^ 3) := by positivity
  have h11 : 0 ≤ 1 - τ := by linarith
  calc (1 - θ) * (pairCoupling m S / 2 * (k / ℓ ^ 3) * N)
      = pairCoupling m S / 2 * (N / ℓ ^ 3) * ((1 - θ) * k) := by ring
    _ ≤ pairCoupling m S / 2 * (N / ℓ ^ 3) * ((1 - τ) ^ 3 * k) := by gcongr
    _ = pairCoupling m S / 2 * (N / ℓ ^ 3) * (((1 - τ) * k) * ((1 - τ) * (1 - τ))) := by ring
    _ ≤ pairCoupling m S / 2 * (N / ℓ ^ 3) * ((k - 1) * lossFactor S ℓ (t * ℓ) t p) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h8 h9 (by positivity)
          ((mul_nonneg h11 hk0.le).trans h8)) h10
    _ = _ := by ring

end PhyslibColdAtoms.DiluteGas
