/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.DiluteGas.TrapCells
import PhyslibColdAtoms.DiluteGas.GasEnergy
import PhyslibColdAtoms.DiluteGas.GasLimit

/-!
# The energy of a trapped gas from below

## Overview

`N` atoms are in a trap of the size `L = λN`, so that `Na/L` stays fixed while `N` grows. Let `φ` be the
wave of the condensate, a positive solution of `-Δφ + wφ + 2cφ³ = νφ` with `∫φ² = 1` and `c = 4πa/λ`, all in
units of `ħ²/2m`. This file proves that every wave of the gas has at least the energy

  `(N/L²) (ν - c∫φ⁴ - ε)`

for every `ε > 0`, once `N` is large enough.

## Idea

`trapped_ge` is used with cells of side `ℓ`, `ℓ³ = K L³/N`. A cell then holds about `K φ²` atoms, a large
number, while `ℓ/L → 0`, so that `φ` hardly changes in it. With `k = K φ²` in each cell the pairs give
`2cφ²` at each atom, which cancels the same term in the potential that is left, and `-c∫φ⁴` in all.

## Key results

* `exists_group_bound` : small groups in a large cell.
* `IsCondensate` : the wave of the condensate. `GroundState` proves that there is one.
* `trap_lower` : **the bound above.**
* `trap_lower_far` : the same with half of the kinetic energy, relative to the condensate, of the atoms that are far
  from all others on top.

## References

* E. H. Lieb, R. Seiringer, J. Yngvason, Phys. Rev. A 61, 043602 (2000).
-/

namespace PhyslibColdAtoms.DiluteGas

open MeasureTheory Finset Function Filter
open ManyAtoms (Pos gradSq partialD)
open Scattering (ShortRange Space3)
open scoped Topology

variable {S : ShortRange}

/-! ## A. Small groups in a large cell -/

/-- In a large enough cell, every group of at most `p` atoms has nearly the energy of its pairs. Half of the
kinetic energy is not needed where an atom is farther from all others than a small share `r` of the side. -/
lemma exists_group_bound (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r) (p : ℕ) {θ σ : ℝ} (hθ : 0 < θ)
    (hσ : 0 < σ) : ∃ r > 0, r < σ ∧ ∃ ℓ₀ > 0, ∀ ℓ ≥ ℓ₀, ∀ (N : ℕ) (A : Finset (Fin N)), A.card ≤ p → ∀ Y : (A → Pos 3) → ℂ, IsWave S Y →
      4 * Real.pi * S.scatteringLength / ℓ ^ 3 * (1 - θ) * (A.card * (A.card - 1)) *
        ∫ Z in boxes A ℓ, ‖Y Z‖ ^ 2 ≤ ∫ Z in boxes A ℓ, ∑ i, partDensity S (1 / 2) (r * ℓ) Y i Z := by
  have ha := scatteringLength_nonneg S hU
  have hc : Continuous fun t : ℝ => (1 - t) * 1 * ((1 - 2 * t) ^ 3 - ((p : ℝ) - 2) * (4 / 3 * Real.pi * t ^ 3)) := by
    fun_prop
  have hc2 : Continuous fun t : ℝ => (1 - 2 * t) ^ 3 - ((p : ℝ) - 2) * (4 / 3 * Real.pi * t ^ 3) := by
    fun_prop
  have h1 := hc.tendsto 0
  have h1' := hc2.tendsto 0
  norm_num at h1 h1'
  obtain ⟨t, ⟨⟨⟨ht, ht3⟩, ht2⟩, htσ⟩, ht0⟩ := (((((h1.eventually (lt_mem_nhds (by linarith : 1 - θ < 1))).and
    (h1'.eventually (lt_mem_nhds one_pos))).and
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and (gt_mem_nhds hσ)).filter_mono nhdsWithin_le_nhds
        |>.and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  have ht0 : 0 < t := ht0
  have ht : 1 - θ < (1 - t) * 1 * ((1 - 2 * t) ^ 3 - ((p : ℝ) - 2) * (4 / 3 * Real.pi * t ^ 3)) := by
    rw [mul_one]; exact ht
  have hδ := tendsto_price (S.range) (3 * S.scatteringLength * p) ht0
  have h3 : Tendsto (fun ℓ : ℝ => (1 - t) * (1 - 3 * S.scatteringLength * p * ℓ ^ 2 /
      (t * ((t * ℓ) ^ 3 - S.range ^ 3))) *
        ((1 - 2 * t) ^ 3 - ((p : ℝ) - 2) * (4 / 3 * Real.pi * t ^ 3))) atTop
      (𝓝 ((1 - t) * (1 - 0) * ((1 - 2 * t) ^ 3 - ((p : ℝ) - 2) * (4 / 3 * Real.pi * t ^ 3)))) :=
    ((hδ.const_sub 1).const_mul _).mul_const _
  rw [sub_zero] at h3
  have hR : ∀ᶠ ℓ : ℝ in atTop, S.range < t * ℓ :=
    (tendsto_id.const_mul_atTop ht0).eventually (eventually_gt_atTop S.range)
  obtain ⟨ℓ₀, hℓ₀⟩ := eventually_atTop.1 ((h3.eventually (lt_mem_nhds ht)).and
    ((hδ.eventually (gt_mem_nhds one_pos)).and hR))
  refine ⟨t, ht0, htσ, max ℓ₀ 1, by positivity, fun ℓ hℓ N A hA Y hY => ?_⟩
  have hℓ0 : 0 < ℓ := zero_lt_one.trans_le ((le_max_right _ _).trans hℓ)
  obtain ⟨h4, h5, h6⟩ := hℓ₀ ℓ ((le_max_left _ _).trans hℓ)
  have e1 : 2 * (t * ℓ) / ℓ = 2 * t := by field_simp
  have e2 : t * ℓ / ℓ = t := by field_simp
  have h8 := small_group_ge (p := p) hU h6 (by nlinarith : 2 * (t * ℓ) ≤ ℓ) ht0 (by linarith) h5.le
    (by rw [e1, e2]; exact ht3.le) (d := 1 / 2) (by norm_num) (by linarith) A hA Y hY
  refine le_trans ?_ h8
  have hn : 0 ≤ (A.card : ℝ) * (A.card - 1) := by
    rcases Nat.eq_zero_or_pos A.card with h9 | h9
    · simp [h9]
    · have : (1 : ℝ) ≤ A.card := by exact_mod_cast h9
      exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
    (by positivity)) hn) (integral_nonneg fun Z => sq_nonneg _)
  rw [lossFactor, e1, e2]
  exact h4.le

/-! ## B. A sum over cells is an integral -/

/-- A function that is constant on each cell and there below `f` has a smaller integral. -/
lemma sum_cells_le {ℓ : ℝ} (hℓ : 0 < ℓ) {M : ℕ} (s₀ : Pos 3) {f : Pos 3 → ℝ} (hf : Integrable f)
    (h0 : ∀ x, 0 ≤ f x) {v : (Fin 3 → Fin M) → ℝ}
    (hv : ∀ z x, x - (corner ℓ z - s₀) ∈ cube ℓ → v z ≤ f x) : ℓ ^ 3 * ∑ z, v z ≤ ∫ x, f x := by
  set P : (Fin 3 → Fin M) → Set (Pos 3) := fun z =>
    Set.univ.pi fun a => Set.Ico ((z a : ℝ) * ℓ - s₀ a) ((z a : ℝ) * ℓ - s₀ a + ℓ) with hP
  have hPm : ∀ z, MeasurableSet (P z) := fun z => MeasurableSet.univ_pi fun a => measurableSet_Ico
  have hPv : ∀ z, volume (P z) = ENNReal.ofReal (ℓ ^ 3) := fun z => by
    rw [hP, volume_pi, Measure.pi_pi]
    simp only [Real.volume_Ico, add_sub_cancel_left, prod_const, card_univ, Fintype.card_fin]
    rw [ENNReal.ofReal_pow hℓ.le]
  have hPd : Pairwise (Disjoint on P) := fun z z' hzz => by
    refine Set.disjoint_left.2 fun x hx hx' => hzz ?_
    ext a : 1
    have h4 := hx a (Set.mem_univ a)
    have h5 := hx' a (Set.mem_univ a)
    simp only [Set.mem_Ico] at h4 h5
    have h6 : (z a : ℝ) < z' a + 1 := by
      have : (z a : ℝ) * ℓ < (z' a + 1) * ℓ := by linarith
      exact lt_of_mul_lt_mul_right this hℓ.le
    have h7 : (z' a : ℝ) < z a + 1 := by
      have : (z' a : ℝ) * ℓ < (z a + 1) * ℓ := by linarith
      exact lt_of_mul_lt_mul_right this hℓ.le
    have h8 : (z a : ℕ) < z' a + 1 := by exact_mod_cast h6
    have h9 : (z' a : ℕ) < z a + 1 := by exact_mod_cast h7
    omega
  have h1 : ∀ z, ℓ ^ 3 * v z ≤ ∫ x in P z, f x := fun z => by
    have h2 : ∫ _ in P z, v z = ℓ ^ 3 * v z := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, hPv, ENNReal.toReal_ofReal (by positivity)]
    rw [← h2]
    refine setIntegral_mono_on (integrableOn_const (by rw [hPv]; exact ENNReal.ofReal_ne_top))
      hf.integrableOn (hPm z) fun x hx => hv z x fun a _ => ?_
    have h3 := hx a (Set.mem_univ a)
    simp only [Set.mem_Ico] at h3
    simp only [Pi.sub_apply, corner]
    exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
  rw [mul_sum]
  refine (sum_le_sum fun z _ => h1 z).trans ?_
  rw [← integral_biUnion_finset univ (fun z _ => hPm z) (fun z _ z' _ h => hPd h) fun z _ => hf.integrableOn]
  exact setIntegral_le_integral hf (ae_of_all _ h0)

/-! ## C. The condensate -/

/-- `φ` is the wave of a condensate in the potential `w`, with the coupling `c`, in units of `ħ²/2m`:
a positive solution of `-Δφ + wφ + 2cφ³ = νφ` with `∫φ² = 1` that vanishes at infinity. -/
structure IsCondensate (w : Pos 3 → ℝ) (c ν : ℝ) (φ : Pos 3 → ℝ) : Prop where
  smooth : ContDiff ℝ 2 φ
  potential : Continuous w
  pos : ∀ x, 0 < φ x
  eqn : ∀ x, -lapR φ x + w x * φ x + 2 * c * φ x ^ 3 = ν * φ x
  norm : ∫ x, φ x ^ 2 = 1
  decay : Tendsto φ (cocompact (Pos 3)) (𝓝 0)

namespace IsCondensate

variable {w : Pos 3 → ℝ} {c ν : ℝ} {φ : Pos 3 → ℝ} (h : IsCondensate w c ν φ)
include h

lemma eqn_div (x : Pos 3) : w x - lapR φ x / φ x = ν - 2 * c * φ x ^ 2 := by
  have h1 := h.eqn x
  have h2 := (h.pos x).ne'
  field_simp
  linear_combination h1

lemma exists_bound : ∃ B, 0 < B ∧ ∀ x, φ x ≤ B := by
  obtain ⟨K, hK, hK1⟩ := Filter.mem_cocompact.1 (h.decay.eventually (gt_mem_nhds one_pos))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn h.smooth.continuous.continuousOn
  refine ⟨max C 1, by positivity, fun x => ?_⟩
  by_cases hx : x ∈ K
  · exact ((Real.le_norm_self _).trans (hC x hx)).trans (le_max_left _ _)
  · exact (hK1 hx).le.trans (le_max_right _ _)

lemma integrable_sq : Integrable fun x => φ x ^ 2 := by
  by_contra h1
  have := h.norm
  rw [integral_undef h1] at this
  exact zero_ne_one this

lemma integrable_four : Integrable fun x => φ x ^ 4 := by
  obtain ⟨B, hB, hφ⟩ := h.exists_bound
  refine (h.integrable_sq.const_mul (B ^ 2)).mono' (h.smooth.continuous.pow 4).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  have := pow_le_pow_left₀ (h.pos x).le (hφ x) 2
  rw [Real.norm_of_nonneg (by positivity)]
  nlinarith [sq_nonneg (φ x)]

/-- `φ²` is uniformly continuous. -/
lemma exists_modulus {ω : ℝ} (hω : 0 < ω) : ∃ ρ > 0, ∀ x y : Pos 3, ‖x - y‖ ≤ ρ → |φ x ^ 2 - φ y ^ 2| ≤ ω := by
  have h1 : Tendsto (fun x => φ x ^ 2) (cocompact (Pos 3)) (𝓝 0) := by simpa using h.decay.pow 2
  have h2 := (h.smooth.continuous.pow 2).uniformContinuous_of_tendsto_cocompact h1
  obtain ⟨ρ, hρ, h3⟩ := Metric.uniformContinuous_iff.1 h2 ω hω
  refine ⟨ρ / 2, by positivity, fun x y hxy => ?_⟩
  have := h3 (a := x) (b := y) (by rw [dist_eq_norm]; linarith)
  rw [Real.dist_eq] at this
  exact this.le

end IsCondensate

/-- The derivative of a stretched function. -/
lemma fderiv_stretch {g : Pos 3 → ℝ} (hg : Differentiable ℝ g) (k r : ℝ) (x v : Pos 3) :
    fderiv ℝ (fun y => k * g (r • y)) x v = k * r * fderiv ℝ g (r • x) v := by
  have h1 : HasFDerivAt (fun y : Pos 3 => g (r • y))
      ((fderiv ℝ g (r • x)).comp (r • ContinuousLinearMap.id ℝ (Pos 3))) x :=
    (hg _).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul r)
  rw [(h1.const_mul k).fderiv]
  simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, ContinuousLinearMap.id_apply, map_smul,
    smul_eq_mul]
  ring

/-- `ΔΦ` of a stretched function. -/
lemma lapR_stretch {φ : Pos 3 → ℝ} (hφ : ContDiff ℝ 2 φ) (k r : ℝ) (x : Pos 3) :
    lapR (fun y => k * φ (r • y)) x = r ^ 2 * (k * lapR φ (r • x)) := by
  rw [lapR, lapR, mul_sum, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  have h1 : (fun y => fderiv ℝ (fun y => k * φ (r • y)) y (Pi.single a 1)) =
      fun y => (k * r) * (fun z => fderiv ℝ φ z (Pi.single a 1)) (r • y) :=
    funext fun y => fderiv_stretch (hφ.differentiable two_ne_zero) k r y _
  rw [h1, fderiv_stretch ((contDiff_slope hφ a).differentiable one_ne_zero)]
  ring

/-- The equation of the condensate, for the trap that is stretched by the factor `L`. -/
lemma IsCondensate.eqn_stretch {w : Pos 3 → ℝ} {c ν : ℝ} {φ : Pos 3 → ℝ} (h : IsCondensate w c ν φ) {k : ℝ}
    (hk : k ≠ 0) (r : ℝ) (x : Pos 3) :
    r ^ 2 * w (r • x) - lapR (fun y => k * φ (r • y)) x / (k * φ (r • x)) =
      r ^ 2 * (ν - 2 * c * φ (r • x) ^ 2) := by
  rw [lapR_stretch h.smooth, ← h.eqn_div]
  have := (h.pos (r • x)).ne'
  field_simp

/-- The integral of a stretched function. -/
lemma integral_stretch (g : Pos 3 → ℝ) {L : ℝ} (hL : 0 < L) :
    ∫ x, g (L⁻¹ • x) = L ^ 3 * ∫ x, g x := by
  rw [Measure.integral_comp_smul]
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, smul_eq_mul]
  rw [abs_of_nonneg (by positivity)]
  congr 1
  field_simp

/-! ## D. The bound from below -/

/-- The weights in a cell with a density well above its variation. -/
lemma ratio_pow_ge {t ω g : ℝ} {p : ℕ} (ht : 0 < t) (ht1 : t ≤ 1) (hp : 1 ≤ p) (hω : 0 < ω)
    (hω2 : 2 * ω * p = t ^ 2) (hg : t ≤ g - ω) : 1 - t ≤ ((g - ω) / (g + ω)) ^ p := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hs1 : 0 < g + ω := by linarith
  have h2 : (g - ω) / (g + ω) = 1 + -(2 * ω / (g + ω)) := by field_simp; ring
  have h3 : 2 * ω / (g + ω) ≤ t / p := by
    rw [div_le_div_iff₀ hs1 (by positivity), hω2, sq]
    exact mul_le_mul_of_nonneg_left (by linarith) ht.le
  have h5 : t / p ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  rw [h2]
  refine le_trans ?_ (one_add_mul_le_pow (by linarith) p)
  have h6 : (p : ℝ) * (2 * ω / (g + ω)) ≤ t := by
    calc (p : ℝ) * (2 * ω / (g + ω)) ≤ p * (t / p) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = t := by field_simp
  linarith

/-- The potential that is left and the pairs, in a cell with a density `f` near `g`. -/
lemma cell_potential_ge {t ω g f c ν G : ℝ} (ht : 0 < t) (ht1 : t ≤ 1 / 2) (hω : 0 < ω) (hc : 0 ≤ c)
    (hg : g ≤ G) (hf : f ≤ g + ω) (hgt : t ≤ g - ω) :
    ν - (4 * c * (t * G + ω) + 2 * c * (t + 2 * ω) + c * t) ≤
      ν - 2 * c * f + t * c * (1 - t) * (1 - t) * (2 * (1 / t * (g - ω)) - 1) := by
  have e1 : t * c * (1 - t) * (1 - t) * (2 * (1 / t * (g - ω)) - 1) =
      2 * c * ((1 - t) ^ 2 * (g - ω)) - c * (t * (1 - t) ^ 2) := by field_simp
  have h1 : (1 - 2 * t) * (g - ω) ≤ (1 - t) ^ 2 * (g - ω) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  have h2 : t * (1 - t) ^ 2 ≤ t := mul_le_of_le_one_right ht.le (by nlinarith)
  have h3 : t * (g - ω) ≤ t * G := mul_le_mul_of_nonneg_left (by linarith) ht.le
  have h4 : f - (1 - t) ^ 2 * (g - ω) ≤ 2 * (t * G + ω) := by linarith
  have h5 := mul_le_mul_of_nonneg_left h4 hc
  have h6 := mul_le_mul_of_nonneg_left h2 hc
  have h7 : 0 ≤ c * (t + 2 * ω) := by positivity
  rw [e1]
  linarith

/-- The same in a cell with a low density. -/
lemma cell_potential_ge' {t ω g f c ν G : ℝ} (ht : 0 < t) (ht1 : t ≤ 1 / 2) (hω : 0 < ω) (hc : 0 ≤ c)
    (hG : 0 ≤ G) (hf : f ≤ g + ω) (hgt : g - ω < t) :
    ν - (4 * c * (t * G + ω) + 2 * c * (t + 2 * ω) + c * t) ≤
      ν - 2 * c * f + t * c * (1 - t) * (1 - t) * (2 * 0 - 1) := by
  have h2 : t * (1 - t) ^ 2 ≤ t := mul_le_of_le_one_right ht.le (by nlinarith)
  have h6 := mul_le_mul_of_nonneg_left h2 hc
  have h4 := mul_le_mul_of_nonneg_left (by linarith : f ≤ t + 2 * ω) hc
  have h7 : 0 ≤ c * (t * G + ω) := by positivity
  linarith

/-- The bound for cells of side `ℓ` with `t ℓ³ = L³/N`, before the limit. -/
lemma trap_lower_step (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r) {c : ℝ} (hc0 : 0 ≤ c) {w φ : Pos 3 → ℝ} {ν : ℝ}
    (h : IsCondensate w c ν φ) {t ω B ℓ L R : ℝ} (ht0 : 0 < t) (ht2 : t ≤ 1 / 2) (hω0 : 0 < ω)
    (hφB2 : ∀ x, φ x ^ 2 ≤ B ^ 2) {p N : ℕ} (hp : 0 < p) (hωp : 2 * ω * p = t ^ 2)
    (hpB : 2 * (1 / t * B ^ 2) ≤ p) (hL0 : 0 < L) (hℓ0 : 0 < ℓ) (hℓN : t * ℓ ^ 3 * N = L ^ 3)
    (hβ1 : 4 * Real.pi * S.scatteringLength / ℓ ^ 3 = t * c * L⁻¹ ^ 2)
    (hmod : ∀ x y : Pos 3, ‖x - y‖ ≤ L⁻¹ * ℓ → |φ x ^ 2 - φ y ^ 2| ≤ ω)
    (hgroup : ∀ A : Finset (Fin N), A.card ≤ p → ∀ Y : (A → Pos 3) → ℂ, IsWave S Y →
      4 * Real.pi * S.scatteringLength / ℓ ^ 3 * (1 - t) * (A.card * (A.card - 1)) *
        ∫ Z in boxes A ℓ, ‖Y Z‖ ^ 2 ≤ ∫ Z in boxes A ℓ, ∑ i, partDensity S (1 / 2) R Y i Z)
    {Ψ : (Fin N → Pos 3) → ℂ} (hΨ : IsWave S Ψ) (hcs : HasCompactSupport Ψ) :
    N * (ν - c * (∫ x, φ x ^ 4) - (4 * c * (t * B ^ 2 + ω) + 2 * c * (t + 2 * ω) + c * t)) *
        (∫ X, ‖Ψ X‖ ^ 2) + L ^ 2 * (1 / 2 * ∫ X, allIn (fun x => φ (L⁻¹ • x)) X ^ 2 *
          farDensity R (quot (fun x => φ (L⁻¹ • x)) Ψ) X) ≤
      L ^ 2 * ∫ X, ∑ i, (atomDensity S Ψ i X + (L⁻¹ ^ 2 * w (L⁻¹ • X i)) * ‖Ψ X‖ ^ 2) := by
  set Q := ∫ x, φ x ^ 4 with hQ
  have hN0 : (0 : ℝ) < N := by
    rcases Nat.eq_zero_or_pos N with h1 | h1
    · rw [h1, Nat.cast_zero, mul_zero] at hℓN
      exact absurd hℓN.symm (pow_pos hL0 3).ne'
    · exact_mod_cast h1
  -- the cells
  obtain ⟨R₁, hR⟩ := hcs.isCompact.isBounded.exists_norm_le
  set M := ⌈2 * max R₁ 0 / ℓ⌉₊ with hM
  have hMR : 2 * max R₁ 0 ≤ M * ℓ := (div_le_iff₀ hℓ0).1 (Nat.le_ceil _)
  set s₀ : Pos 3 := fun _ => M * ℓ / 2 with hs₀
  have hs : ∀ X, (∃ i, X i + s₀ ∉ cube (M * ℓ)) → Ψ X = 0 := fun X ⟨i, hi⟩ => by
    by_contra hX
    refine hi fun a _ => ?_
    have h1 : ‖X‖ ≤ max R₁ 0 := (hR X (subset_tsupport _ hX)).trans (le_max_left _ _)
    have h2 := abs_le.1 ((norm_le_pi_norm (X i) a).trans ((norm_le_pi_norm X i).trans h1))
    simp only [Pi.add_apply, hs₀, Set.mem_Icc]
    constructor <;> linarith [h2.1, h2.2]
  set y : (Fin 3 → Fin M) → Pos 3 := fun z => corner ℓ z - s₀ with hy
  set g : (Fin 3 → Fin M) → ℝ := fun z => φ (L⁻¹ • y z) ^ 2 with hg
  have hcell : ∀ z x, x - y z ∈ cube ℓ → |φ (L⁻¹ • x) ^ 2 - g z| ≤ ω := fun z x hx => by
    refine hmod _ _ ?_
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (pi_norm_le_iff_of_nonneg hℓ0.le).2 fun a => ?_
    have := hx a (Set.mem_univ a)
    rw [Real.norm_of_nonneg this.1]
    exact this.2
  set k : (Fin 3 → Fin M) → ℝ := fun z => if t ≤ g z - ω then 1 / t * (g z - ω) else 0 with hk
  -- units
  set β := 4 * Real.pi * S.scatteringLength / ℓ ^ 3 with hβ
  have hβ0 : 0 ≤ β := by rw [hβ1]; positivity
  have key := trapped_ge (W := fun x => L⁻¹ ^ 2 * w (L⁻¹ • x)) (Φ := fun x => 1 * φ (L⁻¹ • x)) hU
    (d := 1 / 2) (R := R) (by norm_num) (by norm_num)
    (contDiff_const.mul (h.smooth.comp (contDiff_const_smul L⁻¹)))
    (fun x => mul_pos one_pos (h.pos _)) (continuous_const.mul (h.potential.comp (continuous_const_smul L⁻¹)))
    hΨ hcs hℓ0 (s₀ := s₀) hs (κ := β * (1 - t)) (τ := 1 - t) (p := p)
    (e := L⁻¹ ^ 2 * (ν - (4 * c * (t * B ^ 2 + ω) + 2 * c * (t + 2 * ω) + c * t)))
    (k := k) (mul_nonneg hβ0 (by linarith)) (by linarith) hp ?_ ?_ ?_ hgroup
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left key (sq_nonneg L))
    have hn : 0 ≤ ∫ X, ‖Ψ X‖ ^ 2 := integral_nonneg fun X => sq_nonneg _
    simp only [one_mul]
    rw [mul_add (L ^ 2) (_ * _) (1 / 2 * _), ← mul_assoc (L ^ 2) _ (∫ X, ‖Ψ X‖ ^ 2)]
    refine add_le_add (mul_le_mul_of_nonneg_right ?_ hn) le_rfl
    -- the sum over the cells
    have h1 : ℓ ^ 3 * ∑ z, k z ^ 2 ≤ ∫ x, (1 / t) ^ 2 * φ (L⁻¹ • x) ^ 4 := by
      have hi : Integrable fun x => φ (L⁻¹ • x) ^ 4 :=
        h.integrable_four.comp_smul (inv_ne_zero hL0.ne')
      refine sum_cells_le hℓ0 s₀ (hi.const_mul _) (fun x => by positivity) fun z x hx => ?_
      simp only [hk]
      split_ifs with h1
      · have h2 := (abs_le.1 (hcell z x hx)).1
        have h3 : (g z - ω) ^ 2 ≤ (φ (L⁻¹ • x) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 2
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_left (h3.trans_eq ?_) (sq_nonneg _)
        ring
      · rw [zero_pow two_ne_zero]
        positivity
    rw [integral_const_mul, integral_stretch (fun x => φ x ^ 4) hL0, ← hQ] at h1
    have h2 : β * ∑ z, k z ^ 2 ≤ c * L⁻¹ ^ 2 * (N * Q) := by
      have h3 : ∑ z, k z ^ 2 ≤ 1 / t * (N * Q) := by
        refine le_of_mul_le_mul_left (h1.trans (le_of_eq ?_)) (by positivity : 0 < ℓ ^ 3)
        rw [← hℓN]
        field_simp
      rw [hβ1]
      refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_of_eq ?_)
      field_simp
    have h4 : β * (1 - t) * (1 - t) * ∑ z, k z ^ 2 ≤ c * L⁻¹ ^ 2 * (N * Q) := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun z _ => sq_nonneg _)) h2
      rw [mul_assoc]
      exact mul_le_of_le_one_right hβ0 (by nlinarith)
    have h6 := mul_le_mul_of_nonneg_left h4 (sq_nonneg L)
    have e1 : L ^ 2 * (c * L⁻¹ ^ 2 * (N * Q)) = N * (c * Q) := by field_simp
    have e2 : ∀ z : ℝ, L ^ 2 * (N * (L⁻¹ ^ 2 * z)) = N * z := fun z => by field_simp
    rw [e1] at h6
    rw [Fintype.card_fin, mul_sub (L ^ 2), e2]
    linarith
  · intro z
    simp only [hk]
    split_ifs
    · refine le_trans ?_ hpB
      have : 1 / t * (g z - ω) ≤ 1 / t * B ^ 2 :=
        mul_le_mul_of_nonneg_left (by linarith [hφB2 (L⁻¹ • y z)]) (by positivity)
      linarith
    · simp
  · intro z
    simp only [hk]
    split_ifs with h1
    · refine Or.inr ⟨g z - ω, g z + ω, by linarith, fun x hx => ?_, ?_⟩
      · have := abs_le.1 (hcell z x hx)
        simp only [one_mul]
        constructor
        · linarith [this.1]
        · linarith [this.2]
      · exact ratio_pow_ge ht0 (by linarith) hp hω0 hωp h1
    · exact Or.inl rfl
  · intro z x hx
    have h1 := (abs_le.1 (hcell z x hx)).2
    have h2 := h.eqn_stretch one_ne_zero L⁻¹ x
    rw [h2, hβ1, show ∀ u : ℝ, t * c * L⁻¹ ^ 2 * (1 - t) * (1 - t) * u =
      L⁻¹ ^ 2 * (t * c * (1 - t) * (1 - t) * u) from fun u => by ring, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    simp only [hk]
    split_ifs with h3
    · exact cell_potential_ge ht0 ht2 hω0 hc0 (hφB2 _) (by linarith) h3
    · exact cell_potential_ge' ht0 ht2 hω0 hc0 (sq_nonneg _) (by linarith) (not_le.1 h3)

/-- The balls about all atoms with a radius that is a small share of the side of a cell fill a small part
of the trap. -/
lemma balls_le {r η t N lam ℓ : ℝ} (h0 : 0 < r) (h1 : r < 1) (h2 : r < η * t) (ht : 0 < t) (hN : 0 ≤ N)
    (hlam : 0 ≤ lam) (hℓ : ℓ ^ 3 = 1 / t * lam ^ 3 * N ^ 2) : N * (r * ℓ) ^ 3 ≤ η * (lam * N) ^ 3 := by
  have h3 : r ^ 3 ≤ η * t := by
    have h4 : r ^ 3 ≤ r := by simpa using pow_le_pow_of_le_one h0.le h1.le (show 1 ≤ 3 by norm_num)
    linarith
  calc N * (r * ℓ) ^ 3 = r ^ 3 * (1 / t * (lam * N) ^ 3) := by rw [mul_pow, hℓ]; ring
    _ ≤ η * t * (1 / t * (lam * N) ^ 3) := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = _ := by field_simp

/-- **The energy of a trapped gas from below, and what is left over.** Half of the kinetic energy that the
atoms have, relative to the condensate, when they are farther than `R` from all others comes on top of the
bound. The balls of radius `R` about all atoms fill as small a part `η` of the trap as one likes. The trap has the size `L = λN`, so that `Na/L = a/λ` is fixed.
Then every wave of the gas has at least the energy `N (ν - c∫φ⁴ - ε)`, in units of `ħ²/2mL²`, once there are
enough atoms. -/
theorem trap_lower_far (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r) {lam : ℝ} (hlam : 0 < lam) {w φ : Pos 3 → ℝ} {ν : ℝ}
    (h : IsCondensate w (4 * Real.pi * S.scatteringLength / lam) ν φ) {ε η : ℝ} (hε : 0 < ε)
    (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ R > 0, N * R ^ 3 ≤ η * (lam * N) ^ 3 ∧
      ∀ Ψ : (Fin N → Pos 3) → ℂ, IsWave S Ψ → HasCompactSupport Ψ →
      N * (ν - 4 * Real.pi * S.scatteringLength / lam * (∫ x, φ x ^ 4) - ε) * (∫ X, ‖Ψ X‖ ^ 2) +
          (lam * N) ^ 2 * (1 / 2 * ∫ X, allIn (fun x => φ ((lam * N)⁻¹ • x)) X ^ 2 *
            farDensity R (quot (fun x => φ ((lam * N)⁻¹ • x)) Ψ) X) ≤
        (lam * N) ^ 2 * ∫ X, ∑ i, (atomDensity S Ψ i X +
          ((lam * N)⁻¹ ^ 2 * w ((lam * N)⁻¹ • X i)) * ‖Ψ X‖ ^ 2) := by
  have ha := scatteringLength_nonneg S hU
  set c := 4 * Real.pi * S.scatteringLength / lam with hc
  have hc0 : 0 ≤ c := by positivity
  obtain ⟨B, hB, hφB⟩ := h.exists_bound
  have hφB2 : ∀ x, φ x ^ 2 ≤ B ^ 2 := fun x => pow_le_pow_left₀ (h.pos x).le (hφB x) 2
  -- the small parameter
  set t := min (1 / 2) (ε / (c * (4 * B ^ 2 + 11) + 1)) with ht
  have ht0 : 0 < t := by positivity
  have ht2 : t ≤ 1 / 2 := min_le_left _ _
  have htε : t * (c * (4 * B ^ 2 + 11)) ≤ ε := by
    have h1 : t ≤ ε / (c * (4 * B ^ 2 + 11) + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  set p := ⌈2 * (1 / t * B ^ 2)⌉₊ + 1 with hp
  have hp1 : (1 : ℝ) ≤ p := by rw [hp]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈2 * (1 / t * B ^ 2)⌉₊]
  have hpB : 2 * (1 / t * B ^ 2) ≤ p := by
    rw [hp]; push_cast; linarith [Nat.le_ceil (2 * (1 / t * B ^ 2))]
  set ω := t ^ 2 / (2 * p) with hω
  have hω0 : 0 < ω := by positivity
  have hωp : 2 * ω * p = t ^ 2 := by rw [hω]; field_simp
  have hωt : ω ≤ t := by
    rw [hω, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨ρ, hρ, hmod⟩ := h.exists_modulus hω0
  obtain ⟨r, hr0, hr, ℓ₀, hℓ₀, hgroup⟩ := exists_group_bound hU p ht0
    (lt_min one_pos (mul_pos hη ht0) : 0 < min 1 (η * t))
  refine ⟨⌈max 1 (max (1 / t / ρ ^ 3) (ℓ₀ ^ 3 / (1 / t * lam ^ 3)))⌉₊, fun N hN => ?_⟩
  have hN' := Nat.ceil_le.1 hN
  have hN1 : (1 : ℝ) ≤ N := (le_max_left _ _).trans hN'
  have hN2 : 1 / t ≤ N * ρ ^ 3 := by
    have := ((le_max_left _ _).trans (le_max_right _ _)).trans hN'
    rwa [div_le_iff₀ (by positivity)] at this
  have hN3 : ℓ₀ ^ 3 ≤ N * (1 / t * lam ^ 3) := by
    have := ((le_max_right _ _).trans (le_max_right _ _)).trans hN'
    rwa [div_le_iff₀ (by positivity)] at this
  have hN0 : (0 : ℝ) < N := by linarith
  set L := lam * N with hL
  have hL0 : 0 < L := by positivity
  -- the size of a cell
  set ℓ := (1 / t * lam ^ 3 * (N : ℝ) ^ 2) ^ (1 / 3 : ℝ) with hℓ
  have hℓ0 : 0 < ℓ := by positivity
  have hℓ3 : ℓ ^ 3 = 1 / t * lam ^ 3 * (N : ℝ) ^ 2 := by
    rw [hℓ, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hℓ1 : ℓ₀ ≤ ℓ := by
    refine le_of_pow_le_pow_left₀ three_ne_zero hℓ0.le ?_
    rw [hℓ3]
    refine hN3.trans ?_
    have h1 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / t * lam ^ 3)]
  have hℓ2 : L⁻¹ * ℓ ≤ ρ := by
    rw [inv_mul_le_iff₀ hL0]
    refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) ?_
    rw [hℓ3, hL]
    nlinarith [mul_le_mul_of_nonneg_left hN2 (by positivity : 0 ≤ lam ^ 3 * (N : ℝ) ^ 2)]
  refine ⟨r * ℓ, by positivity, ?_, fun Ψ hΨ hcs => ?_⟩
  · exact balls_le hr0 (hr.trans_le (min_le_left _ _)) (hr.trans_le (min_le_right _ _)) ht0 hN0.le hlam.le
      (by rw [hℓ3])
  have hs := trap_lower_step hU hc0 h ht0 ht2 hω0 hφB2 (Nat.succ_pos _) hωp hpB hL0 hℓ0
    (by rw [hℓ3, hL]; field_simp) (by rw [hℓ3, hc, hL]; field_simp)
    (fun x y hxy => hmod x y (hxy.trans hℓ2)) (hgroup ℓ hℓ1 N) hΨ hcs
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sub_le_sub_left ?_ _) hN0.le) (integral_nonneg fun X => sq_nonneg _)) le_rfl) hs
  refine le_trans ?_ htε
  have := mul_le_mul_of_nonneg_left hωt hc0
  linarith

/-- **The energy of a trapped gas from below.** The trap has the size `L = λN`, so that `Na/L = a/λ` is fixed.
Then every wave of the gas has at least the energy `N (ν - c∫φ⁴ - ε)`, in units of `ħ²/2mL²`, once there are
enough atoms. -/
theorem trap_lower (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r) {lam : ℝ} (hlam : 0 < lam) {w φ : Pos 3 → ℝ} {ν : ℝ}
    (h : IsCondensate w (4 * Real.pi * S.scatteringLength / lam) ν φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ Ψ : (Fin N → Pos 3) → ℂ, IsWave S Ψ → HasCompactSupport Ψ →
      N * (ν - 4 * Real.pi * S.scatteringLength / lam * (∫ x, φ x ^ 4) - ε) * ∫ X, ‖Ψ X‖ ^ 2 ≤
        (lam * N) ^ 2 * ∫ X, ∑ i, (atomDensity S Ψ i X +
          ((lam * N)⁻¹ ^ 2 * w ((lam * N)⁻¹ • X i)) * ‖Ψ X‖ ^ 2) := by
  obtain ⟨N₀, h1⟩ := trap_lower_far hU hlam h hε one_pos
  refine ⟨N₀, fun N hN Ψ hΨ hcs => ?_⟩
  obtain ⟨R, -, -, h2⟩ := h1 N hN
  refine le_trans (le_add_of_nonneg_right ?_) (h2 Ψ hΨ hcs)
  exact mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (integral_nonneg fun X =>
    mul_nonneg (sq_nonneg _) (farDensity_nonneg _ _ X)))

end PhyslibColdAtoms.DiluteGas
