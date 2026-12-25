/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.DiluteGas.Occupation
import PhyslibColdAtoms.DiluteGas.GroundLimit

/-!
# The atoms of a dilute gas in a trap condense

## Overview

`N` atoms with a repulsive interaction of finite range, of any strength and with or without a hard core, are in a trap
of the size `L = λN`. So `Na/L` stays fixed while `N` grows. This file proves that nearly all atoms are in one state of one
atom, the ground state of the Gross-Pitaevskii equation, in every wave whose energy is close enough to the lowest one.

## Idea

Take the condensate out of the wave, `Ψ = ∏φ(xᵢ/L) F`. The lower bound of the energy uses the kinetic energy of `F` only
where an atom is near another one. So half of the rest comes on top of the bound (`trap_lower_far`), and in a wave of
nearly the lowest energy it is small. The atom then hardly moves relative to the condensate outside of small balls about
the others, which fill a small part of the trap, and `cube_hole_le` says that `F` is close to a constant in `xᵢ`.

The number of atoms has to be large, and no number is given for how large. The interaction is not attractive.

## Key results

* `condensation_scaled` : condensation in units of `ħ²/2m`.
* `condensation` : **for a wave of low energy, the share of the condensate is at least `1 - ε`.**
* `exists_condensed_wave` : there are such waves, symmetric under exchange.
* `tendsto_condensate_fraction` : **the share of the condensate tends to one**, with nothing assumed about its state.

## References

* E. H. Lieb, R. Seiringer, *Proof of Bose-Einstein condensation for dilute trapped gases*,
  Phys. Rev. Lett. 88, 170409 (2002).
* E. H. Lieb, R. Seiringer, J. P. Solovej, J. Yngvason, *The Mathematics of the Bose Gas and its Condensation* (2005),
  chapter 7.
-/

namespace PhyslibColdAtoms.DiluteGas

open MeasureTheory Finset Function Filter Constants
open ManyAtoms (Pos gradSq partialD gpEnergy)
open GrossPitaevskii (gpOperator FiniteEnergy IsMinimiser)
open Scattering (ShortRange)
open scoped Topology ENNReal

variable {S : ShortRange}

/-! ## A. What a low energy leaves -/

section Bounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ψ : (ι → Pos 3) → ℂ}

omit [DecidableEq ι] in
lemma integrable_norm_wave (hΨ : IsWave S Ψ) (hc : HasCompactSupport Ψ) : Integrable fun X => ‖Ψ X‖ ^ 2 := by
  simpa using integrable_weight hc (continuous_const (y := (1 : ℝ))) hΨ.contDiff.continuous

lemma integrable_atomDensity (hΨ : IsWave S Ψ) (hc : HasCompactSupport Ψ) (i : ι) :
    Integrable (atomDensity S Ψ i) :=
  (integrable_gradAt hΨ.contDiff hc i).add (integrable_finsetSum _ fun j _ => integrable_repulsion hc hΨ i j)

/-- The kinetic energy relative to the condensate is bounded. -/
lemma kinetic_le (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r) {w φ : Pos 3 → ℝ} {c ν B L : ℝ} (h : IsCondensate w c ν φ)
    (hc0 : 0 ≤ c) (hB : ∀ x, φ x ^ 2 ≤ B) (hL : 0 < L) (hΨ : IsWave S Ψ) (hc : HasCompactSupport Ψ) :
    L ^ 2 * (∫ X, allIn (fun x => φ (L⁻¹ • x)) X ^ 2 * ∑ i, gradAt i (quot (fun x => φ (L⁻¹ • x)) Ψ) X) +
        Fintype.card ι * (ν - 2 * c * B) * (∫ X, ‖Ψ X‖ ^ 2) ≤
      L ^ 2 * ∫ X, ∑ i, (atomDensity S Ψ i X + (L⁻¹ ^ 2 * w (L⁻¹ • X i)) * ‖Ψ X‖ ^ 2) := by
  have hΦ : ContDiff ℝ 2 fun x => φ (L⁻¹ • x) := h.smooth.comp (contDiff_const_smul L⁻¹)
  have hΦ0 : ∀ x, 0 < φ (L⁻¹ • x) := fun x => h.pos _
  have hW : Continuous fun x => L⁻¹ ^ 2 * w (L⁻¹ • x) :=
    continuous_const.mul (h.potential.comp (continuous_const_smul L⁻¹))
  obtain ⟨i1, e1⟩ := integral_trapped_eq hΦ hΦ0 hc hΨ hW
  have hF := isWave_quot hΦ hΦ0 hΨ
  have i2 := integrable_norm_wave hΨ hc
  have cP : Continuous fun X : ι → Pos 3 => allIn (fun x => φ (L⁻¹ • x)) X ^ 2 :=
    (contDiff_allIn (hΦ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))).continuous.pow 2
  have k1 : ∫ X, allIn (fun x => φ (L⁻¹ • x)) X ^ 2 * ∑ i, gradAt i (quot (fun x => φ (L⁻¹ • x)) Ψ) X ≤
      ∫ X, allIn (fun x => φ (L⁻¹ • x)) X ^ 2 * ∑ i, atomDensity S (quot (fun x => φ (L⁻¹ • x)) Ψ) i X := by
    refine integral_mono_of_nonneg (ae_of_all _ fun X => mul_nonneg (sq_nonneg _)
      (sum_nonneg fun i _ => gradAt_nonneg _ i X)) i1 (ae_of_all _ fun X => ?_)
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => atomDensity_ge hU hF i X) (sq_nonneg _)
  have e2 : ∀ x, L⁻¹ ^ 2 * w (L⁻¹ • x) - lapR (fun x => φ (L⁻¹ • x)) x / φ (L⁻¹ • x) =
      L⁻¹ ^ 2 * (ν - 2 * c * φ (L⁻¹ • x) ^ 2) := fun x => by
    simpa only [one_mul] using h.eqn_stretch one_ne_zero L⁻¹ x
  have k2 : L⁻¹ ^ 2 * (Fintype.card ι * (ν - 2 * c * B)) * (∫ X, ‖Ψ X‖ ^ 2) ≤
      ∫ X, ∑ i, (L⁻¹ ^ 2 * w (L⁻¹ • X i) - lapR (fun x => φ (L⁻¹ • x)) (X i) / φ (L⁻¹ • X i)) * ‖Ψ X‖ ^ 2 := by
    rw [← integral_const_mul]
    refine integral_mono (i2.const_mul _) (integrable_finsetSum _ fun i _ => ?_) fun X => ?_
    · have hq : Continuous fun x => L⁻¹ ^ 2 * w (L⁻¹ • x) - lapR (fun x => φ (L⁻¹ • x)) x / φ (L⁻¹ • x) :=
        hW.sub ((continuous_lapR hΦ).div hΦ.continuous fun x => (hΦ0 x).ne')
      exact integrable_weight hc (hq.comp (continuous_apply i)) hΨ.contDiff.continuous
    · simp only [e2]
      have h3 : ∑ _i : ι, L⁻¹ ^ 2 * (ν - 2 * c * B) * ‖Ψ X‖ ^ 2 =
          L⁻¹ ^ 2 * (Fintype.card ι * (ν - 2 * c * B)) * ‖Ψ X‖ ^ 2 := by
        rw [sum_const, card_univ, nsmul_eq_mul]; ring
      rw [← h3]
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (sq_nonneg _)
      have := mul_le_mul_of_nonneg_left (hB (L⁻¹ • X i)) (by positivity : 0 ≤ 2 * c)
      linarith
  rw [e1, mul_add]
  refine add_le_add (mul_le_mul_of_nonneg_left k1 (sq_nonneg _)) ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left k2 (sq_nonneg L))
  field_simp

/-- Few atoms are where the trap is high. -/
lemma tail_le (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r) {w : Pos 3 → ℝ} (hw : Continuous w) (h0 : ∀ x, 0 ≤ w x)
    {D L : ℝ} (hL : 0 < L) {P : Set (Pos 3)} (hP : MeasurableSet P) (hD : ∀ x ∈ P, D ≤ w x)
    (hΨ : IsWave S Ψ) (hc : HasCompactSupport Ψ) :
    D * (∑ i, ∫ X, {X : ι → Pos 3 | L⁻¹ • X i ∈ P}.indicator (fun X => ‖Ψ X‖ ^ 2) X) ≤
      L ^ 2 * ∫ X, ∑ i, (atomDensity S Ψ i X + (L⁻¹ ^ 2 * w (L⁻¹ • X i)) * ‖Ψ X‖ ^ 2) := by
  have i2 := integrable_norm_wave hΨ hc
  have hW : Continuous fun x => L⁻¹ ^ 2 * w (L⁻¹ • x) := continuous_const.mul (hw.comp (continuous_const_smul L⁻¹))
  have i3 : ∀ i, Integrable fun X => (L⁻¹ ^ 2 * w (L⁻¹ • X i)) * ‖Ψ X‖ ^ 2 := fun i =>
    integrable_weight hc (hW.comp (continuous_apply i)) hΨ.contDiff.continuous
  have i4 : ∀ i, Integrable fun X => atomDensity S Ψ i X + (L⁻¹ ^ 2 * w (L⁻¹ • X i)) * ‖Ψ X‖ ^ 2 := fun i =>
    (integrable_atomDensity hΨ hc i).add (i3 i)
  rw [integral_finsetSum _ fun i _ => i4 i, mul_sum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hPm : MeasurableSet {X : ι → Pos 3 | L⁻¹ • X i ∈ P} :=
    (show Measurable fun X : ι → Pos 3 => L⁻¹ • X i by fun_prop) hP
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_mono ((i2.indicator hPm).const_mul D) ((i4 i).const_mul (L ^ 2)) fun X => ?_
  have k1 : 0 ≤ atomDensity S Ψ i X := (gradAt_nonneg Ψ i X).trans (atomDensity_ge hU hΨ i X)
  have k2 : L ^ 2 * (atomDensity S Ψ i X + (L⁻¹ ^ 2 * w (L⁻¹ • X i)) * ‖Ψ X‖ ^ 2) =
      L ^ 2 * atomDensity S Ψ i X + w (L⁻¹ • X i) * ‖Ψ X‖ ^ 2 := by field_simp
  simp only
  rw [k2]
  have k3 := mul_nonneg (sq_nonneg L) k1
  by_cases hX : L⁻¹ • X i ∈ P
  · rw [Set.indicator_of_mem (s := {X : ι → Pos 3 | L⁻¹ • X i ∈ P}) hX]
    have := mul_le_mul_of_nonneg_right (hD _ hX) (sq_nonneg ‖Ψ X‖)
    linarith
  · rw [Set.indicator_of_notMem (s := {X : ι → Pos 3 | L⁻¹ • X i ∈ P}) hX, mul_zero]
    have := mul_nonneg (h0 (L⁻¹ • X i)) (sq_nonneg ‖Ψ X‖)
    linarith

end Bounds

/-! ## B. The choice of the small numbers -/

lemma exists_small {a e : ℝ} (ha : 0 ≤ a) (he : 0 < e) : ∃ x > 0, x ≤ 1 ∧ a * x ≤ e := by
  refine ⟨min 1 (e / (a + 1)), by positivity, min_le_left _ _, ?_⟩
  refine (mul_le_mul_of_nonneg_left (min_le_right _ _) ha).trans ?_
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

lemma exists_division {a e : ℝ} (he : 0 < e) (k : ℝ) :
    ∃ M : ℕ, 0 < M ∧ a * (k / M) ^ 2 ≤ e := by
  obtain ⟨M, hM⟩ := exists_nat_gt (a * k ^ 2 / e)
  refine ⟨M + 1, Nat.succ_pos _, ?_⟩
  have h1 : (1 : ℝ) ≤ (M + 1 : ℕ) := by exact_mod_cast Nat.succ_pos M
  have h2 : a * k ^ 2 ≤ e * (M + 1 : ℕ) := by
    rw [div_lt_iff₀ he] at hM
    push_cast
    nlinarith
  rw [div_pow, mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg he.le (zero_le_one.trans h1))]

/-- The three parts of the atoms outside of the condensate. -/
lemma parts_le {ε D e τ T a₅ q C δ X T₁ F Z : ℝ} (hX : 0 ≤ X) (hD : 0 < D) (hT : 0 ≤ T) (h5 : 0 ≤ a₅) (hq : 0 ≤ q)
    (hDe : 8 * e ≤ ε * D) (hτ : 8 * τ ≤ ε / 4) (hq2 : T * q * C ≤ ε / 4) (hδ : T * a₅ * (4 * δ) ≤ ε / 4)
    (h1 : D * T₁ ≤ e * X) (h2 : F ≤ 4 * δ * X) (h3 : Z ≤ C * X) :
    2 * T₁ + 8 * τ * X + T * (a₅ * F + q * Z) ≤ ε * X := by
  have k1 : 8 * T₁ ≤ ε * X := by
    refine le_of_mul_le_mul_left ?_ hD
    nlinarith [mul_le_mul_of_nonneg_right hDe hX]
  have k2 := mul_le_mul_of_nonneg_right hτ hX
  have k3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hT h5)
  have k4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hT hq)
  have k5 := mul_le_mul_of_nonneg_right hq2 hX
  have k6 := mul_le_mul_of_nonneg_right hδ hX
  nlinarith

/-! ## C. Condensation -/

/-- **Condensation, in units of `ħ²/2m`.** For every `ε > 0` there is a `δ > 0` such that a wave of enough
atoms, whose energy per atom is within `δ` of the lowest one, has at least the share `1 - ε` of all atoms in the
state `φ`. -/
theorem condensation_scaled (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r) {lam : ℝ} (hlam : 0 < lam) {w φ : Pos 3 → ℝ} {ν : ℝ}
    (h : IsCondensate w (4 * Real.pi * S.scatteringLength / lam) ν φ) (h0 : ∀ x, 0 ≤ w x)
    (hinf : Tendsto w (cocompact (Pos 3)) atTop) (hp : Integrable fun x => w x * φ x ^ 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ Ψ : (Fin (n + 1) → Pos 3) → ℂ, IsWave S Ψ → HasCompactSupport Ψ →
      (lam * (n + 1 : ℕ)) ^ 2 * (∫ X, ∑ i, (atomDensity S Ψ i X +
          ((lam * (n + 1 : ℕ))⁻¹ ^ 2 * w ((lam * (n + 1 : ℕ))⁻¹ • X i)) * ‖Ψ X‖ ^ 2)) ≤
        (n + 1 : ℕ) * (ν - 4 * Real.pi * S.scatteringLength / lam * (∫ x, φ x ^ 4) + δ) * (∫ X, ‖Ψ X‖ ^ 2) →
      (1 - ε) * ((n + 1 : ℕ) * ∫ X, ‖Ψ X‖ ^ 2) ≤
        occupation (fun x => (largeState φ (lam * (n + 1 : ℕ)) x : ℂ)) Ψ := by
  have ha := scatteringLength_nonneg S hU
  set c := 4 * Real.pi * S.scatteringLength / lam with hc
  have hc0 : 0 ≤ c := by positivity
  obtain ⟨B₁, hB₁, hφB⟩ := h.exists_bound
  set B := B₁ ^ 2 with hBdef
  have hB : ∀ x, φ x ^ 2 ≤ B := fun x => pow_le_pow_left₀ (h.pos x).le (hφB x) 2
  have hB0 : 0 ≤ B := sq_nonneg _
  set Q := ∫ x, φ x ^ 4 with hQ
  have hQ0 : 0 ≤ Q := integral_nonneg fun x => by positivity
  set W := ∫ x, w x * φ x ^ 2 with hW
  have hW0 : 0 ≤ W := integral_nonneg fun x => mul_nonneg (h0 x) (sq_nonneg _)
  -- the large cube
  set e := |ν - c * Q| + 1 with he
  have he0 : 0 < e := by positivity
  set D := 8 * e / ε + 32 * W / ε + 2 * W + 1 with hD
  have hD0 : 0 < D := by positivity
  have hD1 : 8 * e ≤ ε * D := by
    have : ε * D = 8 * e + 32 * W + ε * (2 * W + 1) := by rw [hD]; field_simp; ring
    rw [this]; nlinarith [mul_nonneg hε.le (by positivity : 0 ≤ 2 * W + 1)]
  have hD2 : 32 * W ≤ ε * D := by
    have : ε * D = 8 * e + 32 * W + ε * (2 * W + 1) := by rw [hD]; field_simp; ring
    rw [this]; nlinarith [mul_nonneg hε.le (by positivity : 0 ≤ 2 * W + 1)]
  have hD3 : 2 * W ≤ D := by
    have : 0 ≤ 8 * e / ε + 32 * W / ε := by positivity
    linarith
  obtain ⟨k, hk, s₀, hs₀⟩ := exists_cube hinf D
  have hKm : MeasurableSet {x : Pos 3 | x + s₀ ∉ cube k} := (measurable_add_const s₀) measurableSet_cube.compl
  have hτ : ∫ x in {x | x + s₀ ∉ cube k}, φ x ^ 2 ≤ W / D := by
    rw [le_div_iff₀' hD0, ← integral_const_mul]
    refine (setIntegral_mono_on (h.integrable_sq.const_mul D).integrableOn hp.integrableOn hKm fun x hx => ?_).trans
      (setIntegral_le_integral hp (ae_of_all _ fun x => mul_nonneg (h0 x) (sq_nonneg _)))
    exact mul_le_mul_of_nonneg_right (hs₀ x hx) (sq_nonneg _)
  -- the state in the cube
  have hKc : IsCompact {x : Pos 3 | x + s₀ ∈ cube k} := (Homeomorph.addRight s₀).isCompact_preimage.2 isCompact_cube
  obtain ⟨x₁, -, hx₁⟩ := hKc.exists_isMinOn ⟨-s₀, by
    rw [Set.mem_ofPred_eq, neg_add_cancel]; exact fun a _ => ⟨le_rfl, hk.le⟩⟩ (h.smooth.continuous.pow 2).continuousOn
  set b := φ x₁ ^ 2 with hb
  have hb0 : 0 < b := pow_pos (h.pos x₁) 2
  have hbK : ∀ x, x + s₀ ∈ cube k → b ≤ φ x ^ 2 := fun x hx => hx₁ hx
  -- the small numbers
  set C := 2 * c * B + 1 with hC
  have hC0 : 0 < C := by positivity
  set T := 5 * (B / b) with hT
  have hT0 : 0 ≤ T := by positivity
  obtain ⟨M, hM, hM1⟩ := exists_division (a := T * C / 2) (e := ε / 8) (by positivity) k
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  set d := k / M with hd
  have hd0 : 0 < d := by positivity
  have hMd : M * d = k := by rw [hd]; field_simp
  obtain ⟨v, hv0, -, hv1⟩ := exists_small (a := T * C * (6 * k ^ 2 / d ^ 3)) (e := ε / 8) (by positivity) (by positivity)
  obtain ⟨δ, hδ0, hδ1, hδ2⟩ := exists_small (a := T * (6 * k ^ 5 / d ^ 3) * 4) (e := ε / 4) (by positivity) (by positivity)
  obtain ⟨N₀, hN₀⟩ := trap_lower_far hU hlam h hδ0 (by positivity : 0 < v / 8)
  refine ⟨δ, hδ0, N₀, fun n hn Ψ hΨ hcs hE => ?_⟩
  obtain ⟨R, hR0, hR1, hfar⟩ := hN₀ (n + 1) (hn.le.trans (Nat.le_succ n))
  have hN0 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  set L := lam * (n + 1 : ℕ) with hL
  have hL0 : 0 < L := by positivity
  set A := ∫ X, ‖Ψ X‖ ^ 2 with hA
  have hA0 : 0 ≤ A := integral_nonneg fun X => sq_nonneg _
  have hX0 : 0 ≤ (n + 1 : ℕ) * A := by positivity
  have hRv : n * (2 * R) ^ 3 ≤ L ^ 3 * v := by
    have k1 : (n : ℝ) ≤ (n + 1 : ℕ) := by push_cast; linarith
    have k2 := mul_le_mul_of_nonneg_right k1 (by positivity : 0 ≤ R ^ 3)
    nlinarith
  have main := outside_le (n := n) (M := M) (h := d) (s₀ := s₀) (τ := W / D) h.smooth h.pos h.integrable_sq h.norm hd0 hM hb0 hB
    (by rw [hMd]; exact hbK) (by rw [hMd]; exact hτ) (by
      rw [div_le_iff₀ hD0]; linarith) hL0 hR0.le hRv
    hΨ.contDiff hcs
  rw [hMd, ← hT, ← hA] at main
  have t1 := (tail_le hU h.potential h0 hL0 hKm hs₀ hΨ hcs).trans hE
  have t2 := (hfar Ψ hΨ hcs).trans hE
  have t3 := (kinetic_le hU h hc0 hB hL0 hΨ hcs).trans hE
  rw [Fintype.card_fin] at t3
  rw [← hA] at t2
  set T₁ := ∑ i, ∫ X, {X : Fin (n + 1) → Pos 3 | L⁻¹ • X i ∈ {x : Pos 3 | x + s₀ ∉ cube k}}.indicator
    (fun X => ‖Ψ X‖ ^ 2) X with hT₁
  set F := ∫ X, allIn (fun x => φ (L⁻¹ • x)) X ^ 2 * farDensity R (quot (fun x => φ (L⁻¹ • x)) Ψ) X with hF
  set Z := ∫ X, allIn (fun x => φ (L⁻¹ • x)) X ^ 2 * ∑ i, gradAt i (quot (fun x => φ (L⁻¹ • x)) Ψ) X with hZ
  have p1 : D * T₁ ≤ e * ((n + 1 : ℕ) * A) := by
    refine t1.trans ?_
    have := mul_le_mul_of_nonneg_right (add_le_add (le_abs_self (ν - c * Q)) hδ1) hX0
    linarith
  have p2 : L ^ 2 * F ≤ 4 * δ * ((n + 1 : ℕ) * A) := by linarith
  have p3 : L ^ 2 * Z ≤ C * ((n + 1 : ℕ) * A) := by
    have k1 := mul_nonneg (mul_nonneg hc0 hQ0) hX0
    have k2 := mul_le_mul_of_nonneg_right hδ1 hX0
    rw [hC]
    linarith
  have fin := parts_le (ε := ε) (τ := W / D) (T := T) (a₅ := 6 * k ^ 5 / d ^ 3)
    (q := 6 * k ^ 2 / d ^ 3 * v + d ^ 2 / 2) hX0 hD0 hT0 (by positivity) (by positivity) hD1
    (by rw [mul_div_assoc', div_le_iff₀ hD0]; linarith) (by linarith) (by linarith) p1 p2 p3
  have e1 : ((n : ℝ) + 1) = (n + 1 : ℕ) := by push_cast; ring
  rw [e1] at main
  change _ ≤ 2 * T₁ + _ + _ at main
  linarith

/-! ## D. In physical units -/

/-- The state `φ` holds at most all atoms. -/
theorem occupation_le {χ : Pos 3 → ℝ} (hχ : Continuous χ) (hn2 : Integrable fun x => χ x ^ 2)
    (hn : ∫ x, χ x ^ 2 = 1) {n : ℕ} {Ψ : (Fin (n + 1) → Pos 3) → ℂ} (hΨ : ContDiff ℝ 1 Ψ)
    (hc : HasCompactSupport Ψ) : occupation (fun x => (χ x : ℂ)) Ψ ≤ (n + 1 : ℕ) * ∫ X, ‖Ψ X‖ ^ 2 := by
  have i1 : Integrable fun X => ‖Ψ X‖ ^ 2 := by
    simpa using integrable_weight hc (continuous_const (y := (1 : ℝ))) hΨ.continuous
  have h1 : ∀ i : Fin (n + 1), ∫ Y : Fin n → Pos 3, ‖∫ x, χ x • Ψ (i.insertNth x Y)‖ ^ 2 ≤ ∫ X, ‖Ψ X‖ ^ 2 := by
    intro i
    obtain ⟨j1, e1⟩ := integral_insert i i1
    rw [← e1]
    exact integral_mono (integrable_part hχ hn2 hn hΨ hc i) j1 fun Y =>
      part_le hχ hn2 hn (hΨ.comp (contDiff_insert i Y)).continuous (compactSupport_insert hc i Y)
  simp only [occupation, Complex.conj_ofReal, ← Complex.real_smul]
  refine (sum_le_sum fun i _ => h1 i).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The potential may be counted from any value. -/
lemma IsCondensate.sub_const {w : Pos 3 → ℝ} {c ν : ℝ} {φ : Pos 3 → ℝ} (h : IsCondensate w c ν φ) (w₀ : ℝ) :
    IsCondensate (fun x => w x - w₀) c (ν - w₀) φ where
  smooth := h.smooth
  potential := h.potential.sub continuous_const
  pos := h.pos
  eqn x := by linear_combination h.eqn x
  norm := h.norm
  decay := h.decay

variable {m : ℝ}

/-- The energy of the gas in units of `ħ²/2mL²`, with the trap counted from `w₀`. -/
lemma trapEnergy_shift (hm : 0 < m) {V : Pos 3 → ℝ} (hV : Continuous V) {L : ℝ} (hL : 0 < L) {N : ℕ}
    {Ψ : (Fin N → Pos 3) → ℂ} (h : IsWave S Ψ) (hc : HasCompactSupport Ψ) (w₀ : ℝ) :
    L ^ 2 * trapEnergy m S (stretch V L) Ψ = ℏ ^ 2 / (2 * m) * (L ^ 2 * (∫ X, ∑ i, (atomDensity S Ψ i X +
      (L⁻¹ ^ 2 * (V (L⁻¹ • X i) / (ℏ ^ 2 / (2 * m)) - w₀)) * ‖Ψ X‖ ^ 2)) + N * w₀ * ∫ X, ‖Ψ X‖ ^ 2) := by
  have hVs : Continuous (stretch V L) := continuous_const.mul (hV.comp (continuous_const_smul L⁻¹))
  rw [trapEnergy_eq hm hVs h hc]
  set κ := ℏ ^ 2 / (2 * m) with hκ
  have hW : Continuous fun x => L⁻¹ ^ 2 * (V (L⁻¹ • x) / κ - w₀) :=
    continuous_const.mul (((hV.comp (continuous_const_smul L⁻¹)).div_const _).sub continuous_const)
  have i1 : Integrable fun X => ∑ i, (atomDensity S Ψ i X + (L⁻¹ ^ 2 * (V (L⁻¹ • X i) / κ - w₀)) * ‖Ψ X‖ ^ 2) :=
    integrable_finsetSum _ fun i _ => (integrable_atomDensity h hc i).add
      (integrable_weight hc (hW.comp (continuous_apply i)) h.contDiff.continuous)
  have i2 : Integrable fun X => N * (L⁻¹ ^ 2 * w₀) * ‖Ψ X‖ ^ 2 := (integrable_norm_wave h hc).const_mul _
  have e1 : ∀ X, ∑ i, (atomDensity S Ψ i X + stretch V L (X i) / κ * ‖Ψ X‖ ^ 2) =
      ∑ i, (atomDensity S Ψ i X + (L⁻¹ ^ 2 * (V (L⁻¹ • X i) / κ - w₀)) * ‖Ψ X‖ ^ 2) +
        N * (L⁻¹ ^ 2 * w₀) * ‖Ψ X‖ ^ 2 := fun X => by
    have k1 : ∑ _i : Fin N, L⁻¹ ^ 2 * w₀ * ‖Ψ X‖ ^ 2 = N * (L⁻¹ ^ 2 * w₀) * ‖Ψ X‖ ^ 2 := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [← k1, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [stretch]; ring
  simp only [e1]
  rw [integral_add i1 i2, integral_const_mul]
  field_simp

/-- **The atoms of a dilute gas in a trap condense.**

`N` atoms with a repulsive interaction of finite range, of any strength, are in the trap `V` made larger by the
factor `L = λN`. The trap is continuous and grows at infinity, and `φ` is the condensate: the positive normalised
solution of the Gross-Pitaevskii equation with `g = 4πħ²a/m` per `λ`. Then every wave of enough atoms whose energy per
atom, times `L²`, is close to the Gross-Pitaevskii energy has nearly all atoms in the state `φ`. The wave may be
symmetric or not. -/
theorem condensation (hm : 0 < m) (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r) {lam : ℝ} (hlam : 0 < lam) {μ : ℝ}
    {V φ : Pos 3 → ℝ} (hV : Continuous V) (hinf : Tendsto V (cocompact (Pos 3)) atTop) (hφ : ContDiff ℝ 2 φ)
    (hpos : ∀ x, 0 < φ x)
    (heq : ∀ x, gpOperator m (pairCoupling m S / lam) V (fun x => (φ x : ℂ)) x = μ • (φ x : ℂ))
    (hn : ∫ x, φ x ^ 2 = 1) (hdecay : Tendsto φ (cocompact (Pos 3)) (𝓝 0))
    (hf : FiniteEnergy V fun x => (φ x : ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ Ψ : (Fin (n + 1) → Pos 3) → ℂ, IsWave S Ψ → HasCompactSupport Ψ →
      ∫ X, ‖Ψ X‖ ^ 2 = 1 →
      (lam * (n + 1 : ℕ)) ^ 2 * trapEnergy m S (stretch V (lam * (n + 1 : ℕ))) Ψ / (n + 1 : ℕ) ≤
        gpEnergy m (pairCoupling m S / lam) V (fun x => (φ x : ℂ)) + δ →
      1 - ε ≤ occupation (fun x => (largeState φ (lam * (n + 1 : ℕ)) x : ℂ)) Ψ / (n + 1 : ℕ) := by
  have hh : 0 < ℏ ^ 2 / (2 * m) := by have := ℏ_pos; positivity
  have h := isCondensate_of_gp hm hV hφ hpos heq hn hdecay
  rw [gpEnergy_eq hm h hf]
  have hc : pairCoupling m S / lam / (2 * (ℏ ^ 2 / (2 * m))) = 4 * Real.pi * S.scatteringLength / lam := by
    have := ℏ_pos
    rw [pairCoupling]
    field_simp
  rw [hc] at h ⊢
  set κ := ℏ ^ 2 / (2 * m) with hκ
  obtain ⟨x₀, hx₀⟩ := hV.exists_forall_le hinf
  set w₀ := V x₀ / κ with hw₀
  have hp : Integrable fun x => (V x / κ - w₀) * φ x ^ 2 := by
    have i1 := hf.potential
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at i1
    refine ((i1.const_mul κ⁻¹).sub (h.integrable_sq.const_mul w₀)).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply]
    ring
  obtain ⟨δ, hδ, N₀, h1⟩ := condensation_scaled hU hlam (h.sub_const w₀)
    (fun x => sub_nonneg.2 (div_le_div_of_nonneg_right (hx₀ x) hh.le))
    ((tendsto_atTop_add_const_right _ (-w₀) (hinf.atTop_div_const hh)).congr fun x => by rw [sub_eq_add_neg]) hp hε
  refine ⟨κ * δ, by positivity, N₀, fun n hn Ψ g1 g2 g3 g4 => ?_⟩
  have hN0 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have h2 := h1 n hn Ψ g1 g2
  rw [g3, mul_one, mul_one] at h2
  rw [le_div_iff₀ hN0]
  refine h2 ?_
  rw [trapEnergy_shift hm hV (by positivity) g1 g2 w₀, g3, mul_one, div_le_iff₀ hN0, ← hκ] at g4
  have g5 := le_of_mul_le_mul_left (g4.trans_eq (by ring : _ = κ * ((n + 1 : ℕ) * (μ / κ -
    4 * Real.pi * S.scatteringLength / lam * (∫ x, φ x ^ 4) + δ)))) hh
  linarith

/-- **Bose-Einstein condensation of a dilute gas in a trap** (Lieb and Seiringer).

There is a state `φ` of one atom, a positive ground state of the Gross-Pitaevskii equation with the coupling
`g/λ`, `g = 4πħ²a/m`, such that the share of the atoms in `φ(x/L)` tends to one as their number `N` grows, for any
waves whose energy per atom, times `L² = (λN)²`, comes as close to the lowest one as one likes. Nothing is assumed
about the state of the atoms: the repulsion can have any strength and any finite range, and the trap is any
continuously differentiable one that grows at infinity. -/
theorem tendsto_condensate_fraction (hm : 0 < m) (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r) {lam : ℝ} (hlam : 0 < lam)
    {V : Pos 3 → ℝ} (hV : ContDiff ℝ 1 V) (hinf : Tendsto V (cocompact (Pos 3)) atTop) :
    ∃ φ : Pos 3 → ℝ, ContDiff ℝ 2 φ ∧ (∀ x, 0 < φ x) ∧ ∫ x, φ x ^ 2 = 1 ∧
      IsMinimiser m (pairCoupling m S / lam) V (fun x => (φ x : ℂ)) ∧
      ∀ Ψ : ∀ n : ℕ, (Fin (n + 1) → Pos 3) → ℂ, (∀ n, IsWave S (Ψ n)) → (∀ n, HasCompactSupport (Ψ n)) →
        (∀ n, ∫ X, ‖Ψ n X‖ ^ 2 = 1) →
        Tendsto (fun n : ℕ => (lam * (n + 1 : ℕ)) ^ 2 * (trapEnergy m S (stretch V (lam * (n + 1 : ℕ))) (Ψ n) -
          trapGround m S (stretch V (lam * (n + 1 : ℕ))) (n + 1)) / (n + 1 : ℕ)) atTop (𝓝 0) →
        Tendsto (fun n : ℕ => occupation (fun x => (largeState φ (lam * (n + 1 : ℕ)) x : ℂ)) (Ψ n) / (n + 1 : ℕ))
          atTop (𝓝 1) := by
  have ha : 0 ≤ pairCoupling m S / lam := by
    have := scatteringLength_nonneg S hU
    have := ℏ_pos
    rw [pairCoupling]
    positivity
  obtain ⟨φ, μ, h1, h2, h3, h4, h5, h6, h7⟩ := exists_gp_state hm ha hV hinf
  refine ⟨φ, h1, h2, h4, h7, fun Ψ g1 g2 g3 g4 => ?_⟩
  have t1 := (tendsto_trapGround hm hU hlam hV.continuous h1 h2 h3 h4 h5 h6).comp (tendsto_add_atTop_nat 1)
  have t2 := t1.add g4
  rw [add_zero] at t2
  have hn2 : Integrable fun x => φ x ^ 2 := by
    by_contra h
    rw [integral_undef h] at h4
    exact zero_ne_one h4
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨δ, hδ, N₀, h8⟩ := condensation hm hU hlam hV.continuous hinf h1 h2 h3 h4 h5 h6 (half_pos hε)
  obtain ⟨N₁, h9⟩ := eventually_atTop.1 (t2.eventually (gt_mem_nhds (lt_add_of_pos_right _ hδ)))
  refine ⟨max N₀ N₁, fun n hn => ?_⟩
  have hL0 : 0 < lam * (n + 1 : ℕ) := by positivity
  have k1 := h8 n ((le_max_left _ _).trans hn) (Ψ n) (g1 n) (g2 n) (g3 n) (by
    refine le_trans (le_of_eq ?_) (h9 n ((le_max_right _ _).trans hn)).le
    simp only [Function.comp_apply]
    ring)
  have hχ2 : Integrable fun x => largeState φ (lam * (n + 1 : ℕ)) x ^ 2 := by
    simp only [largeState_sq hL0]
    exact (hn2.comp_smul (inv_ne_zero hL0.ne')).const_mul _
  have k2 := occupation_le (continuous_const.mul (h1.continuous.comp (continuous_const_smul _))) hχ2
    (integral_largeState hL0 h4) (g1 n).contDiff (g2 n)
  rw [g3 n, mul_one] at k2
  have k3 : occupation (fun x => (largeState φ (lam * (n + 1 : ℕ)) x : ℂ)) (Ψ n) / (n + 1 : ℕ) ≤ 1 :=
    (div_le_one (by positivity)).2 k2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- There are such waves: for enough atoms, a wave that is symmetric under exchange, with an energy as close to the
Gross-Pitaevskii energy as one likes, and with nearly all atoms in the state `φ`. -/
theorem exists_condensed_wave (hm : 0 < m) (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r) {lam : ℝ} (hlam : 0 < lam) {μ : ℝ}
    {V φ : Pos 3 → ℝ} (hV : Continuous V) (hinf : Tendsto V (cocompact (Pos 3)) atTop) (hφ : ContDiff ℝ 2 φ)
    (hpos : ∀ x, 0 < φ x)
    (heq : ∀ x, gpOperator m (pairCoupling m S / lam) V (fun x => (φ x : ℂ)) x = μ • (φ x : ℂ))
    (hn : ∫ x, φ x ^ 2 = 1) (hdecay : Tendsto φ (cocompact (Pos 3)) (𝓝 0))
    (hf : FiniteEnergy V fun x => (φ x : ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∃ Ψ : (Fin (n + 1) → Pos 3) → ℂ, IsWave S Ψ ∧ HasCompactSupport Ψ ∧
      (∀ (σ : Equiv.Perm (Fin (n + 1))) X, Ψ (X ∘ σ) = Ψ X) ∧ ∫ X, ‖Ψ X‖ ^ 2 = 1 ∧
      (lam * (n + 1 : ℕ)) ^ 2 * trapEnergy m S (stretch V (lam * (n + 1 : ℕ))) Ψ / (n + 1 : ℕ) ≤
        gpEnergy m (pairCoupling m S / lam) V (fun x => (φ x : ℂ)) + ε ∧
      1 - ε ≤ occupation (fun x => (largeState φ (lam * (n + 1 : ℕ)) x : ℂ)) Ψ / (n + 1 : ℕ) := by
  have hh : 0 < ℏ ^ 2 / (2 * m) := by have := ℏ_pos; positivity
  obtain ⟨δ, hδ, N₀, h8⟩ := condensation hm hU hlam hV hinf hφ hpos heq hn hdecay hf hε
  have h := isCondensate_of_gp hm hV hφ hpos heq hn hdecay
  have hgp := gpEnergy_eq hm h hf
  have hc : pairCoupling m S / lam / (2 * (ℏ ^ 2 / (2 * m))) = 4 * Real.pi * S.scatteringLength / lam := by
    have := ℏ_pos
    rw [pairCoupling]
    field_simp
  rw [hc] at h hgp
  set κ := ℏ ^ 2 / (2 * m) with hκ
  have hm0 : 0 < min δ ε := lt_min hδ hε
  obtain ⟨N₂, h2⟩ := trap_upper hU hlam h (by positivity : 0 < min δ ε / κ)
  refine ⟨max N₀ N₂, fun n hn' => ?_⟩
  obtain ⟨Ψ, g1, g2, g3, g4, g5⟩ := h2 (n + 1) (((le_max_right _ _).trans hn').trans (Nat.le_succ n))
  have hL0 : 0 < lam * (n + 1 : ℕ) := by positivity
  have hN0 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  set L := lam * (n + 1 : ℕ) with hL
  have hVs : Continuous (stretch V L) := continuous_const.mul (hV.comp (continuous_const_smul L⁻¹))
  set A := ∫ X, ‖Ψ X‖ ^ 2 with hA
  have hz : ‖(((√A)⁻¹ : ℝ) : ℂ)‖ ^ 2 = A⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt g4.le]
  have k1 : ∫ X, ‖(((√A)⁻¹ : ℝ) : ℂ) * Ψ X‖ ^ 2 = 1 := by
    simp only [norm_mul, mul_pow, hz]
    rw [integral_const_mul, ← hA, inv_mul_cancel₀ g4.ne']
  have k2 : L ^ 2 * trapEnergy m S (stretch V L) (fun X => (((√A)⁻¹ : ℝ) : ℂ) * Ψ X) / (n + 1 : ℕ) ≤
      gpEnergy m (pairCoupling m S / lam) V (fun x => (φ x : ℂ)) + min δ ε := by
    have k3 := trapEnergy_shift hm hV hL0 g1 g2 0
    simp only [sub_zero, mul_zero, zero_mul, add_zero, ← hκ] at k3
    rw [trapEnergy_const_mul hm hVs g1 g2, hz, mul_left_comm, k3, hgp, div_le_iff₀ hN0, inv_mul_le_iff₀ g4]
    refine (mul_le_mul_of_nonneg_left g5 hh.le).trans (le_of_eq ?_)
    field_simp
  refine ⟨_, g1.const_mul _, g2.mul_left (f := fun _ => _), fun σ X => by simp only [g3], k1,
    k2.trans (add_le_add_right (min_le_right _ _) _), ?_⟩
  exact h8 n ((le_max_left _ _).trans hn') _ (g1.const_mul _) (g2.mul_left (f := fun _ => _)) k1
    (k2.trans (add_le_add_right (min_le_left _ _) _))

end PhyslibColdAtoms.DiluteGas
