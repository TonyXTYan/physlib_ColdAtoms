/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.DiluteGas.TrapLower
import PhyslibColdAtoms.DiluteGas.TrapTrial
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# The energy of a trapped gas from above

## Overview

The other half of `TrapLower`: for every `ε > 0` there is a wave of the gas with at most the energy
`(N/L²)(ν - c∫φ⁴ + ε)`, once `N` is large enough. It is the wave of `TrapTrial`, with the condensate `φ(x/L)`
and a smooth cut-off far out, so that it has compact support. It does not change when atoms are exchanged.

## Key results

* `cutoff` : the cut-off, with `tendsto_cutoff` and `tendsto_cutoff_grad`.
* `trap_upper_step` : the wave in a trap of the size `L`, with an explicit bound.
* `trap_upper` : **the bound above.**

## References

* E. H. Lieb, R. Seiringer, J. Yngvason, Phys. Rev. A 61, 043602 (2000).
-/

namespace PhyslibColdAtoms.DiluteGas

open MeasureTheory Finset Function Filter
open ManyAtoms (Pos gradSq partialD)
open Scattering (ShortRange Space3)
open scoped Topology

/-! ## A. The cut-off -/

/-- A smooth function that is one in the unit ball and zero far out. -/
noncomputable def bump : ContDiffBump (0 : Pos 3) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The cut-off at the distance `R`. -/
noncomputable def cutoff (R : ℝ) (x : Pos 3) : ℝ := bump (R⁻¹ • x)

lemma contDiff_cutoff (R : ℝ) : ContDiff ℝ 1 (cutoff R) := bump.contDiff.comp (contDiff_const_smul R⁻¹)

lemma cutoff_nonneg (R : ℝ) (x : Pos 3) : 0 ≤ cutoff R x := bump.nonneg

lemma cutoff_le_one (R : ℝ) (x : Pos 3) : cutoff R x ≤ 1 := bump.le_one

lemma compactSupport_cutoff {R : ℝ} (hR : 0 < R) : HasCompactSupport (cutoff R) :=
  bump.hasCompactSupport.comp_smul (inv_ne_zero hR.ne')

lemma cutoff_eq_one {R : ℝ} {x : Pos 3} (hR : 0 < R) (hx : ‖x‖ ≤ R) : cutoff R x = 1 := by
  refine bump.one_of_mem_closedBall ?_
  rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hR.le, inv_mul_le_iff₀ hR]
  simpa [bump] using hx

/-- Far out the cut-off does not matter. -/
lemma tendsto_cutoff {f : Pos 3 → ℝ} (hf : Integrable f) :
    Tendsto (fun R => ∫ x, f x * cutoff R x ^ 2) atTop (𝓝 (∫ x, f x)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖) (Eventually.of_forall fun R =>
    hf.aestronglyMeasurable.mul ((contDiff_cutoff R).continuous.pow 2).aestronglyMeasurable)
    (Eventually.of_forall fun R => ae_of_all _ fun x => ?_) hf.norm (ae_of_all _ fun x => ?_)
  · rw [norm_mul, Real.norm_of_nonneg (sq_nonneg (cutoff R x))]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (cutoff_nonneg R x) (cutoff_le_one R x))
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ‖x‖, eventually_gt_atTop 0] with R h1 h2
    rw [cutoff_eq_one h2 h1, one_pow, mul_one]

/-- The gradient of the cut-off. -/
lemma exists_gradSq_cutoff_le : ∃ C, 0 ≤ C ∧ ∀ R x, gradSq (fun y => (cutoff R y : ℂ)) x ≤ R⁻¹ ^ 2 * C := by
  have hb : ContDiff ℝ 1 fun x : Pos 3 => bump x := bump.contDiff
  have hc := continuous_gradSq_ofReal hb
  have hs : HasCompactSupport (gradSq fun y : Pos 3 => ((bump y : ℝ) : ℂ)) := by
    refine (bump.hasCompactSupport.fderiv ℝ).mono fun x hx => ?_
    simp only [mem_support] at hx ⊢
    refine fun h => hx (sum_eq_zero fun a _ => ?_)
    rw [partialD_ofReal (hb.differentiable one_ne_zero x), h]
    simp
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hc
  refine ⟨C, (norm_nonneg _).trans (hC 0), fun R x => ?_⟩
  have h3 := gradSq_stretch hb R x
  rw [show (fun y => (cutoff R y : ℂ)) = fun y => ((bump (R⁻¹ • y) : ℝ) : ℂ) from rfl, h3]
  exact mul_le_mul_of_nonneg_left ((Real.le_norm_self _).trans (hC _)) (sq_nonneg _)

/-- The price of the cut-off. -/
lemma tendsto_cutoff_grad {f : Pos 3 → ℝ} (hf : Integrable f) (h0 : ∀ x, 0 ≤ f x) :
    Tendsto (fun R => ∫ x, f x * gradSq (fun y => (cutoff R y : ℂ)) x) atTop (𝓝 0) := by
  obtain ⟨C, hC0, h2⟩ := exists_gradSq_cutoff_le
  have h1 : Tendsto (fun R : ℝ => R⁻¹ ^ 2 * (C * ∫ x, f x)) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2 |>.mul_const (C * ∫ x, f x)
    simpa using this
  refine squeeze_zero (fun R => integral_nonneg fun x => mul_nonneg (h0 x) (sum_nonneg fun _ _ => sq_nonneg _))
    (fun R => ?_) h1
  calc ∫ x, f x * gradSq (fun y => (cutoff R y : ℂ)) x ≤ ∫ x, f x * (R⁻¹ ^ 2 * C) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (h0 x)
          (sum_nonneg fun _ _ => sq_nonneg _)) (hf.mul_const _) (ae_of_all _ fun x => ?_)
        exact mul_le_mul_of_nonneg_left (h2 R x) (h0 x)
    _ = _ := by rw [integral_mul_const]; ring

/-! ## B. The wave in the trap of size `L` -/

/-- The bound for the energy per atom, in units of `ħ²/2mL²`, with `u = 1/L²`. Here `A = ∫φ²θ²`,
`Q = ∫φ⁴θ²`, `G = ∫φ²|∇θ|²` for the cut-off `θ`, and `j` is the room for one atom. -/
noncomputable def trapBound (S : ShortRange) (lam c ν B δ η ω A Q G u : ℝ) : ℝ :=
  let j := A / B ^ 2 - pairVolume S η * u / lam
  let P := 4 * Real.pi * ((1 / (1 - 4 * η)) ^ 2 * S.scatteringLength)
  ν + ((1 + δ⁻¹) * (G / B ^ 2 / j) + (1 + δ) * (P * ω / (lam * j) + (slopeMass S η / (lam * j)) ^ 2 * u)) -
    (2 * (c * B ^ 2) - (1 + δ) * (P / (lam * j))) * (1 - (A / B ^ 2 - Q / B ^ 4) / j)

lemma trap_upper_step {S : ShortRange} (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r) {lam : ℝ} (hlam : 0 < lam)
    {w φ θ : Pos 3 → ℝ} {c ν : ℝ} (h : IsCondensate w c ν φ) {B δ η ω ρ : ℝ} (hB : 0 < B)
    (hφB : ∀ x, φ x ≤ B) (hδ : 0 < δ) (hη : 0 < η) (hη4 : 4 * η < 1) (hω : 0 ≤ ω)
    (hmod : ∀ x y : Pos 3, ‖x - y‖ ≤ ρ → |φ x ^ 2 - φ y ^ 2| ≤ B ^ 2 * ω)
    (hθ : ContDiff ℝ 1 θ) (hθc : HasCompactSupport θ) (hθ0 : ∀ x, 0 ≤ θ x) (hθ1 : ∀ x, θ x ≤ 1)
    {N : ℕ} (hN : 0 < N) (hρ : (lam * N)⁻¹ * trialRange S η ≤ ρ)
    (hj : 0 < (∫ x, φ x ^ 2 * θ x ^ 2) / B ^ 2 - pairVolume S η * (lam * N)⁻¹ ^ 2 / lam)
    (hb : (1 + δ) * (4 * Real.pi * ((1 / (1 - 4 * η)) ^ 2 * S.scatteringLength) /
      (lam * ((∫ x, φ x ^ 2 * θ x ^ 2) / B ^ 2 - pairVolume S η * (lam * N)⁻¹ ^ 2 / lam))) ≤ 2 * (c * B ^ 2)) :
    ∃ Ψ : (Fin N → Pos 3) → ℂ, IsWave S Ψ ∧ HasCompactSupport Ψ ∧
      (∀ (σ : Equiv.Perm (Fin N)) X, Ψ (X ∘ σ) = Ψ X) ∧ 0 < ∫ X, ‖Ψ X‖ ^ 2 ∧
      (lam * N) ^ 2 * ∫ X, ∑ i, (atomDensity S Ψ i X +
          ((lam * N)⁻¹ ^ 2 * w ((lam * N)⁻¹ • X i)) * ‖Ψ X‖ ^ 2) ≤
        N * trapBound S lam c ν B δ η ω (∫ x, φ x ^ 2 * θ x ^ 2) (∫ x, φ x ^ 4 * θ x ^ 2)
          (∫ x, φ x ^ 2 * gradSq (fun y => (θ y : ℂ)) x) ((lam * N)⁻¹ ^ 2) * ∫ X, ‖Ψ X‖ ^ 2 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set L := lam * N with hL
  have hL0 : 0 < L := by positivity
  set A := ∫ x, φ x ^ 2 * θ x ^ 2 with hA
  set Q := ∫ x, φ x ^ 4 * θ x ^ 2 with hQ
  set G := ∫ x, φ x ^ 2 * gradSq (fun y => (θ y : ℂ)) x with hG
  set j := A / B ^ 2 - pairVolume S η * L⁻¹ ^ 2 / lam with hjdef
  have e1 : ∫ x, (B⁻¹ * φ (L⁻¹ • x) * θ (L⁻¹ • x)) ^ 2 = L ^ 3 * (A / B ^ 2) := by
    refine (integral_stretch (fun x => (B⁻¹ * φ x * θ x) ^ 2) hL0).trans ?_
    have h1 : ∀ x, (B⁻¹ * φ x * θ x) ^ 2 = (B ^ 2)⁻¹ * (φ x ^ 2 * θ x ^ 2) := fun x => by
      rw [← inv_pow]; ring
    simp only [h1]
    rw [integral_const_mul, ← hA]
    ring
  have e2 : ∫ x, (B⁻¹ * φ (L⁻¹ • x)) ^ 2 * gradSq (fun y => ((θ (L⁻¹ • y) : ℝ) : ℂ)) x =
      L ^ 3 * (L⁻¹ ^ 2 * (G / B ^ 2)) := by
    simp only [gradSq_stretch hθ L]
    refine (integral_stretch (fun x => (B⁻¹ * φ x) ^ 2 *
      (L⁻¹ ^ 2 * gradSq (fun y => (θ y : ℂ)) x)) hL0).trans ?_
    have h1 : ∀ x, (B⁻¹ * φ x) ^ 2 * (L⁻¹ ^ 2 * gradSq (fun y => (θ y : ℂ)) x) =
        (B ^ 2)⁻¹ * L⁻¹ ^ 2 * (φ x ^ 2 * gradSq (fun y => (θ y : ℂ)) x) := fun x => by
      rw [← inv_pow]; ring
    simp only [h1]
    rw [integral_const_mul, ← hG]
    ring
  have i1 : Integrable fun x => φ x ^ 2 * θ x ^ 2 := by
    simpa only [mul_pow] using integrable_sq_mul hθc h.smooth.continuous hθ.continuous
  have i2 : Integrable fun x => φ x ^ 4 * θ x ^ 2 := by
    have := integrable_sq_mul hθc (h.smooth.continuous.pow 2) hθ.continuous
    refine this.congr (ae_of_all _ fun x => ?_)
    simp only [Pi.pow_apply]
    ring
  have e3 : ∫ x, (1 - (B⁻¹ * φ (L⁻¹ • x)) ^ 2) * (B⁻¹ * φ (L⁻¹ • x) * θ (L⁻¹ • x)) ^ 2 =
      L ^ 3 * (A / B ^ 2 - Q / B ^ 4) := by
    refine (integral_stretch (fun x => (1 - (B⁻¹ * φ x) ^ 2) * (B⁻¹ * φ x * θ x) ^ 2) hL0).trans ?_
    have h1 : ∀ x, (1 - (B⁻¹ * φ x) ^ 2) * (B⁻¹ * φ x * θ x) ^ 2 =
        (B ^ 2)⁻¹ * (φ x ^ 2 * θ x ^ 2) - (B ^ 4)⁻¹ * (φ x ^ 4 * θ x ^ 2) := fun x => by
      rw [← inv_pow, ← inv_pow]; ring
    simp only [h1]
    rw [integral_sub (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul, ← hA, ← hQ]
    ring
  have hθ' : ContDiff ℝ 1 fun x : Pos 3 => θ (L⁻¹ • x) := hθ.comp (contDiff_const_smul L⁻¹)
  have hBi : 0 < B⁻¹ := inv_pos.2 hB
  have h1 := trapWave_energy_le (ι := Fin N) (Φ := fun x => B⁻¹ * φ (L⁻¹ • x)) (θ := fun x => θ (L⁻¹ • x))
    (W := fun x => L⁻¹ ^ 2 * w (L⁻¹ • x)) (δ := δ) (J := L ^ 3 * j) (ω := ω) (ν := L⁻¹ ^ 2 * ν)
    (b := L⁻¹ ^ 2 * (c * B ^ 2)) S hU hη hη4
    (contDiff_const.mul (h.smooth.comp (contDiff_const_smul L⁻¹))) (fun x => mul_pos hBi (h.pos _))
    (fun x => by rw [inv_mul_le_iff₀ hB, mul_one]; exact hφB _) hθ' (hθc.comp_smul (inv_ne_zero hL0.ne'))
    (fun x => hθ0 _) (fun x => hθ1 _) (continuous_const.mul (h.potential.comp (continuous_const_smul L⁻¹)))
    hδ (by positivity) hω ?_ ?_ ?_ ?_
  · obtain ⟨g1, g2, g3, g4⟩ := h1
    refine ⟨_, g1, g2, gasWave_symm S, g3, ?_⟩
    refine (mul_le_mul_of_nonneg_left g4 (sq_nonneg L)).trans (le_of_eq ?_)
    rw [← mul_assoc]
    congr 1
    rw [e2, e3, Fintype.card_fin, trapLoss, trapBound]
    rw [← hjdef]
    have hNL : (N : ℝ) = L / lam := by rw [hL]; field_simp
    rw [hNL]
    field_simp
  · rw [e1, Fintype.card_fin, hjdef, hL]
    refine le_of_eq ?_
    field_simp
  · intro x y hxy
    have h2 := hmod (L⁻¹ • x) (L⁻¹ • y) (by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left ((norm_le_eucl _).trans hxy) (by positivity)).trans hρ)
    have h3 := (abs_le.1 h2).2
    rw [mul_pow, mul_pow]
    have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg B⁻¹)
    have e4 : B⁻¹ ^ 2 * (B ^ 2 * ω) = ω := by field_simp
    rw [e4] at h4
    linarith
  · intro x
    rw [h.eqn_stretch hBi.ne']
    refine le_of_eq ?_
    field_simp
  · rw [Fintype.card_fin]
    have h2 := mul_le_mul_of_nonneg_left hb (sq_nonneg L⁻¹)
    refine le_trans (le_of_eq ?_) (h2.trans (le_of_eq (by ring)))
    have hNL : (N : ℝ) = L / lam := by rw [hL]; field_simp
    rw [hNL]
    field_simp

/-! ## C. The limit -/

/-- **The energy of a trapped gas from above.** The trap has the size `L = λN`. There is a wave of the gas with
at most the energy `N (ν - c∫φ⁴ + ε)`, in units of `ħ²/2mL²`, once there are enough atoms. -/
theorem trap_upper {S : ShortRange} (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r) {lam : ℝ} (hlam : 0 < lam)
    {w φ : Pos 3 → ℝ} {ν : ℝ}
    (h : IsCondensate w (4 * Real.pi * S.scatteringLength / lam) ν φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ Ψ : (Fin N → Pos 3) → ℂ, IsWave S Ψ ∧ HasCompactSupport Ψ ∧
      (∀ (σ : Equiv.Perm (Fin N)) X, Ψ (X ∘ σ) = Ψ X) ∧ 0 < ∫ X, ‖Ψ X‖ ^ 2 ∧
      (lam * N) ^ 2 * ∫ X, ∑ i, (atomDensity S Ψ i X +
          ((lam * N)⁻¹ ^ 2 * w ((lam * N)⁻¹ • X i)) * ‖Ψ X‖ ^ 2) ≤
        N * (ν - 4 * Real.pi * S.scatteringLength / lam * (∫ x, φ x ^ 4) + ε) * ∫ X, ‖Ψ X‖ ^ 2 := by
  have ha := scatteringLength_nonneg S hU
  set c := 4 * Real.pi * S.scatteringLength / lam with hc
  have hc0 : 0 ≤ c := by positivity
  set Q := ∫ x, φ x ^ 4 with hQ
  obtain ⟨B, hB, hφB⟩ := h.exists_bound
  -- the bound without the cut-off, for `δ = η = ω = t`
  have hP : ∀ t j : ℝ, 4 * Real.pi * ((1 / (1 - 4 * t)) ^ 2 * S.scatteringLength) / (lam * j) =
      c * (1 / (1 - 4 * t)) ^ 2 / j := fun t j => by rw [hc]; field_simp
  have c1 : Tendsto (fun t : ℝ => (1 / (1 - 4 * t)) ^ 2) (𝓝 0) (𝓝 1) := by
    have c2 : Tendsto (fun t : ℝ => 1 - 4 * t) (𝓝 0) (𝓝 1) := by
      simpa using ((tendsto_id (α := ℝ) (x := 𝓝 0)).const_mul 4).const_sub 1
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div c2 one_ne_zero).pow 2
  have c3 : Tendsto (fun t : ℝ => 1 + t) (𝓝 0) (𝓝 1) := by
    simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).const_add 1
  have h1 : Tendsto (fun t : ℝ => (1 + t) * (c * (1 / (1 - 4 * t)) ^ 2 * B ^ 2 * t) -
      (2 * c - (1 + t) * (c * (1 / (1 - 4 * t)) ^ 2)) * Q) (𝓝 0) (𝓝 (-(c * Q))) := by
    have h2 := (c3.mul (((c1.const_mul c).mul_const (B ^ 2)).mul tendsto_id)).sub
      (((c3.mul (c1.const_mul c)).const_sub (2 * c)).mul_const Q)
    refine (h2.congr fun t => rfl).trans (le_of_eq ?_)
    congr 1
    ring
  have h1' : Tendsto (fun t : ℝ => (1 + t) * (1 / (1 - 4 * t)) ^ 2) (𝓝 0) (𝓝 1) := by
    simpa using c3.mul c1
  obtain ⟨t, ⟨⟨ht, ht'⟩, ht2⟩, ht0⟩ := ((((h1.eventually (gt_mem_nhds (by linarith : -(c * Q) < -(c * Q) + ε))).and
    (h1'.eventually (gt_mem_nhds one_lt_two))).and
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).filter_mono nhdsWithin_le_nhds
        |>.and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  have ht0 : 0 < t := ht0
  set s := (1 / (1 - 4 * t)) ^ 2 with hs
  have hs0 : 0 ≤ s := sq_nonneg _
  -- the bound depends continuously on the cut-off and on `u = 1/L²`
  set K := pairVolume S t with hK
  set q₀ : (ℝ × ℝ × ℝ) × ℝ := ((1, Q, 0), 0) with hq₀
  set j : (ℝ × ℝ × ℝ) × ℝ → ℝ := fun q => q.1.1 / B ^ 2 - K * q.2 / lam with hj
  have cj : ContinuousAt j q₀ := by
    refine Continuous.continuousAt ?_
    exact ((continuous_fst.comp continuous_fst).div_const _).sub ((continuous_const.mul continuous_snd).div_const _)
  have ej : j q₀ = 1 / B ^ 2 := by simp [hj, hq₀]
  have hj0 : 0 < j q₀ := by rw [ej]; positivity
  have clj : ContinuousAt (fun q => lam * j q) q₀ := continuousAt_const.mul cj
  have hlj0 : lam * j q₀ ≠ 0 := (mul_pos hlam hj0).ne'
  have cQ : Continuous fun q : (ℝ × ℝ × ℝ) × ℝ => q.1.2.1 := by fun_prop
  have cG : Continuous fun q : (ℝ × ℝ × ℝ) × ℝ => q.1.2.2 := by fun_prop
  have cA : Continuous fun q : (ℝ × ℝ × ℝ) × ℝ => q.1.1 := by fun_prop
  have cP : ContinuousAt (fun q => (1 + t) * (4 * Real.pi * (s * S.scatteringLength) / (lam * j q))) q₀ :=
    continuousAt_const.mul (continuousAt_const.div clj hlj0)
  have cF : ContinuousAt (fun q => trapBound S lam c ν B t t t q.1.1 q.1.2.1 q.1.2.2 q.2) q₀ := by
    unfold trapBound
    exact (continuousAt_const.add ((continuousAt_const.mul ((cG.continuousAt.div_const _).div cj hj0.ne')).add
      (continuousAt_const.mul ((continuousAt_const.div clj hlj0).add
        (((continuousAt_const.div clj hlj0).pow 2).mul continuousAt_snd))))).sub
      ((continuousAt_const.sub cP).mul (continuousAt_const.sub
        (((cA.continuousAt.div_const _).sub (cQ.continuousAt.div_const _)).div cj hj0.ne')))
  have eF : trapBound S lam c ν B t t t q₀.1.1 q₀.1.2.1 q₀.1.2.2 q₀.2 < ν - c * Q + ε := by
    have e1 : trapBound S lam c ν B t t t q₀.1.1 q₀.1.2.1 q₀.1.2.2 q₀.2 =
        ν + ((1 + t) * (c * s * B ^ 2 * t) - (2 * c - (1 + t) * (c * s)) * Q) := by
      rw [trapBound]
      simp only [hq₀, mul_zero, zero_div, sub_zero, add_zero, zero_add]
      rw [← hs, hc]
      field_simp
      ring
    rw [e1]
    linarith
  have hball : ∀ᶠ q in 𝓝 q₀, trapBound S lam c ν B t t t q.1.1 q.1.2.1 q.1.2.2 q.2 < ν - c * Q + ε ∧
      0 < j q ∧ (1 + t) * (4 * Real.pi * (s * S.scatteringLength) / (lam * j q)) ≤ 2 * (c * B ^ 2) := by
    refine (cF.tendsto.eventually (gt_mem_nhds eF)).and ((cj.tendsto.eventually (lt_mem_nhds hj0)).and ?_)
    rcases ha.eq_or_lt with h2 | h2
    · refine Eventually.of_forall fun q => ?_
      rw [← h2, mul_zero, mul_zero, zero_div, mul_zero]
      positivity
    · refine (cP.tendsto.eventually (gt_mem_nhds ?_)).mono fun q hq => hq.le
      have hc1 : 0 < c := by positivity
      rw [ej, hP t (1 / B ^ 2), ← hs]
      have e2 : (1 + t) * (c * s / (1 / B ^ 2)) = (1 + t) * s * (c * B ^ 2) := by field_simp
      rw [e2]
      exact mul_lt_mul_of_pos_right ht' (by positivity)
  rw [hq₀, nhds_prod_eq] at hball
  -- the cut-off
  have hR := (tendsto_cutoff h.integrable_sq).prodMk_nhds ((tendsto_cutoff h.integrable_four).prodMk_nhds
    (tendsto_cutoff_grad h.integrable_sq fun x => sq_nonneg _))
  rw [h.norm] at hR
  obtain ⟨R, hR1, hR0⟩ := ((hR.eventually hball.curry).and (eventually_gt_atTop 0)).exists
  -- the number of atoms
  obtain ⟨ρ, hρ, hmod⟩ := h.exists_modulus (by positivity : 0 < B ^ 2 * t)
  have hL : Tendsto (fun N : ℕ => (lam * N)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hlam)
  have hL2 : Tendsto (fun N : ℕ => (lam * N)⁻¹ ^ 2) atTop (𝓝 0) := by simpa using hL.pow 2
  have hL3 : Tendsto (fun N : ℕ => (lam * N)⁻¹ * trialRange S t) atTop (𝓝 0) := by
    simpa using hL.mul_const (trialRange S t)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((hL2.eventually hR1).and ((hL3.eventually (gt_mem_nhds hρ)).and
    (eventually_gt_atTop 0)))
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨⟨g1, g2, g3⟩, g4, g5⟩ := hN₀ N hN
  obtain ⟨Ψ, k1, k2, k3, k4, k5⟩ := trap_upper_step hU hlam h hB hφB ht0 ht0 (by linarith) ht0.le hmod
    (contDiff_cutoff R) (compactSupport_cutoff hR0) (cutoff_nonneg R) (cutoff_le_one R) g5 g4.le g2 g3
  refine ⟨Ψ, k1, k2, k3, k4, k5.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left g1.le (Nat.cast_nonneg _)) k4.le

end PhyslibColdAtoms.DiluteGas
