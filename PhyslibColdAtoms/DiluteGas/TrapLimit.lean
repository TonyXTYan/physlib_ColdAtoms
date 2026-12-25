/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.DiluteGas.TrapUpper

/-!
# The energy of a gas in a trap is the Gross-Pitaevskii energy

## Overview

`N` bosons of mass `m` repel each other with a potential of finite range and scattering length `a`, as strong as
one likes and with or without a hard core. They are in the trap `V`, made larger by the factor `L = λN`:
`V_L(x) = L⁻² V(x/L)`. For a harmonic trap this makes the oscillator length grow in proportion to `N`, so that
`N a/a_ho` stays fixed. Let `E₀(N)` be the lowest energy of the `N` atoms. This file proves

  `L² E₀(N)/N → ∫ ((ħ²/2m)|∇φ|² + Vφ² + ½ (g/λ) φ⁴)`, with `g = 4πħ²a/m`,

which is the Gross-Pitaevskii energy of the state `φ`, with the coupling `g` and `N` atoms: `N g/L = g/λ`.
No assumption is made about the state of the atoms.

## Key results

* `tendsto_trapGround` : **the limit above**, for a positive solution `φ` of the stationary Gross-Pitaevskii
  equation.
* `tendsto_trapGround_of_minimiser` : the same for a state of lowest Gross-Pitaevskii energy.
* `IsCondensate.le_energy` : `φ` has the lowest Gross-Pitaevskii energy among waves of compact support.
* `IsCondensate.energy_eq` : that energy is `ν - c∫φ⁴`.

## What is assumed

The state `φ` is a hypothesis here: positive, twice continuously differentiable, normalised, of finite energy, and
zero at infinity. `GroundLimit` proves that it exists in every continuously differentiable trap that grows at
infinity, and `TrapExample` has a trap where it can be written down. The interaction is repulsive. The
waves of the gas have compact support, as large as one likes. No rate is given. That
the atoms condense is proved in `Condensation`.

## References

* E. H. Lieb, R. Seiringer, J. Yngvason, Phys. Rev. A 61, 043602 (2000).
* E. H. Lieb, R. Seiringer, J. P. Solovej, J. Yngvason, *The Mathematics of the Bose Gas and its
  Condensation* (2005).
-/

namespace PhyslibColdAtoms.DiluteGas

open MeasureTheory Finset Function Filter Constants
open ManyAtoms (Pos gradSq partialD gpEnergy oneBody)
open GrossPitaevskii (lap gpOperator FiniteEnergy IsMinimiser chemicalPotential)
open Scattering (ShortRange Space3)
open scoped Topology

/-! ## A. The condensate -/

lemma lap_ofReal {φ : Pos 3 → ℝ} (hφ : ContDiff ℝ 2 φ) (x : Pos 3) :
    lap (fun y => (φ y : ℂ)) x = (lapR φ x : ℂ) := by
  rw [lap, lapR, Complex.ofReal_sum]
  refine sum_congr rfl fun a _ => ?_
  have h1 : partialD a (fun y => (φ y : ℂ)) = fun y => ((fderiv ℝ φ y (Pi.single a 1) : ℝ) : ℂ) :=
    funext fun y => partialD_ofReal (hφ.differentiable two_ne_zero y) a
  rw [h1]
  exact partialD_ofReal ((contDiff_slope hφ a).differentiable one_ne_zero x) a

/-- The gradient of a wave with a cut-off. -/
lemma gradSq_cutoff_mul_le {φ : Pos 3 → ℝ} (hφ : ContDiff ℝ 1 φ) (R : ℝ) (x : Pos 3) :
    gradSq (fun x => ((cutoff R x * φ x : ℝ) : ℂ)) x ≤ 2 * gradSq (fun x => (φ x : ℂ)) x +
      2 * φ x ^ 2 * gradSq (fun y => (cutoff R y : ℂ)) x := by
  have hd1 := (contDiff_cutoff R).differentiable one_ne_zero x
  have hd2 := hφ.differentiable one_ne_zero x
  simp only [gradSq]
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  have hd := hd1.hasFDerivAt.fun_mul hd2.hasFDerivAt
  rw [partialD_ofReal hd.differentiableAt, partialD_ofReal hd1, partialD_ofReal hd2, hd.fderiv]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, _root_.smul_apply, _root_.add_apply, smul_eq_mul]
  generalize fderiv ℝ φ x (Pi.single a 1) = u
  generalize fderiv ℝ (cutoff R) x (Pi.single a 1) = v
  have h8 : (cutoff R x * u) ^ 2 ≤ u ^ 2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (cutoff_nonneg R x) (cutoff_le_one R x))
  have h9 := add_sq_le (a := cutoff R x * u) (b := φ x * v)
  linarith [mul_pow (φ x) v 2]

/-- The kinetic energy of a wave with a cut-off far out. -/
lemma tendsto_cutoff_kinetic {φ : Pos 3 → ℝ} (hφ : ContDiff ℝ 1 φ) (hn : Integrable fun x => φ x ^ 2)
    (hk : Integrable (gradSq fun x => (φ x : ℂ))) :
    Tendsto (fun R => ∫ x, gradSq (fun x => ((cutoff R x * φ x : ℝ) : ℂ)) x) atTop
      (𝓝 (∫ x, gradSq (fun x => (φ x : ℂ)) x)) := by
  obtain ⟨C, hC0, hC⟩ := exists_gradSq_cutoff_le
  have hc : ∀ R, Continuous (gradSq fun x => ((cutoff R x * φ x : ℝ) : ℂ)) := fun R =>
    continuous_gradSq_ofReal (w := fun x => cutoff R x * φ x) ((contDiff_cutoff R).mul hφ)
  have hb : Integrable fun x => 2 * gradSq (fun x => (φ x : ℂ)) x + 2 * C * φ x ^ 2 :=
    (hk.const_mul 2).add (hn.const_mul (2 * C))
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun R => (hc R).aestronglyMeasurable) ?_ hb (ae_of_all _ fun x => ?_)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    refine ae_of_all _ fun x => ?_
    have h4 : 0 ≤ gradSq (fun x => ((cutoff R x * φ x : ℝ) : ℂ)) x := sum_nonneg fun _ _ => sq_nonneg _
    rw [Real.norm_of_nonneg h4]
    have h5 : gradSq (fun y => (cutoff R y : ℂ)) x ≤ C := (hC R x).trans
      (mul_le_of_le_one_left hC0 (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hR)))
    have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 2 * φ x ^ 2)
    have h7 := gradSq_cutoff_mul_le hφ R x
    linarith
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop ‖x‖, eventually_gt_atTop (0 : ℝ)] with R hR hR0
    have h5 : (fun x => ((cutoff R x * φ x : ℝ) : ℂ)) =ᶠ[𝓝 x] fun x => (φ x : ℂ) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hR] with y hy
      rw [cutoff_eq_one hR0 (le_of_lt hy), one_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [partialD, partialD, h5.fderiv_eq]

namespace IsCondensate

variable {w : Pos 3 → ℝ} {c ν : ℝ} {φ : Pos 3 → ℝ} (h : IsCondensate w c ν φ)
include h

/-- `∫|∇ψ|² + ∫w|ψ|²` for a wave of compact support, with the condensate taken out. -/
lemma oneBody_eq {ψ : Pos 3 → ℂ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) :
    (∫ x, gradSq ψ x) + ∫ x, w x * ‖ψ x‖ ^ 2 =
      (∫ x, φ x ^ 2 * gradSq (fun y => (φ y)⁻¹ • ψ y) x) +
        (ν * (∫ x, ‖ψ x‖ ^ 2) - 2 * c * ∫ x, φ x ^ 2 * ‖ψ x‖ ^ 2) := by
  have hi : ∀ {g : Pos 3 → ℝ}, Continuous g → Integrable fun x => g x * ‖ψ x‖ ^ 2 := fun hg => by
    refine (hg.mul (hψ.continuous.norm.pow 2)).integrable_of_hasCompactSupport (hc.mono fun x hx => ?_)
    simp only [mem_support] at hx ⊢
    exact fun h => hx (by simp [h])
  have i1 := hi h.potential
  have i2 : Integrable fun x => lapR φ x / φ x * ‖ψ x‖ ^ 2 :=
    hi ((continuous_lapR h.smooth).div h.smooth.continuous fun x => (h.pos x).ne')
  have i3 : Integrable fun x => φ x ^ 2 * ‖ψ x‖ ^ 2 := hi (h.smooth.continuous.pow 2)
  have i4 : Integrable fun x => ‖ψ x‖ ^ 2 := by simpa using hi (continuous_const (y := (1 : ℝ)))
  rw [integral_gradSq_eq h.smooth h.pos hψ hc]
  have h1 : (∫ x, w x * ‖ψ x‖ ^ 2) - ∫ x, lapR φ x / φ x * ‖ψ x‖ ^ 2 =
      ν * (∫ x, ‖ψ x‖ ^ 2) - 2 * c * ∫ x, φ x ^ 2 * ‖ψ x‖ ^ 2 := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub i1 i2,
      ← integral_sub (i4.const_mul _) (i3.const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    rw [← sub_mul, h.eqn_div]
    ring
  linarith

/-- **The condensate has the lowest Gross-Pitaevskii energy**: every other wave of one atom, here of compact
support, has at least the energy `ν - c∫φ⁴`. -/
theorem le_energy (hc0 : 0 ≤ c) {ψ : Pos 3 → ℂ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ)
    (hn : ∫ x, ‖ψ x‖ ^ 2 = 1) : ν - c * ∫ x, φ x ^ 4 ≤
      (∫ x, gradSq ψ x) + (∫ x, w x * ‖ψ x‖ ^ 2) + c * ∫ x, ‖ψ x‖ ^ 4 := by
  rw [h.oneBody_eq hψ hc, hn, mul_one]
  have h1 : 0 ≤ ∫ x, φ x ^ 2 * gradSq (fun y => (φ y)⁻¹ • ψ y) x :=
    integral_nonneg fun x => mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  have i1 : Integrable fun x => φ x ^ 2 * ‖ψ x‖ ^ 2 := by
    refine ((h.smooth.continuous.pow 2).mul (hψ.continuous.norm.pow 2)).integrable_of_hasCompactSupport
      (hc.mono fun x hx => ?_)
    simp only [mem_support] at hx ⊢
    exact fun h => hx (by simp [h])
  have i2 : Integrable fun x => ‖ψ x‖ ^ 4 := by
    refine (hψ.continuous.norm.pow 4).integrable_of_hasCompactSupport (hc.mono fun x hx => ?_)
    simp only [mem_support] at hx ⊢
    exact fun h => hx (by simp [h])
  have h2 : 0 ≤ (∫ x, φ x ^ 4) - 2 * (∫ x, φ x ^ 2 * ‖ψ x‖ ^ 2) + ∫ x, ‖ψ x‖ ^ 4 := by
    have i3 := h.integrable_four.sub (i1.const_mul 2)
    simp only [Pi.sub_def] at i3
    rw [← integral_const_mul, ← integral_sub h.integrable_four (i1.const_mul 2), ← integral_add i3 i2]
    refine integral_nonneg fun x => ?_
    have := sq_nonneg (φ x ^ 2 - ‖ψ x‖ ^ 2)
    simp only [Pi.zero_apply]
    nlinarith
  have h3 := mul_nonneg hc0 h2
  linarith

/-- **The energy of the condensate** is `ν - c∫φ⁴`. -/
theorem energy_eq (hk : Integrable (gradSq fun x => (φ x : ℂ))) (hw : Integrable fun x => w x * φ x ^ 2) :
    (∫ x, gradSq (fun x => (φ x : ℂ)) x) + (∫ x, w x * φ x ^ 2) + c * (∫ x, φ x ^ 4) =
      ν - c * ∫ x, φ x ^ 4 := by
  have hφ1 : ContDiff ℝ 1 φ := h.smooth.of_le (by norm_num)
  set ψ : ℝ → Pos 3 → ℂ := fun R x => ((cutoff R x * φ x : ℝ) : ℂ) with hψ
  have hψ1 : ∀ R, ContDiff ℝ 1 (ψ R) := fun R => Complex.ofRealCLM.contDiff.comp ((contDiff_cutoff R).mul hφ1)
  have hn : ∀ R x, ‖ψ R x‖ ^ 2 = φ x ^ 2 * cutoff R x ^ 2 := fun R x => by
    rw [hψ, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
  -- the identity with the cut-off
  have h1 : ∀ R > 0, (∫ x, gradSq (ψ R) x) + ∫ x, w x * φ x ^ 2 * cutoff R x ^ 2 =
      (∫ x, φ x ^ 2 * gradSq (fun y => (cutoff R y : ℂ)) x) +
        (ν * (∫ x, φ x ^ 2 * cutoff R x ^ 2) - 2 * c * ∫ x, φ x ^ 4 * cutoff R x ^ 2) := fun R hR => by
    have hc : HasCompactSupport (ψ R) := (compactSupport_cutoff hR).mono fun x hx => by
      simp only [mem_support] at hx ⊢
      exact fun h => hx (by simp [hψ, h])
    have h2 := h.oneBody_eq (hψ1 R) hc
    have h3 : (fun y => (φ y)⁻¹ • ψ R y) = fun y => (cutoff R y : ℂ) := funext fun y => by
      have := (h.pos y).ne'
      rw [hψ, Complex.real_smul, ← Complex.ofReal_mul]
      congr 1
      field_simp
    rw [h3] at h2
    simp only [hn] at h2
    have h4 : ∀ x, φ x ^ 2 * (φ x ^ 2 * cutoff R x ^ 2) = φ x ^ 4 * cutoff R x ^ 2 := fun x => by ring
    simp only [h4, ← mul_assoc (w _)] at h2
    exact h2
  -- the kinetic energy
  have h2 : Tendsto (fun R => ∫ x, gradSq (ψ R) x) atTop (𝓝 (∫ x, gradSq (fun x => (φ x : ℂ)) x)) :=
    tendsto_cutoff_kinetic hφ1 h.integrable_sq hk
  have h3 := h2.add (tendsto_cutoff hw)
  have h4 := (tendsto_cutoff_grad h.integrable_sq fun x => sq_nonneg _).add
    (((tendsto_cutoff h.integrable_sq).const_mul ν).sub ((tendsto_cutoff h.integrable_four).const_mul (2 * c)))
  have h5 := tendsto_nhds_unique (h3.congr' ((eventually_gt_atTop 0).mono h1)) h4
  rw [h.norm] at h5
  linarith

end IsCondensate

/-! ## B. Atoms in a trap -/

section Energy

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ShortRange} {m : ℝ}

/-- The energy of atoms of mass `m` in the trap `V`:
`∑ᵢ ((ħ²/2m) ∫|∇ᵢΨ|² + ∫V(xᵢ)|Ψ|²) + ½ ∑_{i≠j} ∫ V₂(xᵢ - xⱼ)|Ψ|²`, integrated over all space. -/
noncomputable def trapEnergy (m : ℝ) (S : ShortRange) (V : Pos 3 → ℝ) (Ψ : (ι → Pos 3) → ℂ) : ℝ :=
  ∑ i, (ℏ ^ 2 / (2 * m) * (∫ X, gradAt i Ψ X) + ∫ X, V (X i) * ‖Ψ X‖ ^ 2) +
    1 / 2 * ∑ i, ∑ j ∈ univ.erase i, ∫ X, S.potential m (eucl (X i - X j)) * ‖Ψ X‖ ^ 2

lemma trapEnergy_eq (hm : 0 < m) {V : Pos 3 → ℝ} (hV : Continuous V) {Ψ : (ι → Pos 3) → ℂ} (h : IsWave S Ψ)
    (hc : HasCompactSupport Ψ) : trapEnergy m S V Ψ = ℏ ^ 2 / (2 * m) *
      ∫ X, ∑ i, (atomDensity S Ψ i X + V (X i) / (ℏ ^ 2 / (2 * m)) * ‖Ψ X‖ ^ 2) := by
  have hh : 0 < ℏ ^ 2 / (2 * m) := by have := ℏ_pos; positivity
  have i1 := fun i => integrable_gradAt h.contDiff hc i
  have i2 := fun i j => integrable_repulsion hc h i j
  have i3 : ∀ i, Integrable fun X => ∑ j ∈ univ.erase i, S.U (eucl (X i - X j)) * ‖Ψ X‖ ^ 2 := fun i =>
    integrable_finsetSum _ fun j _ => i2 i j
  have i4 : ∀ i, Integrable fun X => atomDensity S Ψ i X := fun i => (i1 i).add (i3 i)
  have i5 : ∀ i, Integrable fun X => V (X i) / (ℏ ^ 2 / (2 * m)) * ‖Ψ X‖ ^ 2 := fun i =>
    integrable_weight hc ((hV.comp (continuous_apply i)).div_const _) h.contDiff.continuous
  have i6 : ∀ i, Integrable fun X => atomDensity S Ψ i X + V (X i) / (ℏ ^ 2 / (2 * m)) * ‖Ψ X‖ ^ 2 :=
    fun i => (i4 i).add (i5 i)
  rw [integral_finsetSum _ fun i _ => i6 i]
  have h1 : ∀ i : ι, ∫ X, (atomDensity S Ψ i X + V (X i) / (ℏ ^ 2 / (2 * m)) * ‖Ψ X‖ ^ 2) =
      (∫ X, gradAt i Ψ X) + (∑ j ∈ univ.erase i, ∫ X, S.U (eucl (X i - X j)) * ‖Ψ X‖ ^ 2) +
        (ℏ ^ 2 / (2 * m))⁻¹ * ∫ X, V (X i) * ‖Ψ X‖ ^ 2 := fun i => by
    rw [integral_add (i4 i) (i5 i), ← integral_const_mul]
    simp only [atomDensity]
    rw [integral_add (i1 i) (i3 i), integral_finsetSum _ fun j _ => i2 i j]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun X => ?_)
    simp only
    ring
  have h2 : ∀ i j : ι, ∫ X, S.potential m (eucl (X i - X j)) * ‖Ψ X‖ ^ 2 =
      2 * (ℏ ^ 2 / (2 * m)) * ∫ X, S.U (eucl (X i - X j)) * ‖Ψ X‖ ^ 2 := fun i j => by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun X => ?_)
    simp only [ShortRange.potential]
    field_simp
  simp only [trapEnergy, h1, h2, sum_add_distrib, ← mul_sum, mul_add]
  rw [mul_inv_cancel_left₀ hh.ne']
  ring

/-- The energy of a wave of any norm. -/
lemma trapEnergy_const_mul (hm : 0 < m) {V : Pos 3 → ℝ} (hV : Continuous V) {Ψ : (ι → Pos 3) → ℂ}
    (h : IsWave S Ψ) (hc : HasCompactSupport Ψ) (z : ℂ) :
    trapEnergy m S V (fun X => z * Ψ X) = ‖z‖ ^ 2 * trapEnergy m S V Ψ := by
  rw [trapEnergy_eq hm hV (h.const_mul z) (hc.mul_left (f := fun _ => z)), trapEnergy_eq hm hV h hc]
  simp only [atomDensity_const_mul h, norm_mul, mul_pow]
  rw [mul_left_comm, ← integral_const_mul (‖z‖ ^ 2)]
  congr 2
  ext X
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by ring

end Energy

/-- The energies of `N` bosons of mass `m` in the trap `V`, in all waves of compact support that are symmetric
under exchange and have the norm one. -/
def trapEnergies (m : ℝ) (S : ShortRange) (V : Pos 3 → ℝ) (N : ℕ) : Set ℝ :=
  {E | ∃ Ψ : (Fin N → Pos 3) → ℂ, IsWave S Ψ ∧ HasCompactSupport Ψ ∧
    (∀ (σ : Equiv.Perm (Fin N)) X, Ψ (X ∘ σ) = Ψ X) ∧ ∫ X, ‖Ψ X‖ ^ 2 = 1 ∧ trapEnergy m S V Ψ = E}

/-- **The lowest energy of `N` bosons in the trap `V`**, as an infimum. -/
noncomputable def trapGround (m : ℝ) (S : ShortRange) (V : Pos 3 → ℝ) (N : ℕ) : ℝ := sInf (trapEnergies m S V N)

/-- The trap `V`, made larger by the factor `L`: `L⁻² V(x/L)`. All energies of one atom in it are smaller by
the factor `L²`. A harmonic trap of frequency `ω` becomes one of frequency `ω/L²`. -/
noncomputable def stretch (V : Pos 3 → ℝ) (L : ℝ) (x : Pos 3) : ℝ := L⁻¹ ^ 2 * V (L⁻¹ • x)

/-! ## C. The limit -/

variable {S : ShortRange} {m : ℝ}

/-- A positive solution of the stationary Gross-Pitaevskii equation is a condensate, in units of `ħ²/2m`. -/
lemma isCondensate_of_gp (hm : 0 < m) {g μ : ℝ} {V φ : Pos 3 → ℝ} (hV : Continuous V) (hφ : ContDiff ℝ 2 φ)
    (hpos : ∀ x, 0 < φ x) (heq : ∀ x, gpOperator m g V (fun x => (φ x : ℂ)) x = μ • (φ x : ℂ))
    (hn : ∫ x, φ x ^ 2 = 1) (hdecay : Tendsto φ (cocompact (Pos 3)) (𝓝 0)) :
    IsCondensate (fun x => V x / (ℏ ^ 2 / (2 * m))) (g / (2 * (ℏ ^ 2 / (2 * m)))) (μ / (ℏ ^ 2 / (2 * m))) φ where
  smooth := hφ
  potential := hV.div_const _
  pos := hpos
  eqn x := by
    have hh : 0 < ℏ ^ 2 / (2 * m) := by have := ℏ_pos; positivity
    have h1 := heq x
    rw [gpOperator, lap_ofReal hφ] at h1
    simp only [Complex.real_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h1
    have h2 : -(ℏ ^ 2 / (2 * m) * lapR φ x) + V x * φ x + g * φ x ^ 2 * φ x = μ * φ x := by exact_mod_cast h1
    generalize ℏ ^ 2 / (2 * m) = κ at hh h2
    field_simp
    linear_combination h2
  norm := hn
  decay := hdecay

/-- The Gross-Pitaevskii energy of a condensate. -/
lemma gpEnergy_eq (hm : 0 < m) {g ν : ℝ} {V φ : Pos 3 → ℝ}
    (h : IsCondensate (fun x => V x / (ℏ ^ 2 / (2 * m))) (g / (2 * (ℏ ^ 2 / (2 * m)))) ν φ)
    (hf : FiniteEnergy V fun x => (φ x : ℂ)) :
    gpEnergy m g V (fun x => (φ x : ℂ)) =
      ℏ ^ 2 / (2 * m) * (ν - g / (2 * (ℏ ^ 2 / (2 * m))) * ∫ x, φ x ^ 4) := by
  have hh : 0 < ℏ ^ 2 / (2 * m) := by have := ℏ_pos; positivity
  have e2 : ∀ x, ‖(φ x : ℂ)‖ ^ 2 = φ x ^ 2 := fun x => by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have e4 : ∀ x, ‖(φ x : ℂ)‖ ^ 4 = φ x ^ 4 := fun x => by
    rw [show 4 = 2 * 2 from rfl, pow_mul, e2, ← pow_mul]
  have hw := hf.potential
  simp only [e2] at hw
  have h1 := h.energy_eq hf.kinetic (by
    refine (hw.div_const (ℏ ^ 2 / (2 * m))).congr (ae_of_all _ fun x => ?_)
    simp only
    ring)
  have h2 : ∫ x, V x / (ℏ ^ 2 / (2 * m)) * φ x ^ 2 = (∫ x, V x * φ x ^ 2) / (ℏ ^ 2 / (2 * m)) := by
    rw [← integral_div]
    exact integral_congr_ae (ae_of_all _ fun x => by simp only; ring)
  rw [h2] at h1
  rw [gpEnergy, oneBody, ← h1]
  simp only [e2, e4]
  generalize ℏ ^ 2 / (2 * m) = κ at hh
  field_simp

/-- **The energy of a dilute gas in a trap is the Gross-Pitaevskii energy with `g = 4πħ²a/m`.**

`N` bosons with a repulsive interaction of finite range, of any strength, are in the trap `V` made larger by the
factor `L = λN`. So `Na/L` stays fixed while `N` grows, and the gas gets dilute. Then the lowest energy per atom,
times `L²`, tends to the Gross-Pitaevskii energy `∫((ħ²/2m)|∇φ|² + Vφ² + ½(Ng/L)φ⁴)`, with `Ng/L = g/λ`.

The state `φ` is given here: a positive solution of the stationary Gross-Pitaevskii equation for one atom, twice
continuously differentiable, normalised, of finite energy, and zero at infinity. `tendsto_trapGround_lowestGP` in
`GroundLimit` needs no such state. -/
theorem tendsto_trapGround (hm : 0 < m) (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r) {lam : ℝ} (hlam : 0 < lam) {μ : ℝ}
    {V φ : Pos 3 → ℝ} (hV : Continuous V) (hφ : ContDiff ℝ 2 φ) (hpos : ∀ x, 0 < φ x)
    (heq : ∀ x, gpOperator m (pairCoupling m S / lam) V (fun x => (φ x : ℂ)) x = μ • (φ x : ℂ))
    (hn : ∫ x, φ x ^ 2 = 1) (hdecay : Tendsto φ (cocompact (Pos 3)) (𝓝 0))
    (hf : FiniteEnergy V fun x => (φ x : ℂ)) :
    Tendsto (fun N : ℕ => (lam * N) ^ 2 * trapGround m S (stretch V (lam * N)) N / N) atTop
      (𝓝 (gpEnergy m (pairCoupling m S / lam) V fun x => (φ x : ℂ))) := by
  have hh : 0 < ℏ ^ 2 / (2 * m) := by have := ℏ_pos; positivity
  have h := isCondensate_of_gp hm hV hφ hpos heq hn hdecay
  rw [gpEnergy_eq hm h hf]
  have hc : pairCoupling m S / lam / (2 * (ℏ ^ 2 / (2 * m))) = 4 * Real.pi * S.scatteringLength / lam := by
    have := ℏ_pos
    rw [pairCoupling]
    field_simp
  rw [hc] at h ⊢
  set κ := ℏ ^ 2 / (2 * m) with hκ
  set e := μ / κ - 4 * Real.pi * S.scatteringLength / lam * ∫ x, φ x ^ 4 with he
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨N₁, h1⟩ := trap_lower hU hlam h (by positivity : 0 < ε / κ / 2)
  obtain ⟨N₂, h2⟩ := trap_upper hU hlam h (by positivity : 0 < ε / κ / 2)
  refine ⟨max (max N₁ N₂) 1, fun N hN => ?_⟩
  have hN1 := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN2 := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (le_max_right _ _).trans hN
  set L := lam * N with hL
  have hL0 : 0 < L := by positivity
  have hVs : Continuous (stretch V L) := continuous_const.mul (hV.comp (continuous_const_smul L⁻¹))
  have hE : ∀ Ψ : (Fin N → Pos 3) → ℂ, IsWave S Ψ → HasCompactSupport Ψ →
      L ^ 2 * trapEnergy m S (stretch V L) Ψ = κ * (L ^ 2 * ∫ X, ∑ i, (atomDensity S Ψ i X +
        (L⁻¹ ^ 2 * (V (L⁻¹ • X i) / κ)) * ‖Ψ X‖ ^ 2)) := fun Ψ g1 g2 => by
    rw [trapEnergy_eq hm hVs g1 g2, mul_left_comm]
    simp only [stretch, mul_div_assoc, ← hκ]
  -- every energy is above the bound
  have hlow : ∀ E ∈ trapEnergies m S (stretch V L) N, κ * (N * (e - ε / κ / 2)) / L ^ 2 ≤ E := by
    rintro _ ⟨Ψ, g1, g2, -, g3, rfl⟩
    rw [div_le_iff₀ (by positivity), mul_comm _ (L ^ 2), hE Ψ g1 g2]
    have := h1 N hN1 Ψ g1 g2
    rw [g3, mul_one] at this
    exact mul_le_mul_of_nonneg_left this hh.le
  -- and one is below the other
  obtain ⟨Ψ, g1, g2, g3, g4, g5⟩ := h2 N hN2
  set n := ∫ X, ‖Ψ X‖ ^ 2 with hn'
  have hz : ‖(((√n)⁻¹ : ℝ) : ℂ)‖ ^ 2 = n⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt g4.le]
  have hmem : n⁻¹ * trapEnergy m S (stretch V L) Ψ ∈ trapEnergies m S (stretch V L) N := by
    refine ⟨fun X => (((√n)⁻¹ : ℝ) : ℂ) * Ψ X, g1.const_mul _, g2.mul_left (f := fun _ => _),
      fun σ X => by simp only [g3], ?_, ?_⟩
    · simp only [norm_mul, mul_pow, hz]
      rw [integral_const_mul, ← hn', inv_mul_cancel₀ g4.ne']
    · rw [trapEnergy_const_mul hm hVs g1 g2, hz]
  have hup : L ^ 2 * (n⁻¹ * trapEnergy m S (stretch V L) Ψ) ≤ κ * (N * (e + ε / κ / 2)) := by
    rw [mul_left_comm, hE Ψ g1 g2, inv_mul_le_iff₀ g4]
    refine (mul_le_mul_of_nonneg_left g5 hh.le).trans (le_of_eq ?_)
    ring
  have k1 : κ * (N * (e - ε / κ / 2)) / L ^ 2 ≤ trapGround m S (stretch V L) N := le_csInf ⟨_, hmem⟩ hlow
  have k2 : trapGround m S (stretch V L) N ≤ n⁻¹ * trapEnergy m S (stretch V L) Ψ := csInf_le ⟨_, hlow⟩ hmem
  rw [div_le_iff₀ (by positivity)] at k1
  have k3 := (mul_le_mul_of_nonneg_left k2 (sq_nonneg L)).trans hup
  have e1 : κ * (ε / κ / 2) = ε / 2 := by field_simp
  rw [Real.dist_eq, abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hN0]
    nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hN0]
    nlinarith

/-- The same for a state of lowest Gross-Pitaevskii energy, which solves the equation. -/
theorem tendsto_trapGround_of_minimiser (hm : 0 < m) (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r) {lam : ℝ}
    (hlam : 0 < lam) {V φ : Pos 3 → ℝ} (hV : Continuous V) (hφ : ContDiff ℝ 2 φ) (hpos : ∀ x, 0 < φ x)
    (hmin : IsMinimiser m (pairCoupling m S / lam) V fun x => (φ x : ℂ))
    (hn : ∫ x, φ x ^ 2 = 1) (hdecay : Tendsto φ (cocompact (Pos 3)) (𝓝 0))
    (hf : FiniteEnergy V fun x => (φ x : ℂ)) :
    Tendsto (fun N : ℕ => (lam * N) ^ 2 * trapGround m S (stretch V (lam * N)) N / N) atTop
      (𝓝 (gpEnergy m (pairCoupling m S / lam) V fun x => (φ x : ℂ))) := by
  have hn' : ∫ x, ‖(φ x : ℂ)‖ ^ 2 = 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hn
  exact tendsto_trapGround hm hU hlam hV hφ hpos (GrossPitaevskii.stationary_of_minimiser
    (Complex.ofRealCLM.contDiff.comp hφ) hV hf (by rw [hn']; exact one_pos) hmin) hn hdecay hf

end PhyslibColdAtoms.DiluteGas
