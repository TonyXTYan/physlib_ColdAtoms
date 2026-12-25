/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.LegendreProjections
import PhyslibColdAtoms.Scattering.WaveFarAway

/-!
# The optical theorem and the balance on a sphere of momenta

## Overview

An elastic collision keeps the energy, so the atoms stay on a sphere of momenta `|K| = k`. An amplitude
`f(e → n) = Σ (2l+1) f_l P_l(n·e)` whose waves obey `Im f_l = k|f_l|²` keeps the number of atoms on it.

## Key results

* `integral_norm_sq_add_scatterOn` : the balance for any continuous symmetric amplitude `K` with
  `∫ K(e, n) conj K(e', n) dΩ(n) = (4π/k) Im K(e, e')`.
* `integral_waveSum_mul_conj` : a sum of partial waves has this property.
* `integral_norm_sq_waveSum` : **the optical theorem**, `∫ |f(e → n)|² dΩ(n) = (4π/k) Im f(e → e)`.
* `integral_norm_sq_add_scattered` : **no atoms are lost on the sphere**, for any continuous beam.

## Hypotheses

`Σ (2l+1)|f_l| < ∞` and `Im f_l = k|f_l|²`. `AtomsConserved` proves both for two atoms.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate

/-! ## A. Continuous kernels on the directions -/

section Kernel

variable {K F : Direction → Direction → ℂ} {g : Direction → ℂ}

lemma continuous_right (h : Continuous fun y : Direction × Direction => K y.1 y.2) (e : Direction) : Continuous (K e) :=
  h.comp (by fun_prop : Continuous fun n : Direction => (e, n))

lemma continuous_swap (h : Continuous fun y : Direction × Direction => K y.1 y.2) :
    Continuous fun y : Direction × Direction => K y.2 y.1 :=
  h.comp (by fun_prop : Continuous fun y : Direction × Direction => (y.2, y.1))

/-- The order of two integrals over the directions does not matter. -/
lemma integral_directions_swap (h : Continuous fun y : Direction × Direction => F y.1 y.2) :
    ∫ x, ∫ y, F x y ∂solidAngle ∂solidAngle = ∫ y, ∫ x, F x y ∂solidAngle ∂solidAngle :=
  integral_integral_swap_of_hasCompactSupport h (HasCompactSupport.of_compactSpace _)

lemma continuous_integral_directions (h : Continuous fun y : Direction × Direction => F y.1 y.2) :
    Continuous fun x => ∫ y, F x y ∂solidAngle := by
  have := continuous_parametric_integral_of_continuous (μ := solidAngle) (f := F) h (isCompact_univ (X := Direction))
  simpa only [Measure.restrict_univ] using this

/-- The scattered atoms of a beam `g`: `∫ g(e) K(e, n) dΩ(e)`. -/
noncomputable def scatterOn (K : Direction → Direction → ℂ) (g : Direction → ℂ) (n : Direction) : ℂ :=
  ∫ e, g e * K e n ∂solidAngle

/-- What the beam loses. -/
noncomputable def beamLoss (K : Direction → Direction → ℂ) (g : Direction → ℂ) : ℂ :=
  ∫ n, conj (g n) * ∫ e, g e * ((K e n).im : ℝ) ∂solidAngle ∂solidAngle

variable (hK : Continuous fun y : Direction × Direction => K y.1 y.2) (hg : Continuous g)
include hK hg

lemma continuous_scatterOn : Continuous (scatterOn K g) :=
  continuous_integral_directions (F := fun n e => g e * K e n) ((hg.comp continuous_snd).mul (continuous_swap hK))

lemma integral_scatterOn_mul_conj {a : ℝ}
    (ho : ∀ e e', ∫ n, K e n * conj (K e' n) ∂solidAngle = (a * (K e e').im : ℝ)) :
    ∫ n, scatterOn K g n * conj (scatterOn K g n) ∂solidAngle = a * beamLoss K g := by
  have cc := Complex.continuous_conj
  have cA := continuous_scatterOn hK hg
  have cS := continuous_swap hK
  have cg1 : Continuous fun y : Direction × Direction => g y.1 := hg.comp continuous_fst
  have cg2 : Continuous fun y : Direction × Direction => g y.2 := hg.comp continuous_snd
  have cA1 : Continuous fun y : Direction × Direction => scatterOn K g y.1 := cA.comp continuous_fst
  have cI : Continuous fun y : Direction × Direction => (((K y.1 y.2).im : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (Complex.continuous_im.comp hK)
  have s1 : ∫ n, scatterOn K g n * conj (scatterOn K g n) ∂solidAngle =
      ∫ e, g e * ∫ n, K e n * conj (scatterOn K g n) ∂solidAngle ∂solidAngle := by
    have h1 : ∀ n, scatterOn K g n * conj (scatterOn K g n) = ∫ e, g e * K e n * conj (scatterOn K g n) ∂solidAngle :=
      fun n => by rw [integral_mul_const]; rfl
    have h2 : ∀ e, g e * ∫ n, K e n * conj (scatterOn K g n) ∂solidAngle = ∫ n, g e * K e n * conj (scatterOn K g n) ∂solidAngle :=
      fun e => by simp only [mul_assoc]; rw [integral_const_mul]
    simp only [h1, h2]
    exact integral_directions_swap (F := fun n e => g e * K e n * conj (scatterOn K g n)) ((cg2.mul cS).mul (cc.comp cA1))
  have s2 : ∀ e, ∫ n, K e n * conj (scatterOn K g n) ∂solidAngle = ∫ e', conj (g e') * (a * ((K e e').im : ℝ)) ∂solidAngle := fun e => by
    have h1 : ∀ n, K e n * conj (scatterOn K g n) = ∫ e', K e n * (conj (g e') * conj (K e' n)) ∂solidAngle := fun n => by
      rw [integral_const_mul, scatterOn, ← integral_conj]; simp only [map_mul]
    have h2 : ∀ e', conj (g e') * (a * ((K e e').im : ℝ)) = ∫ n, K e n * (conj (g e') * conj (K e' n)) ∂solidAngle := fun e' => by
      have h3 := ho e e'
      push_cast at h3
      rw [← h3, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun n => by ring)
    simp only [h1, h2]
    exact integral_directions_swap (F := fun n e' => K e n * (conj (g e') * conj (K e' n)))
      (((continuous_right hK e).comp continuous_fst).mul ((cc.comp cg2).mul (cc.comp cS)))
  rw [s1]
  simp only [s2]
  have h1 : ∀ e, g e * ∫ e', conj (g e') * (a * ((K e e').im : ℝ)) ∂solidAngle =
      ∫ e', a * (conj (g e') * (g e * ((K e e').im : ℝ))) ∂solidAngle := fun e => by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun e' => by ring)
  simp only [h1]
  rw [integral_directions_swap (F := fun e e' => a * (conj (g e') * (g e * ((K e e').im : ℝ))))
    (continuous_const.mul ((cc.comp cg2).mul (cg1.mul cI))), beamLoss, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun e' => ?_)
  dsimp only
  rw [integral_const_mul, integral_const_mul]

lemma integral_interference (hs : ∀ e n, K e n = K n e) :
    ∫ n, (conj (g n) * scatterOn K g n - g n * conj (scatterOn K g n)) ∂solidAngle = 2 * Complex.I * beamLoss K g := by
  have cc := Complex.continuous_conj
  have cA := continuous_scatterOn hK hg
  have cS := continuous_swap hK
  have cg1 : Continuous fun y : Direction × Direction => g y.1 := hg.comp continuous_fst
  have cg2 : Continuous fun y : Direction × Direction => g y.2 := hg.comp continuous_snd
  have h3 : ∫ n, g n * conj (scatterOn K g n) ∂solidAngle =
      ∫ n, conj (g n) * ∫ e, g e * conj (K e n) ∂solidAngle ∂solidAngle := by
    have e1 : ∀ n, g n * conj (scatterOn K g n) = ∫ e, g n * (conj (g e) * conj (K e n)) ∂solidAngle := fun n => by
      rw [integral_const_mul, scatterOn, ← integral_conj]; simp only [map_mul]
    have e2 : ∀ e, conj (g e) * ∫ n, g n * conj (K n e) ∂solidAngle = ∫ n, g n * (conj (g e) * conj (K e n)) ∂solidAngle := fun e => by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun n => by dsimp only; rw [hs n e]; ring)
    simp only [e1, e2]
    exact integral_directions_swap (F := fun n e => g n * (conj (g e) * conj (K e n)))
      (cg1.mul ((cc.comp cg2).mul (cc.comp cS)))
  have i1 : Integrable (fun n => conj (g n) * scatterOn K g n) solidAngle := integrable_direction ((cc.comp hg).mul cA)
  have i2 : Integrable (fun n => g n * conj (scatterOn K g n)) solidAngle := integrable_direction (hg.mul (cc.comp cA))
  have cB : Continuous fun n => ∫ e, g e * conj (K e n) ∂solidAngle :=
    continuous_integral_directions (F := fun n e => g e * conj (K e n)) (cg2.mul (cc.comp cS))
  have i3 : Integrable (fun n => conj (g n) * ∫ e, g e * conj (K e n) ∂solidAngle) solidAngle :=
    integrable_direction ((cc.comp hg).mul cB)
  rw [integral_sub i1 i2, h3, beamLoss, ← integral_const_mul, ← integral_sub i1 i3]
  refine integral_congr_ae (ae_of_all _ fun n => ?_)
  dsimp only
  have cn : Continuous fun e => K e n := continuous_right (K := fun n e => K e n) cS n
  have j1 : Integrable (fun e => g e * K e n) solidAngle := integrable_direction (hg.mul cn)
  have j2 : Integrable (fun e => g e * conj (K e n)) solidAngle := integrable_direction (hg.mul (cc.comp cn))
  have h4 : scatterOn K g n - ∫ e, g e * conj (K e n) ∂solidAngle = 2 * Complex.I * ∫ e, g e * ((K e n).im : ℝ) ∂solidAngle := by
    rw [scatterOn, ← integral_sub j1 j2, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun e => ?_)
    have := Complex.sub_conj (K e n)
    push_cast at this
    linear_combination g e * this
  linear_combination conj (g n) * h4

/-- **The balance on a sphere**: with the optical theorem between two beams, nothing is lost. -/
theorem integral_norm_sq_add_scatterOn (hs : ∀ e n, K e n = K n e) {k : ℝ} (hk : 0 < k)
    (ho : ∀ e e', ∫ n, K e n * conj (K e' n) ∂solidAngle = (4 * Real.pi / k * (K e e').im : ℝ)) :
    ∫ n, ‖g n + Complex.I * k / (2 * Real.pi) * scatterOn K g n‖ ^ 2 ∂solidAngle = ∫ n, ‖g n‖ ^ 2 ∂solidAngle := by
  have cc := Complex.continuous_conj
  have cA := continuous_scatterOn hK hg
  have h1 := integral_scatterOn_mul_conj hK hg ho
  have h2 := integral_interference hK hg hs
  generalize scatterOn K g = A at *
  generalize beamLoss K g = R at *
  have hpt : ∀ n, ((‖g n + Complex.I * k / (2 * Real.pi) * A n‖ ^ 2 : ℝ) : ℂ) = (‖g n‖ ^ 2 : ℝ) +
      (Complex.I * k / (2 * Real.pi) * (conj (g n) * A n - g n * conj (A n)) + (k / (2 * Real.pi)) ^ 2 * (A n * conj (A n))) := fun n => by
    simp only [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_add, map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
    linear_combination (-(k / (2 * Real.pi)) ^ 2 * A n * conj (A n)) * Complex.I_sq
  have i0 : Integrable (fun n => ((‖g n‖ ^ 2 : ℝ) : ℂ)) solidAngle :=
    integrable_direction (Complex.continuous_ofReal.comp (hg.norm.pow 2))
  have i1 : Integrable (fun n => Complex.I * k / (2 * Real.pi) * (conj (g n) * A n - g n * conj (A n))) solidAngle :=
    integrable_direction (continuous_const.mul (((cc.comp hg).mul cA).sub (hg.mul (cc.comp cA))))
  have i2 : Integrable (fun n => (k / (2 * Real.pi) : ℂ) ^ 2 * (A n * conj (A n))) solidAngle :=
    integrable_direction (continuous_const.mul (cA.mul (cc.comp cA)))
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, ← integral_complex_ofReal]
  simp only [hpt]
  have i3 : Integrable (fun n => Complex.I * k / (2 * Real.pi) * (conj (g n) * A n - g n * conj (A n)) +
      (k / (2 * Real.pi) : ℂ) ^ 2 * (A n * conj (A n))) solidAngle := i1.add i2
  rw [integral_add i0 i3, integral_add i1 i2, integral_const_mul, integral_const_mul, h1, h2]
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp
  linear_combination (4 * k * R) * Complex.I_sq

end Kernel

/-! ## B. An amplitude made of partial waves -/

/-- `Σ (2l+1) f_l P_l(n·e)`. -/
noncomputable def waveSum (f : ℕ → ℂ) (e n : Direction) : ℂ :=
  ∑' l, (2 * l + 1) * f l * (legendre l (inner ℝ (n : Space3) (e : Space3)) : ℝ)

section WaveSum

variable {f : ℕ → ℂ} (hs : Summable fun l : ℕ => (2 * (l : ℝ) + 1) * ‖f l‖)

lemma norm_sumTerm_le (f : ℕ → ℂ) (l : ℕ) (e n : Direction) :
    ‖(2 * l + 1) * f l * (legendre l (inner ℝ (n : Space3) (e : Space3)) : ℝ)‖ ≤ (2 * (l : ℝ) + 1) * ‖f l‖ := by
  have h1 := abs_legendre_le_one l (by simpa using abs_real_inner_le_norm (n : Space3) (e : Space3))
  have h2 : ‖(2 * l + 1 : ℂ)‖ = 2 * (l : ℝ) + 1 := by
    rw [show (2 * l + 1 : ℂ) = ((2 * l + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [norm_mul, norm_mul, h2, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (by positivity) h1

lemma continuous_sumTerm (f : ℕ → ℂ) (l : ℕ) : Continuous fun y : Direction × Direction =>
    (2 * l + 1) * f l * (legendre l (inner ℝ (y.2 : Space3) (y.1 : Space3)) : ℝ) :=
  continuous_const.mul (Complex.continuous_ofReal.comp ((continuous_legendre l).comp
    ((continuous_subtype_val.comp continuous_snd).inner (continuous_subtype_val.comp continuous_fst))))

lemma waveSum_symm (f : ℕ → ℂ) (e n : Direction) : waveSum f e n = waveSum f n e := by
  simp only [waveSum, real_inner_comm]

include hs

lemma summable_sumTerm (e n : Direction) :
    Summable fun l : ℕ => (2 * l + 1) * f l * (legendre l (inner ℝ (n : Space3) (e : Space3)) : ℝ) :=
  .of_norm_bounded hs fun l => norm_sumTerm_le f l e n

lemma continuous_waveSum : Continuous fun y : Direction × Direction => waveSum f y.1 y.2 :=
  continuous_tsum (continuous_sumTerm f) hs fun l y => norm_sumTerm_le f l y.1 y.2

lemma continuous_waveSum_right (e : Direction) : Continuous (waveSum f e) :=
  continuous_right (K := waveSum f) (continuous_waveSum hs) e

/-- A continuous weight goes through the sum over the waves. -/
lemma hasSum_integral_waveSum {g : Direction → ℂ} (hg : Continuous g) (e : Direction) :
    HasSum (fun l : ℕ => (2 * l + 1) * f l * ∫ n : Direction, (legendre l (inner ℝ (n : Space3) (e : Space3)) : ℝ) * g n
      ∂solidAngle) (∫ n, waveSum f e n * g n ∂solidAngle) := by
  obtain ⟨M, hM⟩ := (isCompact_univ (X := Direction)).exists_bound_of_continuousOn hg.continuousOn
  have hc : ∀ l : ℕ, Continuous fun n : Direction =>
      (2 * l + 1) * f l * (legendre l (inner ℝ (n : Space3) (e : Space3)) : ℝ) * g n := fun l =>
    ((continuous_sumTerm f l).comp (by fun_prop : Continuous fun n : Direction => (e, n))).mul hg
  have h := hasSum_integral_of_dominated_convergence (μ := solidAngle)
    (F := fun (l : ℕ) (n : Direction) => (2 * l + 1) * f l * (legendre l (inner ℝ (n : Space3) (e : Space3)) : ℝ) * g n)
    (f := fun n => waveSum f e n * g n) (fun l _ => (2 * (l : ℝ) + 1) * ‖f l‖ * M)
    (fun l => (hc l).aestronglyMeasurable) (fun l => ae_of_all _ fun n => by
      rw [norm_mul]
      exact mul_le_mul (norm_sumTerm_le f l e n) (hM n (mem_univ _)) (norm_nonneg _) (by positivity))
    (ae_of_all _ fun n => hs.mul_right M) (integrable_const _)
    (ae_of_all _ fun n => (summable_sumTerm hs e n).hasSum.mul_right (g n))
  refine h.congr_fun fun l => ?_
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun n => by ring)

/-- The amplitude, projected on one wave. -/
lemma integral_waveSum_mul_legendre (m : ℕ) (e e' : Direction) :
    ∫ n : Direction, waveSum f e n * (legendre m (inner ℝ (n : Space3) (e' : Space3)) : ℝ) ∂solidAngle =
      4 * Real.pi * f m * (legendre m (inner ℝ (e : Space3) (e' : Space3)) : ℝ) := by
  have hc : Continuous fun n : Direction => ((legendre m (inner ℝ (n : Space3) (e' : Space3)) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((continuous_legendre m).comp (continuous_inner_direction _))
  have h := hasSum_integral_waveSum hs hc e
  have h1 : ∀ l : ℕ, ∫ n : Direction, ((legendre l (inner ℝ (n : Space3) (e : Space3)) : ℝ) : ℂ) *
      (legendre m (inner ℝ (n : Space3) (e' : Space3)) : ℝ) ∂solidAngle =
      ((∫ n : Direction, legendre l (inner ℝ (n : Space3) (e : Space3)) * legendre m (inner ℝ (n : Space3) (e' : Space3))
        ∂solidAngle : ℝ) : ℂ) := fun l => by
    rw [← integral_complex_ofReal]; simp only [Complex.ofReal_mul]
  simp only [h1] at h
  refine h.unique ?_
  have h2 := hasSum_single (f := fun l : ℕ => (2 * l + 1) * f l *
      ((∫ n : Direction, legendre l (inner ℝ (n : Space3) (e : Space3)) * legendre m (inner ℝ (n : Space3) (e' : Space3))
        ∂solidAngle : ℝ) : ℂ)) m fun l hl => by
    simp only [integral_legendre_mul_of_ne hl, Complex.ofReal_zero, mul_zero]
  rw [integral_legendre_mul_self] at h2
  convert h2 using 1
  have h3 : (2 * m + 1 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * m + 1 : ℝ) ≠ 0)
  push_cast
  field_simp

variable {k : ℝ} (hk : 0 < k) (hu : ∀ l, (f l).im = k * ‖f l‖ ^ 2)
include hk hu

/-- **The optical theorem between two beams**: `∫ f(e → n) conj f(e' → n) dΩ(n) = (4π/k) Im f(e → e')`. -/
theorem integral_waveSum_mul_conj (e e' : Direction) :
    ∫ n, waveSum f e n * conj (waveSum f e' n) ∂solidAngle = (4 * Real.pi / k * (waveSum f e e').im : ℝ) := by
  have h := hasSum_integral_waveSum hs (Complex.continuous_conj.comp (continuous_waveSum_right hs e)) e'
  have e1 : ∀ l : ℕ, ∫ n : Direction, ((legendre l (inner ℝ (n : Space3) (e' : Space3)) : ℝ) : ℂ) * conj (waveSum f e n)
      ∂solidAngle = conj (4 * Real.pi * f l * (legendre l (inner ℝ (e : Space3) (e' : Space3)) : ℝ)) := fun l => by
    rw [← integral_waveSum_mul_legendre hs, ← integral_conj]
    exact integral_congr_ae (ae_of_all _ fun n => by simp only [map_mul, Complex.conj_ofReal]; ring)
  simp only [Function.comp, e1] at h
  have h2 : HasSum (fun l : ℕ => (((2 * l + 1) * f l * (legendre l (inner ℝ (e' : Space3) (e : Space3)) : ℝ) : ℂ)).im)
      (waveSum f e e').im := Complex.hasSum_im (summable_sumTerm hs e e').hasSum
  have h3 := (Complex.hasSum_ofReal.2 (h2.mul_left (4 * Real.pi / k)))
  have h4 : ∫ n, waveSum f e' n * conj (waveSum f e n) ∂solidAngle = (4 * Real.pi / k * (waveSum f e e').im : ℝ) := by
    refine h.unique (h3.congr_fun fun l => ?_)
    have e2 : ((2 * l + 1) * f l * (legendre l (inner ℝ (e' : Space3) (e : Space3)) : ℝ) : ℂ).im =
        (2 * l + 1) * (k * ‖f l‖ ^ 2) * legendre l (inner ℝ (e' : Space3) (e : Space3)) := by
      rw [Complex.im_mul_ofReal, ← hu, show (2 * l + 1 : ℂ) = ((2 * l + 1 : ℝ) : ℂ) by push_cast; ring, Complex.im_ofReal_mul]
    rw [e2]
    have e3 : f l * conj (f l) = (‖f l‖ ^ 2 : ℝ) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    simp only [map_mul, Complex.conj_ofReal, map_ofNat, real_inner_comm]
    push_cast at e3 ⊢
    field_simp
    linear_combination (legendre l (inner ℝ (e : Space3) (e' : Space3)) : ℂ) * (2 * l + 1) * e3
  have h5 := congrArg conj h4
  rw [Complex.conj_ofReal, ← integral_conj] at h5
  rw [← h5]
  exact integral_congr_ae (ae_of_all _ fun n => by simp only [map_mul, Complex.conj_conj]; ring)

/-- **The optical theorem**: the scattered atoms in all directions, `∫ |f(e → n)|² dΩ(n) = (4π/k) Im f(e → e)`. -/
theorem integral_norm_sq_waveSum (e : Direction) :
    ∫ n, ‖waveSum f e n‖ ^ 2 ∂solidAngle = 4 * Real.pi / k * (waveSum f e e).im := by
  have h := integral_waveSum_mul_conj hs hk hu e e
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

/-- **No atoms are lost on a sphere of momenta**: the beam `g` and the scattered atoms
`(ik/2π) ∫ g(e) f(e → n) dΩ(e)`, with their interference, hold as many atoms as the beam. -/
theorem integral_norm_sq_add_scattered {g : Direction → ℂ} (hg : Continuous g) :
    ∫ n, ‖g n + Complex.I * k / (2 * Real.pi) * ∫ e, g e * waveSum f e n ∂solidAngle‖ ^ 2 ∂solidAngle =
      ∫ n, ‖g n‖ ^ 2 ∂solidAngle :=
  integral_norm_sq_add_scatterOn (continuous_waveSum hs) hg (waveSum_symm f) hk (integral_waveSum_mul_conj hs hk hu)

end WaveSum

end PhyslibColdAtoms.Scattering
