/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Condensate.Bogoliubov
import PhyslibColdAtoms.Condensate.GrossPitaevskii

/-!
# Small disturbances of a uniform condensate

## Overview

The uniform state `√n e^{-iμt/ħ}` with `μ = gn` solves the time-dependent Gross-Pitaevskii equation
without a trap. Disturb it, `ψ = e^{-iμt/ħ}(√n + sφ)`, and ask how badly `ψ` fails to be a solution.
The answer is exact: the failure is a polynomial of third degree in `s`, and its first-order part is
the linearised equation that `Bogoliubov.linearised_iff` starts from. That equation is therefore a
derivative and not an assumption.

## Key results

* `residual_disturbed` : the failure to solve the equation is
  `e^{-iμt/ħ}(s Lφ - s² g√n(2|φ|² + φ²) - s³ g|φ|²φ)`, with
  `Lφ = iħ∂ₜφ + (ħ²/2m)Δφ - gn(φ + φ*)`.
* `hasDerivAt_residual` : so its derivative at `s = 0` is `e^{-iμt/ħ} Lφ`.
* `wave_iff` : for a wave of wave number `k` in any direction, that derivative vanishes everywhere if
  and only if the amplitudes solve the Bogoliubov-de Gennes equations.
* `spectrum` : such a wave exists if and only if `(ħω)² = ε(ε + 2gn)`.
* `residual_wave_le` : it solves the full equation up to an error of order `s²`, uniformly in space
  and time.

## What is assumed

Only the time-dependent Gross-Pitaevskii equation. Not proved: that a true solution which starts near
such a wave stays near it.
-/

namespace PhyslibColdAtoms.Linearised

open Finset Constants ManyAtoms GrossPitaevskii
open Complex (I)
open scoped ComplexConjugate

variable {d : ℕ} {m g n : ℝ}

/-- How far `ψ` is from solving the Gross-Pitaevskii equation without a trap,
`iħ∂ₜψ - (-(ħ²/2m)Δψ + g|ψ|²ψ)`. -/
noncomputable def residual (m g : ℝ) (ψ : ℝ → Pos d → ℂ) (t : ℝ) (x : Pos d) : ℂ :=
  I * ℏ * deriv (fun t => ψ t x) t - gpOperator m g 0 (ψ t) x

/-- The phase factor `e^{-iμt/ħ}`, `μ = gn`. -/
noncomputable def phase (G t : ℝ) : ℂ := Complex.exp (((-(G / ℏ * t) : ℝ) : ℂ) * I)

/-- The disturbed condensate `e^{-iμt/ħ}(√n + sφ)`. -/
noncomputable def disturbed (g n s : ℝ) (φ : ℝ → Pos d → ℂ) (t : ℝ) (x : Pos d) : ℂ :=
  phase (g * n) t * (√n + s * φ t x)

/-- `Lφ = iħ∂ₜφ + (ħ²/2m)Δφ - G(φ + φ*)`. -/
noncomputable def linear (m G : ℝ) (φ : ℝ → Pos d → ℂ) (t : ℝ) (x : Pos d) : ℂ :=
  I * ℏ * deriv (fun t => φ t x) t + (ℏ ^ 2 / (2 * m) : ℝ) * lap (φ t) x -
    G * (φ t x + conj (φ t x))

theorem norm_phase (G t : ℝ) : ‖phase G t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem hasDerivAt_phase (G t : ℝ) :
    HasDerivAt (phase G) (phase G t * (((-(G / ℏ) : ℝ) : ℂ) * I)) t := by
  have h : HasDerivAt (fun s : ℝ => -(G / ℏ * s)) (-(G / ℏ)) t := by
    simpa using ((hasDerivAt_id t).const_mul (G / ℏ)).fun_neg
  exact (h.ofReal_comp.mul_const I).cexp

theorem lap_affine {φ : Pos d → ℂ} (hφ : ContDiff ℝ 2 φ) (c b s : ℂ) (x : Pos d) :
    lap (fun x => c * (b + s * φ x)) x = c * (s * lap φ x) := by
  have h1 : ∀ a, partialD a (fun x => c * (b + s * φ x)) = fun x => c * s * partialD a φ x := by
    intro a
    funext y
    have h2 := (((hφ.differentiable two_ne_zero y).hasFDerivAt.const_mul s).const_add b).const_mul c
    rw [partialD, h2.fderiv]
    change c * (s * partialD a φ y) = _
    ring
  simp only [lap, h1, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [partialD_const_mul ((contDiff_partialD hφ a).differentiable one_ne_zero x)]
  ring

/-- **Expansion about the uniform condensate**, exact in the size `s` of the disturbance. -/
theorem residual_disturbed (hn : 0 ≤ n) {φ : ℝ → Pos d → ℂ} {t : ℝ} {x : Pos d}
    (ht : DifferentiableAt ℝ (fun t => φ t x) t) (hx : ContDiff ℝ 2 (φ t)) (s : ℝ) :
    residual m g (disturbed g n s φ) t x = phase (g * n) t *
      (s * linear m (g * n) φ t x -
        s ^ 2 * (g * √n * (2 * (‖φ t x‖ ^ 2 : ℝ) + φ t x ^ 2)) -
          s ^ 3 * (g * (‖φ t x‖ ^ 2 : ℝ) * φ t x)) := by
  have hh : ((ℏ : ℝ) : ℂ) ≠ 0 := ℏ_ofReal_ne_zero
  have hd := (hasDerivAt_phase (g * n) t).mul ((ht.hasDerivAt.const_mul (s : ℂ)).const_add (√n : ℂ))
  have hl := lap_affine hx (phase (g * n) t) √n s x
  have hsq : ((√n : ℝ) : ℂ) ^ 2 = n := by exact_mod_cast Real.sq_sqrt hn
  have hns : ((‖φ t x‖ ^ 2 : ℝ) : ℂ) = φ t x * conj (φ t x) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hN : ((‖disturbed g n s φ t x‖ ^ 2 : ℝ) : ℂ) =
      (√n + s * φ t x) * (√n + s * conj (φ t x)) := by
    rw [disturbed, norm_mul, norm_phase, one_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    simp
  have hd' : deriv (fun t => disturbed g n s φ t x) t = _ := hd.deriv
  rw [residual, hd', gpOperator]
  simp only [Pi.zero_apply, zero_smul, add_zero, Complex.real_smul]
  rw [show lap (disturbed g n s φ t) x = _ from hl, Complex.ofReal_mul g, hN, hns, linear, disturbed]
  push_cast
  have hq : (ℏ : ℂ) * ((g : ℂ) * n / ℏ) = g * n := by field_simp
  linear_combination (-(phase (g * n) t * (√n + s * φ t x) * ((ℏ : ℂ) * ((g : ℂ) * n / ℏ)))) *
    Complex.I_sq + phase (g * n) t * (√n + s * φ t x) * hq -
      phase (g * n) t * g * (√n + s * (2 * φ t x + conj (φ t x))) * hsq

/-- The uniform condensate solves the equation. -/
theorem residual_uniform (hn : 0 ≤ n) (t : ℝ) (x : Pos d) :
    residual m g (fun t _ => phase (g * n) t * √n) t x = 0 := by
  have h := residual_disturbed (m := m) (g := g) hn (φ := fun _ _ => (0 : ℂ)) (t := t) (x := x)
    (differentiableAt_const _) contDiff_const 0
  have e : (disturbed g n 0 fun _ _ => (0 : ℂ)) = fun (t : ℝ) (_ : Pos d) => phase (g * n) t * √n := by
    funext t x; simp [disturbed]
  rw [e] at h
  rw [h]; simp

/-- **The linearised equation is the derivative of the Gross-Pitaevskii equation** at the uniform
condensate, in the direction `φ`. -/
theorem hasDerivAt_residual (hn : 0 ≤ n) {φ : ℝ → Pos d → ℂ} {t : ℝ} {x : Pos d}
    (ht : DifferentiableAt ℝ (fun t => φ t x) t) (hx : ContDiff ℝ 2 (φ t)) :
    HasDerivAt (fun s : ℝ => residual m g (disturbed g n s φ) t x)
      (phase (g * n) t * linear m (g * n) φ t x) 0 := by
  have h : (fun s : ℝ => residual m g (disturbed g n s φ) t x) = _ :=
    funext fun s => residual_disturbed hn ht hx s
  rw [h]
  have hs : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 0 := (hasDerivAt_id (0 : ℝ)).ofReal_comp
  refine ((((hs.mul_const _).sub ((hs.pow 2).mul_const _)).sub
    ((hs.pow 3).mul_const _)).const_mul _).congr_deriv ?_
  simp

/-! ## Waves -/

/-- The wave `u e^{i(ky-ωt)} + v e^{-i(ky-ωt)}`, `y = e·x`, travelling along the unit vector `e`. -/
noncomputable def wave (u v k ω : ℝ) (e : Pos d) (t : ℝ) (x : Pos d) : ℂ :=
  Bogoliubov.ripple u v k ω t (∑ a, e a * x a)

theorem contDiff_ripple (u v k ω t : ℝ) : ContDiff ℝ 2 (Bogoliubov.ripple u v k ω t) := by
  have h : ContDiff ℝ 2 fun x : ℝ => (x : ℂ) := Complex.ofRealCLM.contDiff
  unfold Bogoliubov.ripple
  fun_prop

/-- `Δ` of a function of `e·x` is its second derivative, for a unit vector `e`. -/
theorem lap_plane {F : ℝ → ℂ} (hF : ContDiff ℝ 2 F) {e : Pos d} (he : ∑ a, e a ^ 2 = 1) (x : Pos d) :
    lap (fun x => F (∑ a, e a * x a)) x = deriv (deriv F) (∑ a, e a * x a) := by
  let ℓ : Pos d →L[ℝ] ℝ := ∑ a, e a • ContinuousLinearMap.proj a
  have hℓ : ∀ x, ℓ x = ∑ a, e a * x a := fun x => by simp [ℓ]
  have hs : ∀ a, ℓ (Pi.single a 1) = e a := fun a => by
    rw [hℓ, sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]; simp
  have h1 : ∀ {f : ℝ → ℂ}, Differentiable ℝ f → ∀ a,
      partialD a (fun x => f (ℓ x)) = fun x => (e a : ℂ) * deriv f (ℓ x) := by
    intro f hf a
    funext y
    have h2 := ((hf (ℓ y)).hasDerivAt.hasFDerivAt).comp y ℓ.hasFDerivAt
    rw [partialD, show (fun x => f (ℓ x)) = f ∘ ℓ from rfl, h2.fderiv]
    simp [hs]
  have hF₁ : ContDiff ℝ 1 fun y => fderiv ℝ F y 1 :=
    (hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hF' : Differentiable ℝ (deriv F) := hF₁.differentiable one_ne_zero
  simp only [← hℓ]
  simp only [lap, h1 (hF.differentiable two_ne_zero)]
  have h3 : ∀ a, partialD a (fun x => (e a : ℂ) * deriv F (ℓ x)) x =
      ((e a ^ 2 : ℝ) : ℂ) * deriv (deriv F) (ℓ x) := fun a => by
    have h4 : DifferentiableAt ℝ (fun x => deriv F (ℓ x)) x := (hF' _).comp x ℓ.differentiableAt
    rw [partialD_const_mul h4, h1 hF']
    push_cast; ring
  rw [sum_congr rfl fun a _ => h3 a, ← sum_mul, ← Complex.ofReal_sum, he, Complex.ofReal_one, one_mul]

variable {u v k ω : ℝ} {e : Pos d}

theorem linear_wave (he : ∑ a, e a ^ 2 = 1) (G t : ℝ) (x : Pos d) :
    linear m G (wave u v k ω e) t x =
      I * ℏ * deriv (fun t => Bogoliubov.ripple u v k ω t (∑ a, e a * x a)) t -
        (-(ℏ ^ 2 / (2 * m) : ℝ) * deriv (deriv fun y => Bogoliubov.ripple u v k ω t y) (∑ a, e a * x a) +
          G * (Bogoliubov.ripple u v k ω t (∑ a, e a * x a) +
            conj (Bogoliubov.ripple u v k ω t (∑ a, e a * x a)))) := by
  have h := lap_plane (contDiff_ripple u v k ω t) he x
  rw [linear, show lap (wave u v k ω e t) x = _ from h]
  simp only [wave]
  ring

theorem differentiable_wave_time (t : ℝ) (x : Pos d) :
    DifferentiableAt ℝ (fun t => wave u v k ω e t x) t := by
  have h : Differentiable ℝ fun x : ℝ => (x : ℂ) := Complex.ofRealCLM.differentiable
  unfold wave Bogoliubov.ripple
  fun_prop

theorem contDiff_wave (t : ℝ) : ContDiff ℝ 2 (wave u v k ω e t) := by
  unfold wave
  exact (contDiff_ripple u v k ω t).comp (by fun_prop)

/-- **Bogoliubov-de Gennes equations from the Gross-Pitaevskii equation.** A small wave on a uniform
condensate solves the equation to first order, everywhere and at all times, if and only if
`(ε + gn)u + gn v = ħω u` and `gn u + (ε + gn)v = -ħω v`. -/
theorem wave_iff (hn : 0 ≤ n) (hk : k ≠ 0) (he : ∑ a, e a ^ 2 = 1) :
    (∀ t x, HasDerivAt (fun s : ℝ => residual m g (disturbed g n s (wave u v k ω e)) t x) 0 0) ↔
      (Bogoliubov.kinetic m k + g * n) * u + g * n * v = ℏ * ω * u ∧
        g * n * u + (Bogoliubov.kinetic m k + g * n) * v = -(ℏ * ω * v) := by
  rw [← Bogoliubov.linearised_iff hk]
  have h0 : ∀ t x, HasDerivAt (fun s : ℝ => residual m g (disturbed g n s (wave u v k ω e)) t x) 0 0 ↔
      linear m (g * n) (wave u v k ω e) t x = 0 := fun t x => by
    have h1 := hasDerivAt_residual (m := m) (g := g) hn (differentiable_wave_time (u := u) (v := v)
      (k := k) (ω := ω) (e := e) t x) (contDiff_wave t)
    have hp : phase (g * n) t ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_phase]; exact one_ne_zero)
    refine ⟨fun h2 => (mul_eq_zero.1 (h1.unique h2)).resolve_left hp, fun h2 => ?_⟩
    rwa [h2, mul_zero] at h1
  simp only [h0, linear_wave he, sub_eq_zero]
  refine ⟨fun h t y => ?_, fun h t x => h t _⟩
  have h2 := h t (y • e)
  have h3 : ∑ a, e a * (y • e) a = y := by
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← mul_one y, ← he, mul_sum]
    exact sum_congr rfl fun a _ => by rw [← mul_sum, he]; ring
  rwa [h3] at h2

/-- **The Bogoliubov spectrum, from the Gross-Pitaevskii equation**: a wave with wave number `k` and
frequency `ω` can travel on the condensate, to first order in its size, if and only if
`(ħω)² = ε(ε + 2gn)`. -/
theorem spectrum (hn : 0 ≤ n) (hk : k ≠ 0) (he : ∑ a, e a ^ 2 = 1) :
    (∃ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) ∧ ∀ t x,
      HasDerivAt (fun s : ℝ => residual m g (disturbed g n s (wave u v k ω e)) t x) 0 0) ↔
        (ℏ * ω) ^ 2 = Bogoliubov.kinetic m k * (Bogoliubov.kinetic m k + 2 * (g * n)) := by
  simp only [wave_iff hn hk he]
  exact Bogoliubov.bdg_nontrivial_iff

theorem norm_wave_le (t : ℝ) (x : Pos d) : ‖wave u v k ω e t x‖ ≤ |u| + |v| := by
  have h : ∀ r : ℝ, ‖Complex.exp (I * r)‖ = 1 := fun r => by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I r
  unfold wave Bogoliubov.ripple
  set y := ∑ a, e a * x a
  have h1 : I * ((k : ℂ) * (y : ℝ) - ω * t) = I * ((k * y - ω * t : ℝ) : ℂ) := by push_cast; ring
  have h2 : -(I * ((k * y - ω * t : ℝ) : ℂ)) = I * ((-(k * y - ω * t) : ℝ) : ℂ) := by push_cast; ring
  rw [h1, h2]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_mul, norm_mul, h, h, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_one, mul_one]

/-- **How good the linearised solution is**: with amplitudes from the Bogoliubov-de Gennes equations,
the disturbed condensate solves the full Gross-Pitaevskii equation up to an error of second order in
`s`, the same bound at all places and times. -/
theorem residual_wave_le (hn : 0 ≤ n) (hk : k ≠ 0) (he : ∑ a, e a ^ 2 = 1)
    (h1 : (Bogoliubov.kinetic m k + g * n) * u + g * n * v = ℏ * ω * u)
    (h2 : g * n * u + (Bogoliubov.kinetic m k + g * n) * v = -(ℏ * ω * v)) (s t : ℝ) (x : Pos d) :
    ‖residual m g (disturbed g n s (wave u v k ω e)) t x‖ ≤
      s ^ 2 * (|g| * (3 * √n * (|u| + |v|) ^ 2 + |s| * (|u| + |v|) ^ 3)) := by
  have hlin : linear m (g * n) (wave u v k ω e) t x = 0 := by
    rw [linear_wave he, sub_eq_zero]
    exact (Bogoliubov.linearised_iff hk).2 ⟨h1, h2⟩ t _
  have hM := norm_wave_le (u := u) (v := v) (k := k) (ω := ω) (e := e) t x
  rw [residual_disturbed hn (differentiable_wave_time t x) (contDiff_wave t), hlin, norm_mul, norm_phase,
    one_mul, mul_zero, zero_sub]
  set z := wave u v k ω e t x
  set M := |u| + |v|
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  have n1 : ‖(s : ℂ) ^ 2 * (g * √n * (2 * (‖z‖ ^ 2 : ℝ) + z ^ 2))‖ ≤ s ^ 2 * (|g| * (3 * √n * M ^ 2)) := by
    rw [norm_mul, norm_pow, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_of_nonneg (Real.sqrt_nonneg n), sq_abs]
    have h3 : ‖2 * ((‖z‖ ^ 2 : ℝ) : ℂ) + z ^ 2‖ ≤ 3 * M ^ 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), norm_pow, Complex.norm_ofNat]
      have := pow_le_pow_left₀ (norm_nonneg _) hM 2
      linarith
    calc _ ≤ s ^ 2 * (|g| * √n * (3 * M ^ 2)) := by gcongr
      _ = _ := by ring
  have n2 : ‖(s : ℂ) ^ 3 * (g * (‖z‖ ^ 2 : ℝ) * z)‖ ≤ s ^ 2 * (|g| * (|s| * M ^ 3)) := by
    rw [norm_mul, norm_pow, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg ‖z‖)]
    calc |s| ^ 3 * (|g| * ‖z‖ ^ 2 * ‖z‖) = |s| ^ 2 * (|g| * (|s| * ‖z‖ ^ 3)) := by ring
      _ ≤ |s| ^ 2 * (|g| * (|s| * M ^ 3)) := by gcongr
      _ = _ := by rw [sq_abs]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg]
  calc _ ≤ s ^ 2 * (|g| * (3 * √n * M ^ 2)) + s ^ 2 * (|g| * (|s| * M ^ 3)) := add_le_add n1 n2
    _ = _ := by ring

end PhyslibColdAtoms.Linearised
