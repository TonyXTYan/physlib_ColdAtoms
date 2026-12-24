/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Star
import Physlib.QuantumMechanics.PlanckConstant

/-!
# Bogoliubov excitations of a uniform condensate

## Overview

A uniform condensate of density `n` with contact interaction `g` has excitations of energy
`E(k) = √(ε(ε + 2gn))`, `ε = ħ²k²/2m`. The dispersion follows from each of two standard starting
points:

* the Gross-Pitaevskii equation, linearised about the uniform solution, derived in `Linearised`;
* the quadratic (Bogoliubov) Hamiltonian of the pair of modes `k`, `-k`, derived in
  `PairHamiltonian`.

## Key results

* `linearised_iff` : `u e^{i(kx-ωt)} + v e^{-i(kx-ωt)}` solves the linearised equation if and only
  if `(u, v)` solves the Bogoliubov-de Gennes equations.
* `bdg_nontrivial_iff` : those have a non-zero solution if and only if `(ħω)² = ε(ε + 2gn)`.
* `diagonalise` : with bosonic operators and `u² - v² = 1`, the pair Hamiltonian is
  `E(α†α + β†β) + E - ε - gn`.
* `energy_eq_sound`, `tendsto_sound` : `E² = (ħck)² + ε²` with `c = √(gn/m)`, and `E/ħk → c`.
* `tendsto_free` : `E - ε → gn` for large `k`.
* `landau` : `E/ħk > c` for every `k > 0`, and `c` is the largest such bound: Landau's critical
  velocity is the speed of sound.
* `unstable_iff` : for attraction, `E² < 0` exactly for `0 < ħ²k² < 4m|g|n`.
-/

namespace PhyslibColdAtoms.Bogoliubov

open Filter Topology Constants
open Complex (I)
open scoped ComplexConjugate

/-! ## A. The dispersion -/

/-- Kinetic energy `ε = ħ²k²/2m`. -/
noncomputable def kinetic (m k : ℝ) : ℝ := ℏ ^ 2 * k ^ 2 / (2 * m)

/-- `E(k) = √(ε(ε + 2gn))`; the interaction energy `gn` is the single parameter `G`. -/
noncomputable def energy (m G k : ℝ) : ℝ := √(kinetic m k * (kinetic m k + 2 * G))

/-- Speed of sound `c = √(gn/m)`. -/
noncomputable def soundSpeed (m G : ℝ) : ℝ := √(G / m)

variable {m G k : ℝ}

theorem kinetic_nonneg (hm : 0 < m) (k : ℝ) : 0 ≤ kinetic m k := by
  rw [kinetic]; positivity

theorem kinetic_pos (hm : 0 < m) (hk : k ≠ 0) : 0 < kinetic m k := by
  have h1 := ℏ_pos
  rw [kinetic]; positivity

theorem energy_sq (hm : 0 < m) (hG : 0 ≤ G) (k : ℝ) :
    energy m G k ^ 2 = kinetic m k * (kinetic m k + 2 * G) := by
  have h := kinetic_nonneg hm k
  rw [energy, Real.sq_sqrt (by positivity)]

/-- `E² = (ħck)² + ε²`: sound and free motion add like the sides of a right triangle. -/
theorem energy_eq_sound (hm : 0 < m) (hG : 0 ≤ G) (k : ℝ) :
    energy m G k ^ 2 = (ℏ * soundSpeed m G * k) ^ 2 + kinetic m k ^ 2 := by
  rw [energy_sq hm hG, mul_pow, mul_pow, soundSpeed, Real.sq_sqrt (by positivity)]
  rw [kinetic]; field_simp; ring

theorem energy_pos (hm : 0 < m) (hG : 0 ≤ G) (hk : k ≠ 0) : 0 < energy m G k := by
  have h := kinetic_pos hm hk
  exact Real.sqrt_pos.2 (by positivity)

/-- Without interactions the excitations are free atoms. -/
theorem energy_free (hm : 0 < m) (k : ℝ) : energy m 0 k = kinetic m k := by
  rw [energy, mul_zero, add_zero, Real.sqrt_mul_self (kinetic_nonneg hm k)]

/-- `E/ħk = √(c² + (ħk/2m)²)`. -/
theorem energy_div (hm : 0 < m) (hG : 0 ≤ G) (hk : 0 < k) :
    energy m G k / (ℏ * k) = √(G / m + (ℏ * k / (2 * m)) ^ 2) := by
  have h1 := ℏ_pos
  have hp : 0 < (ℏ : ℝ) * k := mul_pos h1 hk
  rw [← Real.sqrt_sq (div_pos (energy_pos hm hG hk.ne') hp).le, div_pow, energy_sq hm hG, kinetic]
  congr 1
  field_simp
  ring

/-- **Sound**: `E/ħk → c` for long waves. -/
theorem tendsto_sound (hm : 0 < m) (hG : 0 ≤ G) :
    Tendsto (fun k => energy m G k / (ℏ * k)) (𝓝[>] 0) (𝓝 (soundSpeed m G)) := by
  have hc : ContinuousAt (fun k : ℝ => √(G / m + (ℏ * k / (2 * m)) ^ 2)) 0 := by fun_prop
  have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [mul_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k) using (energy_div hm hG hk).symm

/-- **Free atoms**: `E - ε → gn` for short waves, a constant shift. -/
theorem tendsto_free (hm : 0 < m) (hG : 0 ≤ G) :
    Tendsto (fun k => energy m G k - kinetic m k) atTop (𝓝 G) := by
  have hkin : Tendsto (fun k => kinetic m k) atTop atTop := by
    have h := (tendsto_pow_atTop (α := ℝ) (n := 2) two_ne_zero).const_mul_atTop
      (show 0 < (ℏ : ℝ) ^ 2 / (2 * m) by have := ℏ_pos; positivity)
    exact h.congr fun k => by rw [kinetic]; ring
  have hc : Tendsto (fun e : ℝ => 2 * G / (√(1 + 2 * G / e) + 1)) atTop (𝓝 G) := by
    have h1 : Tendsto (fun e : ℝ => 2 * G / e) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 : ContinuousAt (fun y : ℝ => 2 * G / (√(1 + y) + 1)) 0 := by
      have h3 : Continuous fun y : ℝ => √(1 + y) + 1 :=
        (Real.continuous_sqrt.comp (continuous_const.add continuous_id)).add continuous_const
      refine continuousAt_const.div h3.continuousAt ?_
      exact (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) one_pos).ne'
    have h3 := h2.tendsto.comp h1
    have e : 2 * G / (√(1 + 0) + 1) = G := by rw [add_zero, Real.sqrt_one]; ring
    rw [e] at h3
    exact h3
  refine (hc.comp hkin).congr' ?_
  filter_upwards [hkin.eventually_gt_atTop 0] with k hk
  simp only [Function.comp, energy]
  set e := kinetic m k
  have h1 : √(e * (e + 2 * G)) = e * √(1 + 2 * G / e) := by
    rw [show e * (e + 2 * G) = e ^ 2 * (1 + 2 * G / e) by field_simp,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hk.le]
  have h2 := Real.sq_sqrt (show 0 ≤ 1 + 2 * G / e by positivity)
  rw [h1]
  set r := √(1 + 2 * G / e)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have h3 : e * (r ^ 2 - 1) = 2 * G := by rw [h2]; field_simp; ring
  rw [div_eq_iff (by positivity), ← h3]; ring

/-- **Landau's criterion.** An obstacle moving at speed `v` can create an excitation `k` only if
`v ≥ E/ħk`. That ratio is above the speed of sound for every `k`, and comes as close to it as one
likes, so the critical velocity is `c`. -/
theorem landau (hm : 0 < m) (hG : 0 ≤ G) :
    (∀ k, 0 < k → soundSpeed m G < energy m G k / (ℏ * k)) ∧
      IsGLB ((fun k => energy m G k / (ℏ * k)) '' Set.Ioi 0) (soundSpeed m G) := by
  have h1 : ∀ k, 0 < k → soundSpeed m G < energy m G k / (ℏ * k) := fun k hk => by
    rw [energy_div hm hG hk, soundSpeed]
    refine Real.sqrt_lt_sqrt (by positivity) (lt_add_of_pos_right _ ?_)
    have := ℏ_pos
    positivity
  refine ⟨h1, ?_, fun b hb => ?_⟩
  · rintro _ ⟨k, hk, rfl⟩; exact (h1 k hk).le
  · refine ge_of_tendsto (tendsto_sound hm hG) ?_
    filter_upwards [self_mem_nhdsWithin] with k hk using hb ⟨k, hk, rfl⟩

/-- **Collapse for attraction.** For `g < 0` the squared frequency `ε(ε + 2gn)` is negative exactly
for the long waves `0 < ħ²k² < 4m|g|n`. -/
theorem unstable_iff (hm : 0 < m) :
    kinetic m k * (kinetic m k + 2 * G) < 0 ↔ k ≠ 0 ∧ ℏ ^ 2 * k ^ 2 < 4 * m * -G := by
  have h0 := kinetic_nonneg hm k
  have e : kinetic m k + 2 * G < 0 ↔ (ℏ : ℝ) ^ 2 * k ^ 2 < 4 * m * -G := by
    rw [kinetic, ← lt_neg_iff_add_neg, div_lt_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith
  constructor
  · intro h
    have hk : k ≠ 0 := by rintro rfl; simp [kinetic] at h
    exact ⟨hk, e.1 (by by_contra h2; exact absurd h (not_lt.2 (mul_nonneg h0 (not_lt.1 h2))))⟩
  · rintro ⟨hk, h⟩
    exact mul_neg_of_pos_of_neg (kinetic_pos hm hk) (e.2 h)

/-! ## B. From the linearised Gross-Pitaevskii equation -/

/-- The wave `u e^{iθ} + v e^{-iθ}`, `θ = kx - ωt`, with real `u` and `v`. -/
noncomputable def ripple (u v k ω t x : ℝ) : ℂ :=
  u * Complex.exp (I * (k * x - ω * t)) + v * Complex.exp (-(I * (k * x - ω * t)))

/-- The uniform state `√n e^{-iμt/ħ}` solves the Gross-Pitaevskii equation
`iħψ' = -(ħ²/2m)ψ'' + g|ψ|²ψ` when `μ = gn`. -/
theorem uniform_solves (g : ℝ) {n : ℝ} (hn : 0 ≤ n) (t : ℝ) :
    let ψ : ℝ → ℂ := fun t => √n * Complex.exp (-(I * (g * n / ℏ * t)))
    I * ℏ * deriv ψ t = g * (Complex.normSq (ψ t) : ℂ) * ψ t := by
  intro ψ
  have hh : ((ℏ : ℝ) : ℂ) ≠ 0 := ℏ_ofReal_ne_zero
  have hns : Complex.normSq (ψ t) = n := by
    have e : ψ t = √n * Complex.exp (((-(g * n / ℏ * t) : ℝ) : ℂ) * I) := by
      simp only [ψ]; push_cast; ring_nf
    rw [e, Complex.normSq_mul, Complex.normSq_ofReal, Real.mul_self_sqrt hn, Complex.normSq_eq_norm_sq,
      Complex.norm_exp_ofReal_mul_I]
    simp
  have hd : HasDerivAt ψ (√n * (Complex.exp (-(I * (g * n / ℏ * t))) * -(I * (g * n / ℏ)))) t := by
    have h1 : HasDerivAt (fun t : ℝ => -(I * ((g : ℂ) * n / ℏ * t))) (-(I * (g * n / ℏ))) t := by
      have := (((hasDerivAt_id t).ofReal_comp.const_mul ((g : ℂ) * n / ℏ)).const_mul I).fun_neg
      simpa using this
    exact h1.cexp.const_mul _
  rw [hd.deriv, hns]
  simp only [ψ]
  have hq : ((ℏ : ℝ) : ℂ) * ((g : ℂ) * n / ℏ) = g * n := by field_simp
  linear_combination (-(√n * Complex.exp (-(I * (g * n / ℏ * t))) * (ℏ * ((g : ℂ) * n / ℏ)))) *
    Complex.I_sq + √n * Complex.exp (-(I * (g * n / ℏ * t))) * hq

/-- Small disturbances `φ` of the uniform state, `ψ = e^{-iμt/ħ}(√n + φ)`, obey the linearised
equation `iħφ' = -(ħ²/2m)φ'' + gn(φ + φ*)`; `Linearised.hasDerivAt_residual` derives it. A ripple solves it for all times
and places if and only if its amplitudes solve the **Bogoliubov-de Gennes equations**
`(ε + gn)u + gn v = ħω u` and `gn u + (ε + gn)v = -ħω v`. -/
theorem linearised_iff (hk : k ≠ 0) {u v ω : ℝ} :
    (∀ t x, I * ℏ * deriv (fun t => ripple u v k ω t x) t =
        -(ℏ ^ 2 / (2 * m) : ℝ) * deriv (deriv fun x => ripple u v k ω t x) x +
          G * (ripple u v k ω t x + conj (ripple u v k ω t x))) ↔
      (kinetic m k + G) * u + G * v = ℏ * ω * u ∧ G * u + (kinetic m k + G) * v = -(ℏ * ω * v) := by
  have dt : ∀ t x, deriv (fun t => ripple u v k ω t x) t =
      -(I * ω) * u * Complex.exp (I * (k * x - ω * t)) +
        I * ω * v * Complex.exp (-(I * (k * x - ω * t))) := by
    intro t x
    have h1 : HasDerivAt (fun t : ℝ => I * ((k : ℂ) * x - ω * t)) (-(I * ω)) t := by
      have := ((((hasDerivAt_id t).ofReal_comp.const_mul (ω : ℂ))).const_sub ((k : ℂ) * x)).const_mul I
      simpa using this
    have h2 := (h1.cexp.const_mul (u : ℂ)).fun_add (h1.fun_neg.cexp.const_mul (v : ℂ))
    refine (h2.deriv).trans ?_
    ring
  have dx : ∀ (a b : ℂ) (t x : ℝ), HasDerivAt (fun x : ℝ =>
      a * Complex.exp (I * (k * x - ω * t)) + b * Complex.exp (-(I * (k * x - ω * t))))
      (I * k * a * Complex.exp (I * (k * x - ω * t)) +
        -(I * k) * b * Complex.exp (-(I * (k * x - ω * t)))) x := by
    intro a b t x
    have h1 : HasDerivAt (fun x : ℝ => I * ((k : ℂ) * x - ω * t)) (I * k) x := by
      have := ((((hasDerivAt_id x).ofReal_comp.const_mul (k : ℂ))).sub_const ((ω : ℂ) * t)).const_mul I
      simpa using this
    have h2 := (h1.cexp.const_mul a).fun_add (h1.fun_neg.cexp.const_mul b)
    refine h2.congr_deriv ?_
    ring
  have dxx : ∀ t x, deriv (deriv fun x => ripple u v k ω t x) x = -(k : ℂ) ^ 2 * ripple u v k ω t x := by
    intro t x
    have e : (deriv fun x => ripple u v k ω t x) = fun x : ℝ =>
        I * k * u * Complex.exp (I * (k * x - ω * t)) +
          -(I * k) * v * Complex.exp (-(I * (k * x - ω * t))) := by
      ext y; exact (dx u v t y).deriv
    rw [e, (dx _ _ t x).deriv, ripple]
    linear_combination ((k : ℂ) ^ 2 * (u * Complex.exp (I * (k * x - ω * t)) +
      v * Complex.exp (-(I * (k * x - ω * t))))) * Complex.I_sq
  have hcj : ∀ t x, conj (ripple u v k ω t x) = ripple v u k ω t x := by
    intro t x
    simp only [ripple, map_add, map_mul, ← Complex.exp_conj, map_neg, map_sub, Complex.conj_I,
      Complex.conj_ofReal, neg_mul, neg_neg]
    ring
  have key : ∀ t x, I * ℏ * deriv (fun t => ripple u v k ω t x) t -
      (-(ℏ ^ 2 / (2 * m) : ℝ) * deriv (deriv fun x => ripple u v k ω t x) x +
          G * (ripple u v k ω t x + conj (ripple u v k ω t x))) =
      ((ℏ * ω * u - ((kinetic m k + G) * u + G * v) : ℝ) : ℂ) * Complex.exp (I * (k * x - ω * t)) -
        ((ℏ * ω * v + (G * u + (kinetic m k + G) * v) : ℝ) : ℂ) *
          Complex.exp (-(I * (k * x - ω * t))) := by
    intro t x
    rw [dt, dxx, hcj]
    simp only [ripple, kinetic]
    push_cast
    linear_combination (-(ℏ : ℂ) * ω * u * Complex.exp (I * (k * x - ω * t)) +
      ℏ * ω * v * Complex.exp (-(I * (k * x - ω * t)))) * Complex.I_sq
  constructor
  · intro h
    set a := ℏ * ω * u - ((kinetic m k + G) * u + G * v) with ha
    set b := ℏ * ω * v + (G * u + (kinetic m k + G) * v) with hb
    have h' : ∀ x : ℝ, (a : ℂ) * Complex.exp (I * (k * x)) - b * Complex.exp (-(I * (k * x))) = 0 := by
      intro x
      have h1 := key 0 x
      rw [sub_eq_zero.2 (h 0 x)] at h1
      simpa using h1.symm
    have h0 : (a : ℂ) - b = 0 := by simpa using h' 0
    have h1 : (a : ℂ) + b = 0 := by
      have h2 := h' (Real.pi / 2 / k)
      have e : I * ((k : ℂ) * ((Real.pi / 2 / k : ℝ) : ℂ)) = Real.pi / 2 * I := by
        have : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk
        push_cast; field_simp
      rw [e, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I] at h2
      have h3 : I * ((a : ℂ) + b) = 0 := by linear_combination h2
      exact (mul_eq_zero.1 h3).resolve_left Complex.I_ne_zero
    have ha0 : a = 0 := by
      have : (a : ℂ) = 0 := by linear_combination (h0 + h1) / 2
      exact_mod_cast this
    have hb0 : b = 0 := by
      have : (b : ℂ) = 0 := by linear_combination (h1 - h0) / 2
      exact_mod_cast this
    constructor <;> linarith
  · rintro ⟨h1, h2⟩ t x
    refine sub_eq_zero.1 ((key t x).trans ?_)
    rw [show ℏ * ω * u - ((kinetic m k + G) * u + G * v) = 0 by linarith,
      show ℏ * ω * v + (G * u + (kinetic m k + G) * v) = 0 by linarith]
    simp

/-- **The Bogoliubov dispersion.** The Bogoliubov-de Gennes equations for the energy `w = ħω` have a
solution other than `u = v = 0` if and only if `w² = ε(ε + 2gn)`. -/
theorem bdg_nontrivial_iff {e w : ℝ} :
    (∃ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) ∧ (e + G) * u + G * v = w * u ∧ G * u + (e + G) * v = -(w * v)) ↔
      w ^ 2 = e * (e + 2 * G) := by
  constructor
  · rintro ⟨u, v, h, h1, h2⟩
    have hu : (w ^ 2 - e * (e + 2 * G)) * u = 0 := by
      linear_combination -(w + (e + G)) * h1 + G * h2
    have hv : (w ^ 2 - e * (e + 2 * G)) * v = 0 := by
      linear_combination (w - (e + G)) * h2 + G * h1
    rcases h with h | h
    · linarith [(mul_eq_zero.1 hu).resolve_right h]
    · linarith [(mul_eq_zero.1 hv).resolve_right h]
  · intro h
    by_cases hG : G = 0
    · subst hG
      have h' : (w - e) * (w + e) = 0 := by linear_combination h
      rcases mul_eq_zero.1 h' with h0 | h0
      · exact ⟨1, 0, Or.inl one_ne_zero, by linarith, by ring⟩
      · exact ⟨0, 1, Or.inr one_ne_zero, by ring, by linarith⟩
    · refine ⟨-G, e + G - w, Or.inl (neg_ne_zero.2 hG), by ring, ?_⟩
      linear_combination -h

/-! ## C. From the pair Hamiltonian -/

/-- Weights of the Bogoliubov transformation, `u² = ((ε + gn)/E + 1)/2`. -/
noncomputable def uAmp (m G k : ℝ) : ℝ := √(((kinetic m k + G) / energy m G k + 1) / 2)

/-- `v² = ((ε + gn)/E - 1)/2`. It is usually read as the mean number of atoms in mode `k` at zero
temperature; that reading is not proved here. -/
noncomputable def vAmp (m G k : ℝ) : ℝ := √(((kinetic m k + G) / energy m G k - 1) / 2)

theorem energy_le (hm : 0 < m) (hG : 0 ≤ G) (k : ℝ) : energy m G k ≤ kinetic m k + G := by
  have h := kinetic_nonneg hm k
  exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_nonneg G]⟩

theorem amp_sq (hm : 0 < m) (hG : 0 ≤ G) (hk : k ≠ 0) :
    uAmp m G k ^ 2 = ((kinetic m k + G) / energy m G k + 1) / 2 ∧
      vAmp m G k ^ 2 = ((kinetic m k + G) / energy m G k - 1) / 2 := by
  have h1 := energy_pos hm hG hk
  have h2 : 1 ≤ (kinetic m k + G) / energy m G k := (one_le_div h1).2 (energy_le hm hG k)
  exact ⟨Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)⟩

/-- `u² - v² = 1`: the new operators are bosonic. -/
theorem amp_sq_sub (hm : 0 < m) (hG : 0 ≤ G) (hk : k ≠ 0) :
    uAmp m G k ^ 2 - vAmp m G k ^ 2 = 1 := by
  rw [(amp_sq hm hG hk).1, (amp_sq hm hG hk).2]; ring

/-- `E(u² + v²) = ε + gn` and `2Euv = gn`. -/
theorem amp_relations (hm : 0 < m) (hG : 0 ≤ G) (hk : k ≠ 0) :
    energy m G k * (uAmp m G k ^ 2 + vAmp m G k ^ 2) = kinetic m k + G ∧
      2 * energy m G k * (uAmp m G k * vAmp m G k) = G := by
  have h1 := energy_pos hm hG hk
  obtain ⟨hu, hv⟩ := amp_sq hm hG hk
  refine ⟨by rw [hu, hv]; field_simp; ring, ?_⟩
  have h0 : 0 ≤ 2 * energy m G k * (uAmp m G k * vAmp m G k) :=
    mul_nonneg (by linarith) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [← sq_eq_sq₀ h0 hG, mul_pow, mul_pow (uAmp m G k), hu, hv]
  have h2 := energy_sq hm hG k
  field_simp
  linear_combination (-1 : ℝ) * h2

/-- **Bogoliubov transformation.** In any algebra with two bosonic modes, `[a, a†] = [b, b†] = 1` and
all other commutators zero, the operators `α = u a + v b†`, `β = u b + v a†` turn the pair
Hamiltonian `(ε + gn)(a†a + b†b) + gn(ab + a†b†)` into `E(α†α + β†β) + E - (ε + gn)`. Here `a'`
stands for `a†` and `b'` for `b†`. -/
theorem diagonalise {A : Type*} [Ring A] [Algebra ℝ A] {a a' b b' : A} (ha : a * a' - a' * a = 1)
    (hb : b * b' - b' * b = 1) (hab : a * b = b * a) (hab' : a * b' = b' * a)
    (ha'b : a' * b = b * a') (ha'b' : a' * b' = b' * a')
    (hm : 0 < m) (hG : 0 ≤ G) (hk : k ≠ 0) :
    let u := uAmp m G k
    let v := vAmp m G k
    let α := u • a + v • b'
    let α' := u • a' + v • b
    let β := u • b + v • a'
    let β' := u • b' + v • a
    α * α' - α' * α = 1 ∧ β * β' - β' * β = 1 ∧ α * β = β * α ∧ α * β' = β' * α ∧
      α' * β = β * α' ∧
      (kinetic m k + G) • (a' * a + b' * b) + G • (a * b + a' * b') =
        energy m G k • (α' * α + β' * β) + (energy m G k - (kinetic m k + G)) • (1 : A) := by
  intro u v α α' β β'
  have h1 := amp_sq_sub hm hG hk
  obtain ⟨h2, h3⟩ := amp_relations hm hG hk
  have ea : a * a' = a' * a + 1 := by rw [← ha]; abel
  have eb : b * b' = b' * b + 1 := by rw [← hb]; abel
  change u ^ 2 - v ^ 2 = 1 at h1
  change energy m G k * (u ^ 2 + v ^ 2) = _ at h2
  change 2 * energy m G k * (u * v) = _ at h3
  have ev : energy m G k * (2 * v ^ 2) = kinetic m k + G - energy m G k := by
    linear_combination h2 - energy m G k * h1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [α, α', add_mul, mul_add, smul_mul_smul_comm, ea, eb, hab, ha'b', smul_add]
    match_scalars <;> first | ring1 | linear_combination h1
  · simp only [β, β', add_mul, mul_add, smul_mul_smul_comm, ea, eb, hab, ha'b', smul_add]
    match_scalars <;> first | ring1 | linear_combination h1
  · simp only [α, β, add_mul, mul_add, smul_mul_smul_comm, ea, eb, hab, ha'b', smul_add]
    match_scalars <;> ring
  · simp only [α, β', add_mul, mul_add, smul_mul_smul_comm, hab']
    match_scalars <;> ring
  · simp only [α', β, add_mul, mul_add, smul_mul_smul_comm, ha'b]
    match_scalars <;> ring
  · simp only [α, α', β, β', add_mul, mul_add, smul_mul_smul_comm, ea, eb, hab, ha'b', smul_add]
    match_scalars
    all_goals first
      | linear_combination -h2
      | linear_combination -h3
      | linear_combination -ev

end PhyslibColdAtoms.Bogoliubov
