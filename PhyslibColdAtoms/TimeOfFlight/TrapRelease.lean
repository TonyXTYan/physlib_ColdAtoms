/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.BoseGas.TrapCondensation
import PhyslibColdAtoms.TimeOfFlight.Rescale
import PhyslibColdAtoms.Trap.Levels

/-!
# An ideal gas released from a harmonic trap

## Overview

A level of a harmonic trap that is released keeps its shape: at time `t` its density is that of the
trapped level with every length along axis `i` stretched by `√(1 + ωᵢ²t²)`. This is exact, for each
level and at every time, so it also holds for a gas with any numbers of atoms in the levels. With the
Bose occupation this is the expansion of an ideal Bose gas at any temperature, condensate included,
and no semiclassical approximation is made.

## Key results

* `scaled_solves` : if `b̈ = -k(t) b + ω²/b³` and `θ̇ = 1/b²`, a level `χ` with energy `E` of the
  oscillator with frequency `ω` gives a solution
  `b^{-1/2} e^{i(mḃx²/2ħb - Eθ/ħ)} χ(x/b)` of the Schrödinger equation with the potential
  `½ m k(t) x²`. The trap may be changed in any way, and `k = 0` is a release.
* `released_solves`, `released_zero` : the product waves of the trap with `b = √(1 + ω²t²)` solve the
  free equation and start from `HarmonicTrap.wave`.
* `norm_sq_released` : the density only changes its scale.
* `gasDensity_eq`, `atoms_released`, `width_released` : for a gas with `N n` atoms in level `n` the
  density changes its scale, the number is conserved, and the mean square along axis `i` grows as
  `1 + ωᵢ²t²`. `boseGas_released` is this for the Bose occupation.

## Hypotheses

No interactions, before or after the release. The levels are the product waves of
`Trap/Levels`; that a product basis is complete is not used.
-/

namespace PhyslibColdAtoms.TimeOfFlight

open MeasureTheory Filter Topology Finset Constants Complex
open QuantumMechanics.OneDimension (HarmonicOscillator)

/-! ## A. One axis, and any change of the trap -/

/-- A level `χ` with energy `E`, stretched by `b`, with the phase of the motion `ẋ = (ḃ/b) x`. -/
noncomputable def scaled (ħ m E : ℝ) (b b' θ : ℝ → ℝ) (χ : ℝ → ℂ) (x t : ℝ) : ℂ :=
  (((√(b t))⁻¹ : ℝ) : ℂ) * (cexp (I * (m * b' t / (2 * ħ * b t) * x ^ 2 - E * θ t / ħ : ℝ)) * χ (x / b t))

/-- **Scaling solution** of `iħ ∂ₜΨ = -(ħ²/2m) ∂ₓ²Ψ + ½ m k(t) x² Ψ`, written as
`∂ₜΨ = (iħ/2m) ∂ₓ²Ψ - (im k/2ħ) x² Ψ`. -/
theorem scaled_solves {ħ m ω E : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0) {k b b' θ : ℝ → ℝ} (hb : ∀ t, 0 < b t)
    (db : ∀ t, HasDerivAt b (b' t) t) (db' : ∀ t, HasDerivAt b' (-(k t * b t) + ω ^ 2 / b t ^ 3) t)
    (dθ : ∀ t, HasDerivAt θ (1 / b t ^ 2) t) {χ χ' χ'' : ℝ → ℂ} (dχ : ∀ y, HasDerivAt χ (χ' y) y)
    (dχ' : ∀ y, HasDerivAt χ' (χ'' y) y)
    (hχ : ∀ y : ℝ, -(ħ ^ 2 / (2 * m)) * χ'' y + m * ω ^ 2 / 2 * y ^ 2 * χ y = E * χ y) (x t : ℝ) :
    ∃ Ψ₁ Ψ₂ : ℝ → ℂ, (∀ y, HasDerivAt (fun y => scaled ħ m E b b' θ χ y t) (Ψ₁ y) y) ∧
      (∀ y, HasDerivAt Ψ₁ (Ψ₂ y) y) ∧
      HasDerivAt (fun t => scaled ħ m E b b' θ χ x t)
        (I * ħ / (2 * m) * Ψ₂ x - I * m * k t / (2 * ħ) * x ^ 2 * scaled ħ m E b b' θ χ x t) t := by
  have hbt := hb t
  have hs : 0 < √(b t) := Real.sqrt_pos.2 hbt
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hb' : (b t : ℂ) ≠ 0 := by exact_mod_cast hbt.ne'
  let u : ℝ → ℂ := fun y => cexp (I * (m * b' t / (2 * ħ * b t) * y ^ 2 - E * θ t / ħ : ℝ))
  let p : ℂ := I * (m * b' t / (ħ * b t) : ℝ)
  let a : ℂ := (((√(b t))⁻¹ : ℝ) : ℂ)
  have du : ∀ y, HasDerivAt u (p * y * u y) y := fun y => by
    have h1 : HasDerivAt (fun y : ℝ => m * b' t / (2 * ħ * b t) * y ^ 2 - E * θ t / ħ)
        (m * b' t / (ħ * b t) * y) y := by
      refine (((hasDerivAt_pow 2 y).const_mul (m * b' t / (2 * ħ * b t))).sub_const _).congr_deriv ?_
      have := hbt.ne'
      push_cast; field_simp
    refine ((h1.ofReal_comp.const_mul I).cexp).congr_deriv ?_
    simp only [u, p]; push_cast; ring
  have dx : ∀ y : ℝ, HasDerivAt (fun y : ℝ => y / b t) (1 / b t) y := fun y => (hasDerivAt_id y).div_const _
  have dc : ∀ y, HasDerivAt (fun y => χ (y / b t)) ((1 / b t : ℝ) * χ' (y / b t)) y := fun y =>
    ((dχ (y / b t)).scomp y (dx y)).congr_deriv (real_smul)
  have dc' : ∀ y, HasDerivAt (fun y => χ' (y / b t)) ((1 / b t : ℝ) * χ'' (y / b t)) y := fun y =>
    ((dχ' (y / b t)).scomp y (dx y)).congr_deriv (real_smul)
  have dy : ∀ y : ℝ, HasDerivAt (fun y : ℝ => (y : ℂ)) 1 y := fun y => by
    simpa using (hasDerivAt_id y).ofReal_comp
  refine ⟨fun y => a * (u y * (p * y * χ (y / b t) + (1 / b t : ℝ) * χ' (y / b t))),
    fun y => a * (u y * ((p + p ^ 2 * y ^ 2) * χ (y / b t) + 2 * p * y * (1 / b t : ℝ) * χ' (y / b t) +
      (1 / b t : ℝ) ^ 2 * χ'' (y / b t))), fun y => ?_, fun y => ?_, ?_⟩
  · exact (((du y).mul (dc y)).const_mul a).congr_deriv (by ring)
  · have h1 := ((((dy y).const_mul p).mul (dc y)).add ((dc' y).const_mul ((1 / b t : ℝ) : ℂ)))
    exact (((du y).mul h1).const_mul a).congr_deriv (by simp only [Pi.add_apply, Pi.mul_apply]; ring)
  · -- the derivative in time
    have d1 : HasDerivAt (fun t => (√(b t))⁻¹) (-(b' t / (2 * b t)) * (√(b t))⁻¹) t := by
      refine (((db t).sqrt hbt.ne').inv hs.ne').congr_deriv ?_
      rw [Real.sq_sqrt hbt.le]; field_simp
    have d2 : HasDerivAt (fun t => m * b' t / (2 * ħ * b t) * x ^ 2 - E * θ t / ħ)
        (m / (2 * ħ) * (-k t + ω ^ 2 / b t ^ 4 - b' t ^ 2 / b t ^ 2) * x ^ 2 - E / (ħ * b t ^ 2)) t := by
      have h1 := ((((db' t).const_mul m).div ((db t).const_mul (2 * ħ))
        (mul_ne_zero (mul_ne_zero two_ne_zero hħ) hbt.ne')).mul_const (x ^ 2)).sub
          (((dθ t).const_mul E).div_const ħ)
      refine h1.congr_deriv ?_
      have := hbt.ne'
      field_simp
    have d3 : HasDerivAt (fun t => x / b t) (-(x * b' t / b t ^ 2)) t := by
      refine ((hasDerivAt_const t x).div (db t) hbt.ne').congr_deriv ?_
      ring
    have d4 : HasDerivAt (fun t => χ (x / b t)) ((-(x * b' t / b t ^ 2) : ℝ) * χ' (x / b t)) t :=
      ((dχ (x / b t)).scomp t d3).congr_deriv (real_smul)
    have h := (d1.ofReal_comp).mul (((d2.ofReal_comp.const_mul I).cexp).mul d4)
    refine h.congr_deriv ?_
    have hE := hχ (x / b t)
    have hχ2 : χ'' (x / b t) = 2 * m / ħ ^ 2 * (m * ω ^ 2 / 2 * (x / b t : ℝ) ^ 2 - E) * χ (x / b t) := by
      push_cast at hE ⊢
      field_simp at hE ⊢
      linear_combination -hE
    simp only [scaled, a, u, p, hχ2, Pi.mul_apply]
    generalize cexp _ = U
    generalize χ (x / b t) = X
    generalize χ' (x / b t) = X'
    push_cast
    generalize ((√(b t) : ℝ) : ℂ)⁻¹ = A
    field_simp
    ring_nf
    simp only [I_sq, show I ^ 3 = -I by rw [pow_succ, I_sq]; ring]
    ring

theorem norm_sq_scaled {ħ m E : ℝ} {b b' θ : ℝ → ℝ} {t : ℝ} (hb : 0 < b t) (χ : ℝ → ℂ) (x : ℝ) :
    ‖scaled ħ m E b b' θ χ x t‖ ^ 2 = (b t)⁻¹ * ‖χ (x / b t)‖ ^ 2 := by
  rw [scaled, norm_mul, norm_mul, mul_comm I, norm_exp_ofReal_mul_I, one_mul, mul_pow, norm_real,
    Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hb.le]

/-! ## B. The levels of the trap after the release -/

variable {d : ℕ} (T : HarmonicTrap d)

/-- The wave at time `t` of an atom that was in level `n` of the trap when it was released. -/
noncomputable def released (n : Fin d → ℕ) (x : Fin d → ℝ) (t : ℝ) : ℂ :=
  ∏ i, scaled ℏ T.m ((T.axis i).eigenValue (n i)) (growth (T.ω i))
    (fun t => T.ω i ^ 2 * t / growth (T.ω i) t) (fun t => Real.arctan (T.ω i * t) / T.ω i)
    ((T.axis i).eigenfunction (n i)) (x i) t

/-- The wave starts from the level of the trap. -/
theorem released_zero (n : Fin d → ℕ) (x : Fin d → ℝ) : released T n x 0 = T.wave n x := by
  refine prod_congr rfl fun i _ => ?_
  simp [scaled]

private theorem level_eq (Q : HarmonicOscillator) (n : ℕ) :
    (∀ y, HasDerivAt (Q.eigenfunction n) (deriv (Q.eigenfunction n) y) y) ∧
    (∀ y, HasDerivAt (deriv (Q.eigenfunction n)) (deriv (deriv (Q.eigenfunction n)) y) y) ∧
    ∀ y : ℝ, -((ℏ : ℝ) ^ 2 / (2 * Q.m)) * deriv (deriv (Q.eigenfunction n)) y +
      Q.m * Q.ω ^ 2 / 2 * y ^ 2 * Q.eigenfunction n y = Q.eigenValue n * Q.eigenfunction n y := by
  refine ⟨fun y => (Q.eigenfunction_differentiableAt y n).hasDerivAt, fun y => ?_, fun y => ?_⟩
  · have e : deriv (Q.eigenfunction n) = fun y => ((1 / Q.ξ : ℝ) : ℂ) *
        ((√(n / 2) : ℝ) * Q.eigenfunction (n - 1) y - (√((n + 1) / 2) : ℝ) * Q.eigenfunction (n + 1) y) :=
      funext fun y => (PhyslibQuantumMechanics.Oscillator.hasDerivAt_eigenfunction Q n y).deriv
    refine DifferentiableAt.hasDerivAt ?_
    rw [e]
    exact (((Q.eigenfunction_differentiableAt y (n - 1)).const_mul _).sub
      ((Q.eigenfunction_differentiableAt y (n + 1)).const_mul _)).const_mul _
  · rw [← Q.schrodingerOperator_eigenfunction n y, HarmonicOscillator.schrodingerOperator]
    ring

/-- **The released wave solves the free Schrödinger equation** `∂ₜΨ = (iħ/2m) ∑ ∂ᵢ²Ψ`. The function
`D₂ i` is the second derivative along axis `i`, with the other coordinates held fixed. -/
theorem released_solves (n : Fin d → ℕ) (x : Fin d → ℝ) (t : ℝ) :
    ∃ D₁ D₂ : Fin d → ℝ → ℂ,
      (∀ i y, HasDerivAt (fun y => released T n (Function.update x i y) t) (D₁ i y) y) ∧
      (∀ i y, HasDerivAt (D₁ i) (D₂ i y) y) ∧
      HasDerivAt (fun t => released T n x t) (I * (ℏ : ℝ) / (2 * T.m) * ∑ i, D₂ i (x i)) t := by
  let f : Fin d → ℝ → ℝ → ℂ := fun i => scaled ℏ T.m ((T.axis i).eigenValue (n i)) (growth (T.ω i))
    (fun t => T.ω i ^ 2 * t / growth (T.ω i) t) (fun t => Real.arctan (T.ω i * t) / T.ω i)
    ((T.axis i).eigenfunction (n i))
  have hsol : ∀ i, ∃ Ψ₁ Ψ₂ : ℝ → ℂ, (∀ y, HasDerivAt (fun y => f i y t) (Ψ₁ y) y) ∧
      (∀ y, HasDerivAt Ψ₁ (Ψ₂ y) y) ∧ HasDerivAt (fun t => f i (x i) t)
        (I * (ℏ : ℝ) / (2 * T.m) * Ψ₂ (x i) - I * T.m * (0 : ℝ) / (2 * (ℏ : ℝ)) * (x i) ^ 2 * f i (x i) t) t :=
    fun i => scaled_solves (ω := T.ω i) (k := fun _ => 0) (ℏ_ne_zero : (ℏ : ℝ) ≠ 0) T.hm.ne'
    (growth_pos (T.ω i)) (hasDerivAt_growth (T.ω i))
    (fun t => (hasDerivAt_growth_speed (T.ω i) t).congr_deriv (by ring))
    (hasDerivAt_arctan (T.hω i).ne') (level_eq (T.axis i) (n i)).1 (level_eq (T.axis i) (n i)).2.1
    (level_eq (T.axis i) (n i)).2.2 (x i) t
  choose Ψ₁ Ψ₂ h1 h2 h3 using hsol
  have hrel : ∀ x t, released T n x t = ∏ i, f i (x i) t := fun _ _ => rfl
  clear_value f
  have hup : ∀ i, (fun y => released T n (Function.update x i y) t) =
      fun y => (∏ j ∈ univ.erase i, f j (x j) t) * f i y t := fun i => funext fun y => by
    rw [hrel, ← prod_erase_mul univ _ (mem_univ i), Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  refine ⟨fun i y => (∏ j ∈ univ.erase i, f j (x j) t) * Ψ₁ i y,
    fun i y => (∏ j ∈ univ.erase i, f j (x j) t) * Ψ₂ i y, fun i y => ?_,
    fun i y => (h2 i y).const_mul _, ?_⟩
  · rw [hup]; exact (h1 i y).const_mul _
  · simp_rw [hrel]
    refine (HasDerivAt.fun_finsetProd (u := univ) (f := fun i t => f i (x i) t) fun i _ => h3 i).congr_deriv ?_
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [smul_eq_mul, ofReal_zero, mul_zero, zero_div, zero_mul, sub_zero]
    ring

/-- **The density of a released level only changes its scale**, by `√(1 + ωᵢ²t²)` along axis `i`. -/
theorem norm_sq_released (n : Fin d → ℕ) (x : Fin d → ℝ) (t : ℝ) :
    ‖released T n x t‖ ^ 2 = (∏ i, growth (T.ω i) t)⁻¹ *
      ‖T.wave n (fun i => x i / growth (T.ω i) t)‖ ^ 2 := by
  rw [released, HarmonicTrap.wave, norm_prod, norm_prod, ← prod_pow, ← prod_pow, ← prod_inv_distrib,
    ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => norm_sq_scaled (growth_pos _ _) _ _

/-! ## C. A gas -/

/-- The density at time `t` of a gas with `N n` atoms in level `n` at the release. -/
noncomputable def gasDensity (N : (Fin d → ℕ) → ℝ) (x : Fin d → ℝ) (t : ℝ) : ℝ :=
  ∑' n, N n * ‖released T n x t‖ ^ 2

theorem gasDensity_zero (N : (Fin d → ℕ) → ℝ) (x : Fin d → ℝ) :
    gasDensity T N x 0 = ∑' n, N n * ‖T.wave n x‖ ^ 2 := by
  simp only [gasDensity, released_zero]

/-- **An ideal gas keeps its shape when the trap is switched off**, whatever the numbers of atoms in the
levels: `n(x,t) = n(x₁/b₁, …, 0)/(b₁ ⋯ b_d)` with `bᵢ = √(1 + ωᵢ²t²)`. -/
theorem gasDensity_eq (N : (Fin d → ℕ) → ℝ) (x : Fin d → ℝ) (t : ℝ) :
    gasDensity T N x t = (∏ i, growth (T.ω i) t)⁻¹ *
      gasDensity T N (fun i => x i / growth (T.ω i) t) 0 := by
  rw [gasDensity, gasDensity_zero, ← tsum_mul_left]
  exact tsum_congr fun n => by rw [norm_sq_released]; ring

/-- The number of atoms is conserved. -/
theorem atoms_released (N : (Fin d → ℕ) → ℝ) (t : ℝ) :
    ∫ x, gasDensity T N x t = ∫ x, gasDensity T N x 0 := by
  simp_rw [gasDensity_eq T N _ t]
  exact integral_scaled (c := fun i => growth (T.ω i) t) (fun i => growth_pos _ _)
    fun x => gasDensity T N x 0

/-- **The width after a flight**: the mean square along axis `i` has grown by `1 + ωᵢ²t²`. -/
theorem width_released (N : (Fin d → ℕ) → ℝ) (t : ℝ) (i : Fin d) :
    ∫ x : Fin d → ℝ, x i ^ 2 * gasDensity T N x t =
      (1 + T.ω i ^ 2 * t ^ 2) * ∫ x, x i ^ 2 * gasDensity T N x 0 := by
  simp_rw [gasDensity_eq T N _ t]
  rw [integral_sq_scaled (c := fun i => growth (T.ω i) t) (fun i => growth_pos _ _)
    (fun x => gasDensity T N x 0) i, growth_sq]

/-- **The ideal Bose gas**, exactly: at temperature `k_BT` and fugacity `z`, with the Bose occupation of
every level of the trap, the released cloud keeps its shape. Condensate and thermal cloud stretch by the
same factors. -/
theorem boseGas_released (kT z : ℝ) (x : Fin d → ℝ) (t : ℝ) :
    gasDensity T (occupation (fun i => T.quantum i / kT) z) x t =
      (∏ i, growth (T.ω i) t)⁻¹ * ∑' n, occupation (fun i => T.quantum i / kT) z n *
        ‖T.wave n (fun i => x i / growth (T.ω i) t)‖ ^ 2 := by
  rw [gasDensity_eq, gasDensity_zero]

end PhyslibColdAtoms.TimeOfFlight
