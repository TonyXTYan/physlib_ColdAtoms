/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Condensate.ThomasFermi
import PhyslibColdAtoms.TimeOfFlight.Rescale
import PhyslibColdAtoms.TimeOfFlight.ScalingEquations

/-!
# A Thomas-Fermi condensate released from its trap

## Overview

When the trap is switched off the interaction drives the condensate apart. The density
`n(x,t) = n_TF(x₁/b₁, x₂/b₂, x₃/b₃)/(b₁b₂b₃)` with the velocity `uᵢ = (ḃᵢ/bᵢ) xᵢ` follows the equations of
an ideal fluid exactly, when the `bᵢ` obey `b̈ᵢ = ωᵢ²/(bᵢ b₁b₂b₃)` (`TimeOfFlight/ScalingEquations`).

**Where the quantum pressure is dropped.** The full Gross-Pitaevskii equation has one more term, the
quantum pressure `-(ħ²/2m) Δ√n`. `gross_pitaevskii_residual` says exactly how the two are related: the
wave `√n e^{iS}` made from the scaling solution satisfies the Gross-Pitaevskii equation inside the cloud
up to this one term. Dropping it is the approximation, both for the profile in the trap and during the
flight. At the edge of the cloud, where `Δ√n` is not bounded, it is not small. What it does to the density
and to the size of the cloud all the same is bounded in `TimeOfFlight/QuantumPressure`.

## Key results

* `continuity`, `euler` : conservation of atoms and Newton's law, `m(∂ₜuᵢ + u·∇uᵢ) = -∂ᵢ(g n)`, inside the
  cloud and without a trap.
* `gross_pitaevskii_residual` : the statement above.
* `atoms_expanding` : the number of atoms stays the same.
* `kinetic_energy`, `tendsto_kinetic_energy` : the kinetic energy of the flow is
  `(2/7) μN (1 - 1/(b₁b₂b₃))`, so in the end all of the interaction energy `(2/7) μN` is motion.
* `condensate_inversion`, `condensate_final_ratio` : a condensate that was shorter along the tight axis
  is longer along it from a certain time on, and stays so.
-/

namespace PhyslibColdAtoms.TimeOfFlight

open MeasureTheory Filter Topology Finset Constants
open ThomasFermi (potential density radius)

variable (T : HarmonicTrap 3) (g μ : ℝ) {b v : ℝ → Fin 3 → ℝ}

/-- The density at time `t`. -/
noncomputable def expandingDensity (b : ℝ → Fin 3 → ℝ) (x : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  density T g μ (fun i => x i / b t i) / ∏ j, b t j

/-- The velocity `(ḃᵢ/bᵢ) xᵢ` at `x` along axis `i`. -/
noncomputable def flow (b v : ℝ → Fin 3 → ℝ) (x : Fin 3 → ℝ) (t : ℝ) (i : Fin 3) : ℝ :=
  v t i / b t i * x i

/-- The edge of the cloud at time `t` is the stretched ellipsoid; inside it the trap potential at the
starting point is below `μ`. -/
def Inside (b : ℝ → Fin 3 → ℝ) (x : Fin 3 → ℝ) (t : ℝ) : Prop := potential T (fun i => x i / b t i) < μ

/-! ## A. The density inside the cloud -/

/-- The density inside the cloud, written out. -/
private noncomputable def inner (b : ℝ → Fin 3 → ℝ) (x : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  (μ - potential T (fun i => x i / b t i)) / (g * ∏ j, b t j)

/-- The curvature of the density along axis `i`: it is `const - cᵢ xᵢ²`. -/
private noncomputable def curv (b : ℝ → Fin 3 → ℝ) (t : ℝ) (i : Fin 3) : ℝ :=
  T.m * T.ω i ^ 2 / (2 * b t i ^ 2 * (g * ∏ j, b t j))

variable {T g μ}

private theorem density_eq_inner {x : Fin 3 → ℝ} {t : ℝ} (hx : Inside T μ b x t) :
    expandingDensity T g μ b x t = inner T g μ b x t := by
  rw [expandingDensity, density, max_eq_right (sub_nonneg.2 (le_of_lt hx)), inner, div_div]

private theorem inner_pos (hg : 0 < g) (h : IsScaling T.ω b v) {x : Fin 3 → ℝ} {t : ℝ}
    (hx : Inside T μ b x t) : 0 < inner T g μ b x t :=
  div_pos (sub_pos.2 hx) (mul_pos hg (h.volume_pos t))

private theorem inner_update (hg : 0 < g) (h : IsScaling T.ω b v) (x : Fin 3 → ℝ) (t : ℝ) (i : Fin 3)
    (y : ℝ) : inner T g μ b (Function.update x i y) t =
      (inner T g μ b x t + curv T g b t i * x i ^ 2) - curv T g b t i * y ^ 2 := by
  have hB := (h.volume_pos t).ne'
  have hb := (h.pos t i).ne'
  have hg' := hg.ne'
  have hs : potential T (fun j => Function.update x i y j / b t j) =
      potential T (fun j => x j / b t j) + T.m / 2 * T.ω i ^ 2 * (y ^ 2 - x i ^ 2) / b t i ^ 2 := by
    rw [potential, potential, ← add_sum_erase univ _ (mem_univ i),
      ← add_sum_erase univ (fun j => T.ω j ^ 2 * (x j / b t j) ^ 2) (mem_univ i), Function.update_self,
      sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]]
    field_simp
    ring
  rw [inner, inner, curv, hs]
  field_simp
  ring

private theorem inside_axis (x : Fin 3 → ℝ) (t : ℝ) (i : Fin 3) (hx : Inside T μ b x t) :
    ∀ᶠ y in 𝓝 (x i), Inside T μ b (Function.update x i y) t := by
  have hc : Continuous fun y : ℝ => potential T (fun j => Function.update x i y j / b t j) := by
    unfold potential
    have : ∀ j, Continuous fun y : ℝ => Function.update x i y j := fun j => by
      rcases eq_or_ne j i with rfl | hj
      · simp only [Function.update_self]; exact continuous_id
      · simp only [Function.update_of_ne hj]; exact continuous_const
    fun_prop
  refine hc.continuousAt.eventually (gt_mem_nhds ?_)
  simpa [Inside] using hx

private theorem hasDerivAt_potential (h : IsScaling T.ω b v) (x : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (fun t => potential T (fun i => x i / b t i))
      (-∑ i, T.m * T.ω i ^ 2 * x i ^ 2 * v t i / b t i ^ 3) t := by
  have h1 := (HasDerivAt.fun_sum (u := univ) fun i _ =>
    ((((hasDerivAt_const t (x i)).div (h.deriv t i) (h.pos t i).ne').pow 2).const_mul
      (T.ω i ^ 2))).const_mul (T.m / 2)
  refine h1.congr_deriv ?_
  rw [mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  have := (h.pos t i).ne'
  rw [show 2 - 1 = 1 from rfl, pow_one]
  simp only [Pi.div_apply]
  push_cast
  field_simp
  ring

private theorem inside_time (h : IsScaling T.ω b v) {x : Fin 3 → ℝ} {t : ℝ} (hx : Inside T μ b x t) :
    ∀ᶠ s in 𝓝 t, Inside T μ b x s :=
  (hasDerivAt_potential h x t).continuousAt.eventually (gt_mem_nhds hx)

private theorem hasDerivAt_inner (hg : 0 < g) (h : IsScaling T.ω b v) (x : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (fun t => inner T g μ b x t)
      (∑ i, (2 * curv T g b t i * x i ^ 2 - inner T g μ b x t) * (v t i / b t i)) t := by
  have hB := (h.volume_pos t).ne'
  have hg' := hg.ne'
  refine (((hasDerivAt_potential h x t).const_sub μ).div ((h.hasDerivAt_volume t).const_mul g)
    (mul_ne_zero hg' hB)).congr_deriv ?_
  simp_rw [sub_mul]
  rw [sum_sub_distrib, ← mul_sum, neg_neg, inner]
  have e : ∑ i, 2 * curv T g b t i * x i ^ 2 * (v t i / b t i) =
      (∑ i, T.m * T.ω i ^ 2 * x i ^ 2 * v t i / b t i ^ 3) / (g * ∏ j, b t j) := by
    rw [sum_div]
    refine sum_congr rfl fun i _ => ?_
    have := (h.pos t i).ne'
    rw [curv]; field_simp
  rw [e]
  generalize ∑ i, T.m * T.ω i ^ 2 * x i ^ 2 * v t i / b t i ^ 3 = S
  field_simp

private theorem hasDerivAt_inner_axis (hg : 0 < g) (h : IsScaling T.ω b v) (x : Fin 3 → ℝ) (t : ℝ)
    (i : Fin 3) : HasDerivAt (fun y => inner T g μ b (Function.update x i y) t)
      (-(2 * curv T g b t i * x i)) (x i) := by
  have h1 : HasDerivAt (fun y : ℝ => (inner T g μ b x t + curv T g b t i * x i ^ 2) -
      curv T g b t i * y ^ 2) (-(2 * curv T g b t i * x i)) (x i) := by
    refine (((hasDerivAt_pow 2 (x i)).const_mul (curv T g b t i)).const_sub _).congr_deriv ?_
    push_cast; ring
  exact h1.congr_of_eventuallyEq (Eventually.of_forall fun y => inner_update hg h x t i y)

/-! ## B. The equations of an ideal fluid -/

/-- **Conservation of atoms**, `∂ₜn = -∇·(n u)`, inside the cloud. `J i` is the derivative of `n uᵢ` along
axis `i`. -/
theorem continuity (hg : 0 < g) (h : IsScaling T.ω b v) {x : Fin 3 → ℝ} {t : ℝ}
    (hx : Inside T μ b x t) :
    ∃ J : Fin 3 → ℝ, (∀ i, HasDerivAt (fun y => expandingDensity T g μ b (Function.update x i y) t *
        flow b v (Function.update x i y) t i) (J i) (x i)) ∧
      HasDerivAt (fun t => expandingDensity T g μ b x t) (-∑ i, J i) t := by
  refine ⟨fun i => -((2 * curv T g b t i * x i ^ 2 - inner T g μ b x t) * (v t i / b t i)), fun i => ?_, ?_⟩
  · have hu : HasDerivAt (fun y => flow b v (Function.update x i y) t i) (v t i / b t i) (x i) := by
      simp only [flow, Function.update_self]
      simpa using (hasDerivAt_id (x i)).const_mul (v t i / b t i)
    refine (((hasDerivAt_inner_axis (μ := μ) hg h x t i).mul hu).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [inside_axis x t i hx] with y hy
      simp only [Pi.mul_apply]
      rw [density_eq_inner hy]
    · simp only [Function.update_eq_self, flow]; ring
  · refine ((hasDerivAt_inner (μ := μ) hg h x t).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [inside_time h hx] with s hs using density_eq_inner hs
    · rw [sum_neg_distrib, neg_neg]

/-- **Newton's law for the fluid**, `m (∂ₜuᵢ + u·∇uᵢ) = -∂ᵢ(g n)`, inside the cloud, after the trap has been
switched off. Along axis `i` the velocity depends only on `xᵢ`, so `u·∇uᵢ = uᵢ ∂ᵢuᵢ`. The quantum pressure
is absent: this is the approximation. -/
theorem euler (hg : 0 < g) (h : IsScaling T.ω b v) {x : Fin 3 → ℝ} {t : ℝ} (hx : Inside T μ b x t)
    (i : Fin 3) :
    ∃ A D F : ℝ, HasDerivAt (fun t => flow b v x t i) A t ∧
      HasDerivAt (fun y => flow b v (Function.update x i y) t i) D (x i) ∧
      HasDerivAt (fun y => g * expandingDensity T g μ b (Function.update x i y) t) F (x i) ∧
      T.m * (A + flow b v x t i * D) = -F := by
  have hB := (h.volume_pos t).ne'
  have hb := (h.pos t i).ne'
  refine ⟨_, v t i / b t i, _, ((h.deriv_speed t i).div (h.deriv t i) hb).mul_const (x i), ?_,
    ((hasDerivAt_inner_axis (μ := μ) hg h x t i).const_mul g).congr_of_eventuallyEq ?_, ?_⟩
  · simp only [flow, Function.update_self]
    simpa using (hasDerivAt_id (x i)).const_mul (v t i / b t i)
  · filter_upwards [inside_axis x t i hx] with y hy
    rw [density_eq_inner hy]
  · have := hg.ne'
    rw [flow, curv]
    field_simp
    ring

/-! ## C. The Gross-Pitaevskii equation -/

variable (T g μ)

/-- The phase `S = (m/2ħ) ∑ (ḃᵢ/bᵢ) xᵢ² - Θ(t)`, whose slope is `m u/ħ`. -/
noncomputable def expandingPhase (b v : ℝ → Fin 3 → ℝ) (Θ : ℝ → ℝ) (x : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  T.m / (2 * ℏ) * ∑ i, v t i / b t i * x i ^ 2 - Θ t

/-- The wave `√n e^{iS}` of the expanding condensate. -/
noncomputable def expandingWave (b v : ℝ → Fin 3 → ℝ) (Θ : ℝ → ℝ) (x : Fin 3 → ℝ) (t : ℝ) : ℂ :=
  (√(expandingDensity T g μ b x t) : ℝ) * Complex.exp (Complex.I * (expandingPhase T b v Θ x t : ℝ))

variable {T g μ}

private theorem hasDerivAt_sqrt_quad {C c y : ℝ} (hy : 0 < C - c * y ^ 2) :
    HasDerivAt (fun y => √(C - c * y ^ 2)) (-(c * y) / √(C - c * y ^ 2)) y := by
  have h1 : HasDerivAt (fun y : ℝ => C - c * y ^ 2) (-(c * (2 * y))) y := by
    simpa using ((hasDerivAt_pow 2 y).const_mul c).const_sub C
  refine (h1.sqrt hy.ne').congr_deriv ?_
  have := (Real.sqrt_pos.2 hy).ne'
  field_simp

/-- First and second derivatives of `√(C - cy²) e^{i(K + qy²)}`. -/
private theorem axis_derivs {C c K q y₀ A : ℝ} {e : ℂ} (h0 : 0 < C - c * y₀ ^ 2)
    (hA : √(C - c * y₀ ^ 2) = A) (he : Complex.exp (Complex.I * (K + q * y₀ ^ 2 : ℝ)) = e) :
    HasDerivAt (fun y => -(c * y) / √(C - c * y ^ 2)) (-c / A - c ^ 2 * y₀ ^ 2 / A ^ 3) y₀ ∧
    (∀ y, 0 < C - c * y ^ 2 → HasDerivAt
      (fun y => (√(C - c * y ^ 2) : ℂ) * Complex.exp (Complex.I * (K + q * y ^ 2 : ℝ)))
      (((-(c * y) / √(C - c * y ^ 2) : ℝ) + √(C - c * y ^ 2) * (2 * Complex.I * q * y)) *
        Complex.exp (Complex.I * (K + q * y ^ 2 : ℝ))) y) ∧
    HasDerivAt (fun y : ℝ => (((-(c * y) / √(C - c * y ^ 2) : ℝ) : ℂ) +
        √(C - c * y ^ 2) * (2 * Complex.I * q * y)) * Complex.exp (Complex.I * (K + q * y ^ 2 : ℝ)))
      ((((-c / A - c ^ 2 * y₀ ^ 2 / A ^ 3 : ℝ) : ℂ) + 2 * (-(c * y₀) / A : ℝ) * (2 * Complex.I * q * y₀) +
        A * (2 * Complex.I * q + (2 * Complex.I * q * y₀) ^ 2)) * e) y₀ := by
  have hA0 : A ≠ 0 := by rw [← hA]; exact (Real.sqrt_pos.2 h0).ne'
  have de : ∀ y : ℝ, HasDerivAt (fun y : ℝ => Complex.exp (Complex.I * (K + q * y ^ 2 : ℝ)))
      (2 * Complex.I * q * y * Complex.exp (Complex.I * (K + q * y ^ 2 : ℝ))) y := fun y => by
    have h1 : HasDerivAt (fun y : ℝ => K + q * y ^ 2) (q * (2 * y)) y := by
      simpa using ((hasDerivAt_pow 2 y).const_mul q).const_add K
    refine ((h1.ofReal_comp.const_mul Complex.I).cexp).congr_deriv ?_
    push_cast; ring
  have dA := hasDerivAt_sqrt_quad h0
  have dA₁ : HasDerivAt (fun y => -(c * y) / √(C - c * y ^ 2)) (-c / A - c ^ 2 * y₀ ^ 2 / A ^ 3) y₀ := by
    have h1 : HasDerivAt (fun y : ℝ => -(c * y)) (-c) y₀ :=
      (((hasDerivAt_id y₀).const_mul c).neg).congr_deriv (by ring)
    refine (h1.div dA (by rw [hA]; exact hA0)).congr_deriv ?_
    rw [hA]
    field_simp
  have dy : HasDerivAt (fun y : ℝ => 2 * Complex.I * q * (y : ℂ)) (2 * Complex.I * q) y₀ := by
    simpa using ((hasDerivAt_id y₀).ofReal_comp).const_mul (2 * Complex.I * q)
  refine ⟨dA₁, fun y hy => ?_, ?_⟩
  · exact ((hasDerivAt_sqrt_quad hy).ofReal_comp.mul (de y)).congr_deriv (by ring)
  · refine ((dA₁.ofReal_comp.add (dA.ofReal_comp.mul dy)).mul (de y₀)).congr_deriv ?_
    simp only [Pi.add_apply, Pi.mul_apply, hA, he]; ring

/-- The balance of all terms of the Gross-Pitaevskii equation but the quantum pressure. -/
private theorem balance {ħ m G A M : ℂ} (hħ : ħ ≠ 0) (hm : m ≠ 0) (hG : G ≠ 0) (hA : A ≠ 0)
    (a W x A₂ : Fin 3 → ℂ) (hM : G * A ^ 2 = M - m / 2 * ∑ i, W i * x i ^ 2) :
    Complex.I * ħ * ((∑ i, (2 * (m * W i / (2 * G)) * x i ^ 2 - A ^ 2) * a i) / (2 * A) +
        A * (Complex.I * (m / (2 * ħ) * ∑ i, (W i - a i ^ 2) * x i ^ 2 - M / ħ))) =
      -(ħ ^ 2 / (2 * m)) * ∑ i, (A₂ i + 2 * (-(m * W i / (2 * G) * x i) / A) *
          (2 * Complex.I * (m * a i / (2 * ħ)) * x i) +
          A * (2 * Complex.I * (m * a i / (2 * ħ)) + (2 * Complex.I * (m * a i / (2 * ħ)) * x i) ^ 2)) +
        G * A ^ 2 * A + ħ ^ 2 / (2 * m) * ∑ i, A₂ i := by
  have e1 : Complex.I * ħ * ((∑ i, (2 * (m * W i / (2 * G)) * x i ^ 2 - A ^ 2) * a i) / (2 * A) +
        A * (Complex.I * (m / (2 * ħ) * ∑ i, (W i - a i ^ 2) * x i ^ 2 - M / ħ))) =
      Complex.I * ħ * ∑ i, (m * W i / (2 * G) * x i ^ 2 / A - A / 2) * a i +
        Complex.I ^ 2 * A * (m / 2 * ∑ i, (W i - a i ^ 2) * x i ^ 2 - M) := by
    simp only [Fin.sum_univ_three]; field_simp
  have e2 : -(ħ ^ 2 / (2 * m)) * ∑ i, (A₂ i + 2 * (-(m * W i / (2 * G) * x i) / A) *
          (2 * Complex.I * (m * a i / (2 * ħ)) * x i) +
          A * (2 * Complex.I * (m * a i / (2 * ħ)) + (2 * Complex.I * (m * a i / (2 * ħ)) * x i) ^ 2)) +
        G * A ^ 2 * A + ħ ^ 2 / (2 * m) * ∑ i, A₂ i =
      Complex.I * ħ * ∑ i, (m * W i / (2 * G) * x i ^ 2 / A - A / 2) * a i -
        Complex.I ^ 2 * A * (m / 2 * ∑ i, a i ^ 2 * x i ^ 2) + G * A ^ 2 * A := by
    simp only [Fin.sum_univ_three]; field_simp; ring
  rw [e1, e2, hM]
  simp only [Fin.sum_univ_three, Complex.I_sq]
  ring

/-- The same balance in terms of the real quantities of the scaling solution. -/
private theorem balance_real {m G A M n : ℝ} (hm : m ≠ 0) (hG : G ≠ 0) (hA : A ≠ 0)
    {a W x c q A₂ : Fin 3 → ℝ} (hc : ∀ i, c i = m * W i / (2 * G)) (hq : ∀ i, q i = m / (2 * ℏ) * a i)
    (hn : A ^ 2 = n) (hM : G * A ^ 2 = M - m / 2 * ∑ i, W i * x i ^ 2) (e : ℂ) :
    Complex.I * (ℏ : ℝ) * (((∑ i, (2 * c i * x i ^ 2 - n) * a i) / (2 * A) : ℝ) * e +
        A * (e * (Complex.I * (m / (2 * ℏ) * ∑ i, (W i - a i ^ 2) * x i ^ 2 - M / ℏ : ℝ)))) =
      -((ℏ : ℝ) ^ 2 / (2 * m)) * ∑ i, ((A₂ i + 2 * (-(c i * x i) / A : ℝ) * (2 * Complex.I * q i * x i) +
          A * (2 * Complex.I * q i + (2 * Complex.I * q i * x i) ^ 2)) * e) +
        G * (A ^ 2 : ℝ) * (A * e) + (ℏ : ℝ) ^ 2 / (2 * m) * (∑ i, (A₂ i : ℂ)) * e := by
  have hħ := ℏ_pos.ne'
  have h := balance (ħ := ((ℏ : ℝ) : ℂ)) (m := m) (G := G) (A := A) (M := M)
    (by exact_mod_cast hħ) (by exact_mod_cast hm) (by exact_mod_cast hG) (by exact_mod_cast hA)
    (fun i => (a i : ℂ)) (fun i => (W i : ℂ)) (fun i => (x i : ℂ)) (fun i => (A₂ i : ℂ))
    (by exact_mod_cast hM)
  have h' := congrArg (· * e) h
  simp only [Fin.sum_univ_three] at h' ⊢
  rw [← hn]
  simp only [hc, hq]
  push_cast
  linear_combination h'

/-- **Exactly the quantum pressure is missing.** Let `Θ̇ = μ/(ħ b₁b₂b₃)`. Inside the cloud the wave
`Ψ = √n e^{iS}` of the scaling solution satisfies
`iħ ∂ₜΨ = -(ħ²/2m) ΔΨ + g|Ψ|²Ψ + (ħ²/2m) (Δ√n) e^{iS}`,
the Gross-Pitaevskii equation without a trap, plus one term. `A₂ i` and `D₂ i` are the second derivatives
of `√n` and of `Ψ` along axis `i`. The scaling solution is the approximation in which that last term is
left out. -/
theorem gross_pitaevskii_residual (hg : 0 < g) (h : IsScaling T.ω b v) {Θ : ℝ → ℝ}
    (hΘ : ∀ t, HasDerivAt Θ (μ / (ℏ * ∏ j, b t j)) t) {x : Fin 3 → ℝ} {t : ℝ} (hx : Inside T μ b x t) :
    ∃ (A₁ : Fin 3 → ℝ → ℝ) (A₂ : Fin 3 → ℝ) (D₁ : Fin 3 → ℝ → ℂ) (D₂ : Fin 3 → ℂ) (Dt : ℂ),
      (∀ i, ∀ᶠ y in 𝓝 (x i),
        HasDerivAt (fun y => √(expandingDensity T g μ b (Function.update x i y) t)) (A₁ i y) y) ∧
      (∀ i, HasDerivAt (A₁ i) (A₂ i) (x i)) ∧
      (∀ i, ∀ᶠ y in 𝓝 (x i),
        HasDerivAt (fun y => expandingWave T g μ b v Θ (Function.update x i y) t) (D₁ i y) y) ∧
      (∀ i, HasDerivAt (D₁ i) (D₂ i) (x i)) ∧
      HasDerivAt (fun t => expandingWave T g μ b v Θ x t) Dt t ∧
      Complex.I * (ℏ : ℝ) * Dt = -((ℏ : ℝ) ^ 2 / (2 * T.m)) * ∑ i, D₂ i +
        g * (‖expandingWave T g μ b v Θ x t‖ ^ 2 : ℝ) * expandingWave T g μ b v Θ x t +
        (ℏ : ℝ) ^ 2 / (2 * T.m) * (∑ i, (A₂ i : ℂ)) *
          Complex.exp (Complex.I * (expandingPhase T b v Θ x t : ℝ)) := by
  have hm := T.hm
  have hħ := ℏ_pos
  have hB := h.volume_pos t
  have hn := inner_pos hg h hx
  -- the wave along one axis
  let c := curv T g b t
  let C : Fin 3 → ℝ := fun i => inner T g μ b x t + c i * x i ^ 2
  let q : Fin 3 → ℝ := fun i => T.m / (2 * ℏ) * (v t i / b t i)
  let K : Fin 3 → ℝ := fun i => expandingPhase T b v Θ x t - q i * x i ^ 2
  have hC : ∀ i, C i - c i * x i ^ 2 = inner T g μ b x t := fun i => by simp only [C]; ring
  have hdens : ∀ i, ∀ᶠ y in 𝓝 (x i), 0 < C i - c i * y ^ 2 ∧
      expandingDensity T g μ b (Function.update x i y) t = C i - c i * y ^ 2 := fun i => by
    filter_upwards [inside_axis x t i hx] with y hy
    have e := inner_update hg h x t i y (μ := μ)
    exact ⟨by rw [← e]; exact inner_pos hg h hy, by rw [density_eq_inner hy, e]⟩
  have hphase : ∀ i y, expandingPhase T b v Θ (Function.update x i y) t = K i + q i * y ^ 2 := by
    intro i y
    have hs : ∑ j, v t j / b t j * Function.update x i y j ^ 2 =
        ∑ j, v t j / b t j * x j ^ 2 + v t i / b t i * (y ^ 2 - x i ^ 2) := by
      rw [← add_sum_erase univ _ (mem_univ i),
        ← add_sum_erase univ (fun j => v t j / b t j * x j ^ 2) (mem_univ i), Function.update_self,
        sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]]
      ring
    simp only [K, q, expandingPhase]
    rw [hs]; ring
  -- the derivative in time
  obtain ⟨A, hA⟩ : ∃ A, √(inner T g μ b x t) = A := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, Complex.exp (Complex.I * (expandingPhase T b v Θ x t : ℝ)) = E := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [← hA]; exact Real.sqrt_pos.2 hn
  have hA2 : A ^ 2 = inner T g μ b x t := by rw [← hA]; exact Real.sq_sqrt hn.le
  have hKx : ∀ i, K i + q i * x i ^ 2 = expandingPhase T b v Θ x t := fun i => by simp only [K]; ring
  have hax := fun i => axis_derivs (C := C i) (c := c i) (K := K i) (q := q i) (y₀ := x i) (A := A)
    (e := E) (by rw [hC]; exact hn) (by rw [hC, hA]) (by rw [hKx, hE])
  have dA := (hasDerivAt_inner hg h x t (μ := μ)).sqrt hn.ne'
  have dS : HasDerivAt (fun t => expandingPhase T b v Θ x t)
      (T.m / (2 * ℏ) * ∑ i, (T.ω i ^ 2 / (b t i ^ 2 * ∏ j, b t j) - (v t i / b t i) ^ 2) * x i ^ 2 -
        μ / (∏ j, b t j) / ℏ) t := by
    refine (((HasDerivAt.fun_sum (u := univ) fun i _ =>
      (((h.deriv_speed t i).div (h.deriv t i) (h.pos t i).ne').mul_const (x i ^ 2))).const_mul
        (T.m / (2 * ℏ))).sub (hΘ t)).congr_deriv ?_
    rw [div_div, mul_comm (∏ j, b t j) (ℏ : ℝ)]
    congr 2
    refine sum_congr rfl fun i _ => ?_
    have := (h.pos t i).ne'; have := hB.ne'
    field_simp
  have dΨ := (dA.ofReal_comp).mul ((dS.ofReal_comp.const_mul Complex.I).cexp)
  rw [hA, hE] at dΨ
  have hval : expandingWave T g μ b v Θ x t = (A : ℂ) * E := by
    rw [expandingWave, density_eq_inner hx, hA, hE]
  have hnorm : ‖expandingWave T g μ b v Θ x t‖ ^ 2 = A ^ 2 := by
    rw [hval, ← hE, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hA0.le]
  have hreal : g * A ^ 2 = μ / ∏ j, b t j -
      T.m / 2 * ∑ i, T.ω i ^ 2 / (b t i ^ 2 * ∏ j, b t j) * x i ^ 2 := by
    have e : ∑ i, T.ω i ^ 2 / (b t i ^ 2 * ∏ j, b t j) * x i ^ 2 =
        (∑ i, T.ω i ^ 2 * (x i / b t i) ^ 2) / ∏ j, b t j := by
      rw [sum_div]
      refine sum_congr rfl fun i _ => ?_
      have := (h.pos t i).ne'; have := hB.ne'
      field_simp
    rw [hA2, inner, potential, e]
    have := hB.ne'; have := hg.ne'
    field_simp
  have hc : ∀ i, c i = T.m * (T.ω i ^ 2 / (b t i ^ 2 * ∏ j, b t j)) / (2 * g) := fun i => by
    have := (h.pos t i).ne'; have := hB.ne'; have := hg.ne'
    simp only [c, curv]; field_simp
  refine ⟨_, _, _, _, _, fun i => ?_, fun i => (hax i).1, fun i => ?_, fun i => (hax i).2.2,
    dΨ.congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [(hdens i).eventually_nhds] with y hy
    refine (hasDerivAt_sqrt_quad hy.self_of_nhds.1).congr_of_eventuallyEq ?_
    filter_upwards [hy] with z hz
    rw [hz.2]
  · filter_upwards [(hdens i).eventually_nhds] with y hy
    refine ((hax i).2.1 y hy.self_of_nhds.1).congr_of_eventuallyEq ?_
    filter_upwards [hy] with z hz
    rw [expandingWave, hz.2, hphase]
  · filter_upwards [inside_time h hx] with s hs
    rw [expandingWave, density_eq_inner hs]; rfl
  · rw [hnorm, hval, hE]
    exact balance_real hm.ne' hg.ne' hA0.ne' hc (fun i => rfl) hA2 hreal E

/-! ## D. The whole cloud -/

/-- The number of atoms stays the same. -/
theorem atoms_expanding (h : IsScaling T.ω b v) (t : ℝ) :
    ∫ x, expandingDensity T g μ b x t = ∫ x, density T g μ x := by
  simp only [expandingDensity, div_eq_inv_mul _ (∏ j, b t j)]
  exact integral_scaled (h.pos t) (density T g μ)

private theorem integral_sq_radius (i j : Fin 3) (F : ℝ → ℝ) :
    ∫ x : Fin 3 → ℝ, x i ^ 2 * F (∑ k, x k ^ 2) = ∫ x : Fin 3 → ℝ, x j ^ 2 * F (∑ k, x k ^ 2) := by
  let σ := Equiv.swap i j
  have h := (volume_measurePreserving_piCongrLeft (fun _ : Fin 3 => ℝ) σ).integral_comp'
    (fun x : Fin 3 → ℝ => x i ^ 2 * F (∑ k, x k ^ 2))
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have e : ∀ k, (MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => ℝ) σ) x (σ k) = x k := fun k =>
    Equiv.piCongrLeft_apply_apply (fun _ : Fin 3 => ℝ) σ x k
  have e1 : (MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => ℝ) σ) x i = x j := by
    rw [← e j]; simp [σ]
  have e2 : ∑ k, (MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => ℝ) σ) x k ^ 2 = ∑ k, x k ^ 2 := by
    rw [← Equiv.sum_comp σ]; exact sum_congr rfl fun k _ => by rw [e]
  simp only [e1, e2]

/-- In the trap the potential energy is shared equally by the three axes: `½ m ωᵢ² ∫ xᵢ² n = μN/7`. -/
theorem axis_energy (hg : 0 < g) (hμ : 0 < μ) (i : Fin 3) :
    T.m / 2 * T.ω i ^ 2 * ∫ x, x i ^ 2 * density T g μ x = μ / 7 * ∫ x, density T g μ x := by
  have hm := T.hm
  have hR := ThomasFermi.radius_pos T hμ
  let F : ℝ → ℝ := fun s => μ / g * max 0 (1 - s)
  -- in units of the radii the cloud is a ball
  have hF : ∀ x, density T g μ x = F (∑ k, (x k / radius T μ k) ^ 2) := fun x => by
    rw [density, ThomasFermi.potential_eq T hμ, ThomasFermi.radiusSq]
    generalize ∑ k, (x k / radius T μ k) ^ 2 = s
    simp only [F]
    rw [show μ - μ * s = μ * (1 - s) by ring, ← mul_zero μ, ← mul_max_of_nonneg _ _ hμ.le, mul_zero]
    ring
  have hE : ∀ k, T.m / 2 * T.ω k ^ 2 * ∫ x, x k ^ 2 * density T g μ x =
      μ * (∏ l, radius T μ l) * ∫ y : Fin 3 → ℝ, y k ^ 2 * F (∑ l, y l ^ 2) := fun k => by
    have h1 := integral_rescale hR fun y : Fin 3 → ℝ => y k ^ 2 * F (∑ l, y l ^ 2)
    have hr2 : radius T μ k ^ 2 = 2 * μ / T.m / T.ω k ^ 2 := by
      rw [radius, div_pow, Real.sq_sqrt (by positivity)]
    have hω := T.hω k
    rw [mul_assoc μ, ← h1, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hF, div_pow]
    rw [hr2]
    field_simp
  have heq : ∀ k, T.m / 2 * T.ω k ^ 2 * ∫ x, x k ^ 2 * density T g μ x =
      T.m / 2 * T.ω i ^ 2 * ∫ x, x i ^ 2 * density T g μ x := fun k => by
    rw [hE, hE, integral_sq_radius k i]
  -- the three parts add up to the trap energy `(3/7) μN`
  have hint : ∀ k, Integrable fun x => T.m / 2 * T.ω k ^ 2 * (x k ^ 2 * density T g μ x) := fun k => by
    have hω := T.hω k
    refine (ThomasFermi.integrable_potential_mul_density T hg hμ).mono' ?_ (Eventually.of_forall fun x => ?_)
    · exact ((((continuous_apply k).pow 2).aestronglyMeasurable).mul
        (ThomasFermi.integrable_density T hg hμ).aestronglyMeasurable).const_mul _
    · have hd := ThomasFermi.density_nonneg T hg (μ := μ) x
      rw [Real.norm_of_nonneg (by positivity), ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hd
      rw [potential, mul_assoc]
      exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun k => T.ω k ^ 2 * x k ^ 2)
        (fun l _ => by positivity) (mem_univ k)) (by positivity)
  have hsum : ∑ k, T.m / 2 * T.ω k ^ 2 * ∫ x, x k ^ 2 * density T g μ x =
      ∫ x, potential T x * density T g μ x := by
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ fun k _ => hint k]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [potential, mul_sum, sum_mul]
    exact sum_congr rfl fun k _ => by ring
  rw [sum_congr rfl fun k _ => heq k, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    (ThomasFermi.energy_parts T hg hμ).1] at hsum
  push_cast at hsum
  linarith

/-- **The kinetic energy of the expansion**, `∑ ∫ ½ m uᵢ² n = (2/7) μN (1 - 1/(b₁b₂b₃))`. It comes from the
interaction energy, which was `(2/7) μN` in the trap. -/
theorem kinetic_energy (hg : 0 < g) (hμ : 0 < μ) (h : IsScaling T.ω b v) (t : ℝ) :
    ∑ i, ∫ x, T.m / 2 * flow b v x t i ^ 2 * expandingDensity T g μ b x t =
      2 / 7 * μ * (∫ x, density T g μ x) * (1 - 1 / ∏ j, b t j) := by
  have e : ∀ i, ∫ x, T.m / 2 * flow b v x t i ^ 2 * expandingDensity T g μ b x t =
      μ / 7 * (∫ x, density T g μ x) * (v t i / T.ω i) ^ 2 := fun i => by
    have h1 := integral_sq_scaled (h.pos t) (density T g μ) i
    have hω := (T.hω i).ne'
    have hb := (h.pos t i).ne'
    rw [← axis_energy hg hμ i]
    calc _ = ∫ x : Fin 3 → ℝ, T.m / 2 * (v t i / b t i) ^ 2 *
          (x i ^ 2 * ((∏ j, b t j)⁻¹ * density T g μ fun i => x i / b t i)) := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          simp only [flow, expandingDensity]; ring
      _ = _ := by
          rw [integral_const_mul, h1]
          field_simp
  rw [sum_congr rfl fun i _ => e i, ← mul_sum, h.sum_sq_eq T.hω]
  ring

/-- **In the end all of the interaction energy is motion.** -/
theorem tendsto_kinetic_energy (hg : 0 < g) (hμ : 0 < μ) (h : IsScaling T.ω b v) :
    Tendsto (fun t => ∑ i, ∫ x, T.m / 2 * flow b v x t i ^ 2 * expandingDensity T g μ b x t) atTop
      (𝓝 (g / 2 * ∫ x, density T g μ x ^ 2)) := by
  obtain ⟨V, -, hV, -, hsum⟩ := h.exists_velocity T.hω (by norm_num)
  have h1 : Tendsto (fun t => ∑ i, (v t i / T.ω i) ^ 2) atTop (𝓝 2) := by
    rw [← hsum]; exact tendsto_finsetSum _ fun i _ => ((hV i).div_const _).pow 2
  have h2 := h1.const_mul (1 / 7 * μ * ∫ x, density T g μ x)
  rw [(ThomasFermi.energy_parts T hg hμ).2]
  refine (h2.congr fun t => ?_).trans (le_of_eq ?_)
  · rw [kinetic_energy hg hμ h, h.sum_sq_eq T.hω]; ring
  · congr 1; ring

/-- **The aspect ratio of a released condensate inverts.** Let the trap be tighter along `i` than along
`j`. The half length `Rᵢbᵢ` along `i` is the smaller one until a time `t₁ > 0` and the larger one at every
later time. This needs no assumption on how elongated the trap is. -/
theorem condensate_inversion (hμ : 0 < μ) (h : IsScaling T.ω b v) {i j : Fin 3} (hij : T.ω j < T.ω i) :
    ∃ t₁, 0 < t₁ ∧ (∀ t ∈ Set.Ico 0 t₁, radius T μ i * b t i < radius T μ j * b t j) ∧
      ∀ t, t₁ < t → radius T μ j * b t j < radius T μ i * b t i := by
  have hs : 0 < √(2 * μ / T.m) := Real.sqrt_pos.2 (div_pos (by linarith) T.hm)
  have e : ∀ k t, radius T μ k * b t k = √(2 * μ / T.m) * (b t k / T.ω k) := fun k t => by
    rw [radius]; ring
  obtain ⟨t₁, h1, hlt, -, hgt⟩ := h.inversion T.hω hij
  refine ⟨t₁, h1, fun t ht => ?_, fun t ht => ?_⟩
  · rw [e, e]; exact mul_lt_mul_of_pos_left (hlt t ht) hs
  · rw [e, e]; exact mul_lt_mul_of_pos_left (hgt t ht) hs

/-- The ratio of the half lengths tends to a limit above one, while that of a thermal cloud tends to one
(`tendsto_thermal_ratio`). -/
theorem condensate_final_ratio (hμ : 0 < μ) (h : IsScaling T.ω b v) {i j : Fin 3} (hij : T.ω j < T.ω i) :
    ∃ r, 1 < r ∧ Tendsto (fun t => radius T μ i * b t i / (radius T μ j * b t j)) atTop (𝓝 r) := by
  have hs : √(2 * μ / T.m) ≠ 0 := (Real.sqrt_pos.2 (div_pos (by linarith) T.hm)).ne'
  obtain ⟨r, hr, hlim⟩ := h.limit_ratio T.hω hij
  refine ⟨r, hr, hlim.congr fun t => ?_⟩
  have e : ∀ k, radius T μ k * b t k = √(2 * μ / T.m) * (b t k / T.ω k) := fun k => by rw [radius]; ring
  rw [e, e, mul_div_mul_left _ _ hs]

end PhyslibColdAtoms.TimeOfFlight
