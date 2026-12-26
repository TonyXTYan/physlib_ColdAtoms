/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.MissedApart
import PhyslibColdAtoms.Scattering.LaserBeams
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The equation of motion of an atom in a pulsed laser beam

## Overview

A laser beam that takes an atom from one of two momentum states to the other, with any pulse shape in time and any continuous profile in space. For an atom at a known place it does
what the pulse matrix of `physlib_QuantumMechanics` says, with the strength at this place.

## Key results

* `cutPulse`, `cutPulse_matrix` : the first part of a pulse.
* `beam` : the lasers. They are off before and after the pulse.
* `beamMatrix`, `beam_turns` : **the matrices of the pulse solve the equation of motion of an atom at a known place**, before, during and after the pulse.

## Hypotheses

Two momentum states. The laser frequency is constant during the pulse, and the laser phase and the pulse shape are the same everywhere in the beam.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate

/-! ## A. A pulse that is cut off early -/

/-- The first part of a pulse, up to the time `τ`. -/
def cutPulse (P : PulseShape) {τ : ℝ} (hτ : 0 ≤ τ) : PulseShape := ⟨τ, P.strength, hτ, P.cont, P.nonneg⟩

/-- Up to there it is the same pulse. -/
lemma cutPulse_matrix (P : PulseShape) {τ : ℝ} (hτ : τ ∈ Icc 0 P.duration) (Δ φ : ℝ) : P.matrix Δ φ τ = wholePulse (cutPulse P hτ.1) Δ φ := by
  have h := P.solves Δ
  have h1 : (cutPulse P hτ.1).Solves Δ (P.stay Δ) (P.move Δ) :=
    ⟨fun t ht => h.left t ⟨ht.1, ht.2.trans hτ.2⟩, fun t ht => h.right t ⟨ht.1, ht.2.trans hτ.2⟩⟩
  obtain ⟨e1, e2⟩ := h1.unique ((cutPulse P hτ.1).solves Δ) (by simp) (by simp) (t := τ) ⟨hτ.1, le_rfl⟩
  rw [wholePulse, PulseShape.matrix, PulseShape.matrix, e1, e2]; rfl

lemma continuous_matrix_scale {α : Type*} [TopologicalSpace α] (P : PulseShape) {r Δ : α → ℝ} (cr : Continuous r) (r0 : ∀ a, 0 ≤ r a) (cΔ : Continuous Δ) (φ : ℝ)
    {τ : ℝ} (hτ : τ ∈ Icc 0 P.duration) (i j : Fin 2) : Continuous fun a => (P.scale (r0 a)).matrix (Δ a) φ τ i j := by
  have e : ∀ a, (P.scale (r0 a)).matrix (Δ a) φ τ = wholePulse ((cutPulse P hτ.1).scale (r0 a)) (Δ a) φ := fun a =>
    cutPulse_matrix (P.scale (r0 a)) hτ (Δ a) φ
  simp only [e]
  exact continuous_wholePulse_scale _ cr r0 cΔ φ i j

/-! ## B. One atom -/

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [MeasurableSpace S] [BorelSpace S]

/-- Half of the detuning goes to each state. -/
noncomputable def halfSign : Fin 2 → ℝ := ![1 / 2, -(1 / 2)]

/-- **A laser beam with the pulse shape `P`**, switched on at the time `s₀`. It takes an atom from one of two states to the other. `energy` are the energies of the two states over
`ħ`, in the frame that turns with the lasers. `g v` is the strength at the place `x = vT`, and `φ` the laser phase. -/
noncomputable def beam (energy : Fin 2 → S → ℝ) (P : PulseShape) (s₀ : ℝ) (g : S → ℝ) (φ : ℝ) : Lasers (Fin 2) S where
  energy := energy
  strength i j s := !![0, ph (-φ); ph φ, 0] i j * ((if s ∈ Ico s₀ (s₀ + P.duration) then P.strength (s - s₀) / 2 else 0 : ℝ) : ℂ)
  profile _ _ v := g v

omit [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] in
/-- A beam never leaves an atom in its state and only changes its phase. -/
lemma beam_diagonal (energy : Fin 2 → S → ℝ) (P : PulseShape) (s₀ : ℝ) (g : S → ℝ) (φ : ℝ) (i : Fin 2) (s : ℝ) : (beam energy P s₀ g φ).strength i i s = 0 := by
  fin_cases i <;> simp [beam]

/-- The time in the pulse. -/
noncomputable def pulseTime (P : PulseShape) (s₀ s : ℝ) : ℝ := max 0 (min (s - s₀) P.duration)

lemma pulseTime_mem (P : PulseShape) (s₀ s : ℝ) : pulseTime P s₀ s ∈ Icc 0 P.duration :=
  ⟨le_max_left _ _, max_le P.duration_nonneg (min_le_right _ _)⟩

/-- What the beam does to an atom at the place `u κ`: the matrix of the pulse with the strength there, in the frame of the amplitudes without their free phases. -/
noncomputable def beamMatrix (energy : Fin 2 → S → ℝ) (P : PulseShape) (s₀ : ℝ) {g : S → ℝ} (g0 : ∀ v, 0 ≤ g v) (φ : ℝ) (u : S → S) (s : ℝ) (κ : S) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => ph (halfSign i * (energy 0 κ - energy 1 κ) * (s₀ + pulseTime P s₀ s)) *
    (P.scale (g0 (u κ))).matrix (energy 0 κ - energy 1 κ) φ (pulseTime P s₀ s) i j * ph (-(halfSign j * (energy 0 κ - energy 1 κ) * s₀))

section Beam

variable {energy : Fin 2 → S → ℝ} {P : PulseShape} {s₀ : ℝ} {g : S → ℝ} {φ : ℝ} {u : S → S}

omit [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] in
lemma beam_regular (cE : ∀ i, Continuous (energy i)) (cg : Continuous g) (g0 : ∀ v, 0 ≤ g v) {B : ℝ} (hB : ∀ v, g v ≤ B) :
    ∃ A, 0 ≤ A ∧ (beam energy P s₀ g φ).Regular A B := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (P.cont.continuousOn (s := Icc 0 P.duration))
  refine ⟨|C|, abs_nonneg _, cE, fun i j => Complex.continuous_ofReal.comp cg, fun i j s => ?_, fun i j v => ?_⟩
  · have h1 : ‖(!![0, ph (-φ); ph φ, 0] : Matrix (Fin 2) (Fin 2) ℂ) i j‖ ≤ 1 := by fin_cases i <;> fin_cases j <;> simp [norm_ph]
    rw [beam, norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) h1).trans ?_
    rw [Complex.norm_real]
    split_ifs with h
    · have h2 := hC (s - s₀) ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [norm_div, Real.norm_ofNat]
      have := le_abs_self C
      linarith [norm_nonneg (P.strength (s - s₀))]
    · simp
  · change ‖((g v : ℝ) : ℂ)‖ ≤ B
    rw [Complex.norm_real, Real.norm_of_nonneg (g0 v)]; exact hB v

omit [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] in
/-- Before the pulse nothing has happened. -/
lemma beamMatrix_start (g0 : ∀ v, 0 ≤ g v) {s : ℝ} (hs : s ≤ s₀) (κ : S) : beamMatrix energy P s₀ g0 φ u s κ = 1 := by
  have e : pulseTime P s₀ s = 0 := max_eq_left ((min_le_left _ _).trans (by linarith))
  ext i j
  rw [beamMatrix, Matrix.of_apply, e, PulseShape.matrix_start, add_zero]
  rcases eq_or_ne i j with rfl | h
  · rw [Matrix.one_apply_eq, mul_one, ph_mul_neg]
  · rw [Matrix.one_apply_ne h, mul_zero, zero_mul]

omit [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] in
/-- One entry of the pulse solves the Schrödinger equation. -/
lemma hasDerivAt_entry (P : PulseShape) (Δ φ : ℝ) {τ : ℝ} (hτ : τ ∈ Icc 0 P.duration) (i j : Fin 2) :
    HasDerivAt (fun τ => P.matrix Δ φ τ i j) (-Complex.I * (halfSign i * Δ * P.matrix Δ φ τ i j +
      ∑ k, (!![0, ph (-φ); ph φ, 0] : Matrix (Fin 2) (Fin 2) ℂ) i k * (P.strength τ / 2 : ℝ) * P.matrix Δ φ τ k j)) τ := by
  have h := hasDerivAt_pi.1 (P.hasDerivAt_matrix Δ (φ := φ) one_ne_zero (Pi.single j 1) hτ) i
  have e : ∀ τ i, (P.matrix Δ φ τ).mulVec (Pi.single j 1) i = P.matrix Δ φ τ i j := fun τ i => by simp
  simp only [e] at h
  refine h.congr_deriv ?_
  simp only [gen, FunLike.coe_smul, Pi.smul_apply, ham_apply, e, smul_eq_mul]
  fin_cases i
  · simp only [halfSign, Fin.sum_univ_two, Fin.zero_eta, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    push_cast; ring
  · simp only [halfSign, Fin.sum_univ_two, Fin.mk_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    push_cast; ring

omit [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] in
/-- **A beam acts on an atom at a known place as a pulse** with the strength there, and with the detuning `E₀ - E₁`. -/
theorem beam_turns (cE : ∀ i, Continuous (energy i)) (cg : Continuous g) (g0 : ∀ v, 0 ≤ g v) (cu : Continuous u) (σ₀ σ₁ : ℝ) :
    (beam energy P s₀ g φ).Turns u σ₀ σ₁ (beamMatrix energy P s₀ g0 φ u) := by
  have cp : Continuous ph := by unfold ph; fun_prop
  have cΔ : Continuous fun κ => energy 0 κ - energy 1 κ := (cE 0).sub (cE 1)
  have cT : Continuous (pulseTime P s₀) := by unfold pulseTime; fun_prop
  have cM : ∀ κ i j, ContinuousOn (fun τ => (P.scale (g0 (u κ))).matrix (energy 0 κ - energy 1 κ) φ τ i j) (Icc 0 P.duration) := fun κ i j τ hτ =>
    (hasDerivAt_entry (P.scale (g0 (u κ))) _ φ hτ i j).continuousAt.continuousWithinAt
  refine ⟨fun s i j => ?_, ⟨1, fun s _ κ i j => ?_⟩, fun κ i j => ?_, fun s hs κ i j => ?_⟩
  · have h1 := continuous_matrix_scale P (cg.comp cu) (fun κ => g0 (u κ)) cΔ φ (pulseTime_mem P s₀ s) i j
    exact (((cp.comp ((cΔ.const_mul (halfSign i)).mul_const _)).mul h1).mul (cp.comp ((cΔ.const_mul (halfSign j)).mul_const _).neg)).measurable
  · rw [beamMatrix, Matrix.of_apply, norm_mul, norm_mul, norm_ph, norm_ph, one_mul, mul_one]
    exact entry_norm_bound_of_unitary ((P.scale (g0 (u κ))).matrix_mem_unitaryGroup _ φ (pulseTime_mem P s₀ s)) i j
  · refine Continuous.continuousOn ?_
    have h1 : Continuous fun s => (P.scale (g0 (u κ))).matrix (energy 0 κ - energy 1 κ) φ (pulseTime P s₀ s) i j :=
      continuousOn_univ.1 ((cM κ i j).comp cT.continuousOn fun s _ => pulseTime_mem P s₀ s)
    exact ((cp.comp ((continuous_const.add cT).const_mul _)).mul h1).mul continuous_const
  · obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = energy 0 κ - energy 1 κ := ⟨_, rfl⟩
    by_cases h : s ∈ Ico s₀ (s₀ + P.duration)
    · -- during the pulse
      have hτ : s - s₀ ∈ Icc 0 P.duration := ⟨by linarith [h.1], by linarith [h.2]⟩
      have e : ∀ r ∈ Ico s₀ (s₀ + P.duration), pulseTime P s₀ r = r - s₀ := fun r hr => by
        rw [pulseTime, min_eq_left (by linarith [hr.2]), max_eq_right (by linarith [hr.1])]
      have ev : ∀ᶠ r in 𝓝[≥] s, r ∈ Ico s₀ (s₀ + P.duration) := by
        filter_upwards [Ico_mem_nhdsGE h.2] with r hr using ⟨h.1.trans hr.1, hr.2⟩
      have d1 := (hasDerivAt_entry (P.scale (g0 (u κ))) Δ φ hτ i j).scomp s ((hasDerivAt_id s).sub_const s₀)
      have d2 : HasDerivAt (fun r : ℝ => ph (halfSign i * Δ * r)) (ph (halfSign i * Δ * s) * (Complex.I * (halfSign i * Δ : ℝ))) s := by
        have := (((hasDerivAt_id s).const_mul (halfSign i * Δ)).ofReal_comp.mul_const Complex.I).cexp
        refine this.congr_deriv ?_
        simp only [ph, id, mul_one]; ring
      have d3 := ((d2.mul d1).mul_const (ph (-(halfSign j * Δ * s₀)))).hasDerivWithinAt (s := Ici s)
      refine (d3.congr_of_eventuallyEq (f₁ := fun s => beamMatrix energy P s₀ g0 φ u s κ i j) ?_ ?_).congr_deriv ?_
      · filter_upwards [ev] with r hr
        rw [beamMatrix, Matrix.of_apply, e r hr, ← hΔ, add_sub_cancel]; rfl
      · rw [beamMatrix, Matrix.of_apply, e s h, ← hΔ, add_sub_cancel]; rfl
      · have key : ∀ k, i ≠ k → ph (halfSign i * Δ * s) = ph (s * (energy i κ - energy k κ)) * ph (halfSign k * Δ * s) := fun k hk => by
          rw [← ph_add, hΔ]; congr 1
          fin_cases i <;> fin_cases k <;> first | exact absurd rfl hk | (simp [halfSign]; ring)
        have off : ∀ k, (!![0, ph (-φ); ph φ, 0] : Matrix (Fin 2) (Fin 2) ℂ) i k * ph (halfSign i * Δ * s) =
            (!![0, ph (-φ); ph φ, 0] : Matrix (Fin 2) (Fin 2) ℂ) i k * (ph (s * (energy i κ - energy k κ)) * ph (halfSign k * Δ * s)) := fun k => by
          rcases eq_or_ne i k with rfl | hk
          · fin_cases i <;> simp
          · rw [key k hk]
        have e1 : ∀ k, beamMatrix energy P s₀ g0 φ u s κ k j = ph (halfSign k * Δ * s) * (P.scale (g0 (u κ))).matrix Δ φ (s - s₀) k j * ph (-(halfSign j * Δ * s₀)) := fun k => by
          rw [beamMatrix, Matrix.of_apply, e s h, ← hΔ, add_sub_cancel]
        simp only [e1, beam, ite_eq_left h, Function.comp, id, one_smul]
        rw [mul_add, mul_add, add_mul, add_mul, ← add_assoc]
        have z : ph (halfSign i * Δ * s) * (Complex.I * ((halfSign i * Δ : ℝ) : ℂ)) * (P.scale (g0 (u κ))).matrix Δ φ (s - s₀) i j * ph (-(halfSign j * Δ * s₀)) +
            ph (halfSign i * Δ * s) * (-Complex.I * ((halfSign i : ℂ) * Δ * (P.scale (g0 (u κ))).matrix Δ φ (s - s₀) i j)) * ph (-(halfSign j * Δ * s₀)) = 0 := by
          push_cast; ring
        rw [z, zero_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        have o := off k
        have st : (P.scale (g0 (u κ))).strength (s - s₀) = g (u κ) * P.strength (s - s₀) := rfl
        rw [st]
        push_cast
        linear_combination (-Complex.I * (g (u κ) * P.strength (s - s₀) / 2) * (P.scale (g0 (u κ))).matrix Δ φ (s - s₀) k j * ph (-(halfSign j * Δ * s₀))) * o
    · -- before and after it
      have ev : ∀ᶠ r in 𝓝[≥] s, pulseTime P s₀ r = pulseTime P s₀ s := by
        have T0 := P.duration_nonneg
        rcases lt_or_ge s s₀ with h1 | h1
        · filter_upwards [Ico_mem_nhdsGE h1] with r hr
          have z : ∀ r < s₀, pulseTime P s₀ r = 0 := fun r hr => max_eq_left ((min_le_left _ _).trans (by linarith))
          rw [z r hr.2, z s h1]
        · have h2 : s₀ + P.duration ≤ s := not_lt.1 fun h2 => h ⟨h1, h2⟩
          filter_upwards [self_mem_nhdsWithin] with r hr
          have z : ∀ r ≥ s, pulseTime P s₀ r = P.duration := fun r hr => by rw [pulseTime, min_eq_right (by linarith), max_eq_right T0]
          rw [z r hr, z s le_rfl]
      refine ((hasDerivWithinAt_const s (Ici s) (beamMatrix energy P s₀ g0 φ u s κ i j)).congr_of_eventuallyEq (ev.mono fun r hr => ?_) rfl).congr_deriv ?_
      · simp only [beamMatrix, Matrix.of_apply, hr]
      · simp only [beam, ite_eq_right h, Complex.ofReal_zero, mul_zero, zero_mul, Finset.sum_const_zero]

end Beam

end PhyslibColdAtoms.Scattering
