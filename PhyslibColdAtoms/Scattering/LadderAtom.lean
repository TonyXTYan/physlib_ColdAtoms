/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.LadderPair

/-!
# One atom on its ladder of momentum states

## Overview

The energies, velocities and lasers of a `FlyingAtom` on all rungs of its ladder. In the frame that turns with the lasers the rung `n` has the energy `E₀ - nΔ + n(n - 1)ω_r`, with the detuning `Δ` of the
atom and the recoil frequency `ω_r = c‖p' - p‖²`. So the two rungs `0` and `1` are resonant, and every other step isn't.

## Key results

* `FlyingAtom.rungEnergy_eq` : the energies on the ladder.
* `FlyingAtom.recoil_le_gap` : **a wrong step from one of the two states is detuned by at least `ω_r`**, for an atom with a Doppler shift of at most `ω_r`.
* `FlyingAtom.mirrorLadder`, `FlyingAtom.splitLadder` : the two pulses on the ladder. On the two states they are `mirrorLaser` and `splitLaser`.
* `norm_spread_le` : the entries of the matrix of a quiet pulse.

## Hypotheses

Kinetic energies `c‖κ + p‖²`, and a constant laser frequency during a pulse, which `SweptFlight` drops.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate

variable {ρ : Type*} [Fintype ρ]

namespace FlyingAtom

variable (A : FlyingAtom) (rung : ρ → ℤ)

/-! ## A. The energies on the ladder -/

/-- The momentum of a rung: the lasers give an atom the momentum `p' - p` per step. -/
noncomputable def rungSite (i : Fin 2 ⊕ ρ) : Space3 := A.p + (rungs rung i : ℝ) • (A.p' - A.p)

/-- The energies over `ħ` in the frame that turns with the lasers, once per step. -/
noncomputable def rungEnergy (i : Fin 2 ⊕ ρ) (κ : Space3) : ℝ := A.c * ‖κ + A.rungSite rung i‖ ^ 2 - rungs rung i * A.freq

/-- The velocities. -/
noncomputable def rungVelocity (i : Fin 2 ⊕ ρ) (κ : Space3) : Space3 := (2 * A.c) • (κ + A.rungSite rung i)

/-- The energy of one wrong step, `c‖p' - p‖²`. For an atom that takes the momentum `ħ(p' - p)` it is the recoil frequency. -/
noncomputable def recoil : ℝ := A.c * ‖A.p' - A.p‖ ^ 2

omit [Fintype ρ] in
lemma rungSite_inl (a : Fin 2) : A.rungSite rung (.inl a) = A.site a := by
  fin_cases a <;> simp [rungSite, rungs, site]

omit [Fintype ρ] in
lemma rungEnergy_inl (a : Fin 2) : A.rungEnergy rung (.inl a) = A.energy a := by
  funext κ
  rw [rungEnergy, rungSite_inl, energy, kinetic]
  fin_cases a <;> simp [rungs]

omit [Fintype ρ] in
lemma rungVelocity_inl (a : Fin 2) : A.rungVelocity rung (.inl a) = A.velocity a := by
  funext κ; rw [rungVelocity, rungSite_inl, velocity]

omit [Fintype ρ] in
lemma continuous_rungEnergy (i : Fin 2 ⊕ ρ) : Continuous (A.rungEnergy rung i) := by unfold rungEnergy; fun_prop

omit [Fintype ρ] in
lemma continuous_rungVelocity (i : Fin 2 ⊕ ρ) : Continuous (A.rungVelocity rung i) := by unfold rungVelocity; fun_prop

omit [Fintype ρ] in
/-- **The energies on the ladder**: resonant steps, and a detuning that grows with the distance from the two states. -/
lemma rungEnergy_eq (i : Fin 2 ⊕ ρ) (κ : Space3) :
    A.rungEnergy rung i κ = A.energy 0 κ - rungs rung i * A.detuning κ + (rungs rung i) * (rungs rung i - 1) * A.recoil := by
  have e0 : A.energy 0 κ = A.c * ‖κ + A.p‖ ^ 2 := by simp [energy, kinetic, site]
  have e1 : A.energy 1 κ = A.c * ‖κ + A.p + (A.p' - A.p)‖ ^ 2 - A.freq := by simp [energy, kinetic, site]
  rw [detuning, e0, e1, rungEnergy, rungSite, recoil, ← add_assoc, norm_add_sq_real (κ + A.p) (_ • _), norm_add_sq_real (κ + A.p) (A.p' - A.p), inner_smul_right, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs]
  ring

omit [Fintype ρ] in
/-- **A wrong step is detuned by at least the recoil frequency**, for an atom whose Doppler shift is smaller than that. -/
lemma recoil_le_gap {q : ρ} (h01 : rung q ≠ 0 ∧ rung q ≠ 1) {κ : Space3} (hκ : |A.detuning κ| ≤ A.recoil) (φ : ℝ) (a : Fin 2)
    (h : hop φ (rungs rung (.inr q)) (rungs rung (.inl a)) ≠ 0) : A.recoil ≤ |A.rungEnergy rung (.inr q) κ - A.rungEnergy rung (.inl a) κ| := by
  obtain ⟨h0, h1⟩ := h01
  have e0 : rungs rung (.inl 0) = 0 := rfl
  have e1 : rungs rung (.inl 1) = 1 := rfl
  have e2 : rungs rung (.inr q) = rung q := rfl
  have hs := abs_le.1 hκ
  rw [rungEnergy_eq, rungEnergy_eq]
  have cases : (a = 0 ∧ rung q = -1) ∨ (a = 1 ∧ rung q = 2) := by
    by_contra hc
    refine h (hop_eq_zero ?_ ?_) <;> fin_cases a
    · change _ ≠ rungs rung (.inl 0) + 1; omega
    · change _ ≠ rungs rung (.inl 1) + 1; simp at hc; omega
    · change rungs rung (.inl 0) ≠ _; simp at hc; omega
    · change rungs rung (.inl 1) ≠ _; omega
  rcases cases with ⟨rfl, hq⟩ | ⟨rfl, hq⟩
  · rw [e0, e2, hq]
    refine le_trans ?_ (le_abs_self _)
    push_cast; linarith
  · rw [e1, e2, hq]
    refine le_trans ?_ (le_abs_self _)
    push_cast; linarith

/-! ## B. The two pulses on the ladder -/

/-- The mirror pulse. -/
noncomputable def mirrorLadder : Lasers (Fin 2 ⊕ ρ) Space3 := ladder (A.rungEnergy rung) rung A.mirror 0 A.mirrorProfile A.χ

/-- The splitting pulse, with the laser phase `φ`. -/
noncomputable def splitLadder (φ : ℝ) : Lasers (Fin 2 ⊕ ρ) Space3 :=
  ladder (A.rungEnergy rung) rung A.split (A.mirror.duration + A.delay) A.splitProfile (φ + A.freq * A.delay)

omit [Fintype ρ] in
lemma mirrorLadder_two : (A.mirrorLadder rung).two = A.mirrorLaser := by
  rw [mirrorLadder, ladder_two, mirrorLaser]; congr 1; funext a; exact A.rungEnergy_inl rung a

omit [Fintype ρ] in
lemma splitLadder_two (φ : ℝ) : (A.splitLadder rung φ).two = A.splitLaser φ := by
  rw [splitLadder, ladder_two, splitLaser]; congr 1; funext a; exact A.rungEnergy_inl rung a

omit [Fintype ρ] in
lemma ladder_flies : (A.mirrorLadder rung).quiet.Flies (A.rungVelocity rung) := by
  refine ⟨fun i => (A.continuous_rungVelocity rung i).measurable, fun _ η => A.c * ‖η‖ ^ 2, fun i η κ ε => ?_⟩
  have e : κ - ε • η + A.rungSite rung i = (κ + A.rungSite rung i) - ε • η := by abel
  simp only [mirrorLadder, ladder, Lasers.quiet, rungEnergy, rungVelocity]
  rw [e, norm_sub_sq_real, inner_smul_right, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_comm]
  ring

variable [DecidableEq ρ]

/-- What the quiet mirror pulse does to an atom from the state `n`. -/
noncomputable def mirrorSpread (σ : ℝ) (n : Fin 2 ⊕ ρ) : ℝ → Space3 → Matrix (Fin 2 ⊕ ρ) (Fin 2 ⊕ ρ) ℂ :=
  (A.mirrorLadder rung).spread (A.rungVelocity rung n) 0 σ (beamMatrix (fun a => A.rungEnergy rung (.inl a)) A.mirror 0 A.mirrorProfile_nonneg A.χ (A.rungVelocity rung n))

/-- What the quiet splitting pulse does to the part `c` of the atom. -/
noncomputable def splitSpread (φ ρ₀ ρ₁ : ℝ) (c : (Fin 2 ⊕ ρ) × (Fin 2 ⊕ ρ)) : ℝ → Space3 → Matrix (Fin 2 ⊕ ρ) (Fin 2 ⊕ ρ) ℂ :=
  (A.splitLadder rung φ).spread (fun κ => (1 / 2 : ℝ) • (A.rungVelocity rung c.1 κ + A.rungVelocity rung c.2 κ)) ρ₀ ρ₁
    (beamMatrix (fun a => A.rungEnergy rung (.inl a)) A.split (A.mirror.duration + A.delay) A.splitProfile_nonneg (φ + A.freq * A.delay)
      (fun κ => (1 / 2 : ℝ) • (A.rungVelocity rung c.1 κ + A.rungVelocity rung c.2 κ)))

variable {B : ℝ}

lemma mirrorSpread_turns (hB : ∀ κ, A.mirrorBeam.strength κ ≤ B) {σ : ℝ} (hσ : 0 ≤ σ) (n : Fin 2 ⊕ ρ) :
    (A.mirrorLadder rung).quiet.Turns (A.rungVelocity rung n) 0 σ (A.mirrorSpread rung σ n) :=
  ladder_turns (A.continuous_rungEnergy rung) A.continuous_mirrorProfile A.mirrorProfile_nonneg (fun _ => hB _) (A.continuous_rungVelocity rung n) hσ

lemma splitSpread_turns (hB : ∀ κ, A.splitBeam.strength κ ≤ B) (φ : ℝ) {ρ₀ ρ₁ : ℝ} (hρ : ρ₀ ≤ ρ₁) (c : (Fin 2 ⊕ ρ) × (Fin 2 ⊕ ρ)) :
    (A.splitLadder rung φ).quiet.Turns (fun κ => (1 / 2 : ℝ) • (A.rungVelocity rung c.1 κ + A.rungVelocity rung c.2 κ)) ρ₀ ρ₁ (A.splitSpread rung φ ρ₀ ρ₁ c) :=
  ladder_turns (A.continuous_rungEnergy rung) A.continuous_splitProfile A.splitProfile_nonneg (fun _ => hB _)
    (((A.continuous_rungVelocity rung c.1).add (A.continuous_rungVelocity rung c.2)).const_smul (1 / 2 : ℝ)) hρ

end FlyingAtom

/-! ## C. How many atoms go astray -/

section Weights

variable [DecidableEq ρ] {rung : ρ → ℤ} {X : ℝ}

/-- The bounds for the entries of a quiet pulse: `X` for the atoms that go astray, which only reach the next state. -/
def entry (rung : ρ → ℤ) (X : ℝ) : Fin 2 ⊕ ρ → Fin 2 ⊕ ρ → ℝ
  | .inl _, .inl _ => 1
  | .inr q, .inl _ => X * nextTo rung q
  | .inl _, .inr _ => 0
  | .inr q, .inr q' => if q = q' then 1 else 0

/-- The bound after one pulse. -/
def firstWeight (rung : ρ → ℤ) (X : ℝ) : Fin 2 ⊕ ρ → ℝ := Sum.elim (fun _ => 1) fun q => X * nextTo rung q

/-- The bound after two pulses. -/
def secondWeight (rung : ρ → ℤ) (X : ℝ) : Fin 2 ⊕ ρ → ℝ := Sum.elim (fun _ => 2) fun q => 3 * (X * nextTo rung q)

omit [Fintype ρ] in
lemma entry_nonneg (hX : 0 ≤ X) (i j : Fin 2 ⊕ ρ) : 0 ≤ entry rung X i j := by
  rcases i with a | q <;> rcases j with b | q'
  · exact zero_le_one
  · exact le_rfl
  · exact mul_nonneg hX (nextTo_nonneg _ _)
  · simp only [entry]; positivity

omit [Fintype ρ] [DecidableEq ρ] in
lemma firstWeight_nonneg (hX : 0 ≤ X) (i : Fin 2 ⊕ ρ) : 0 ≤ firstWeight rung X i := by
  rcases i with a | q
  · exact zero_le_one
  · exact mul_nonneg hX (nextTo_nonneg _ _)

omit [Fintype ρ] [DecidableEq ρ] in
lemma secondWeight_nonneg (hX : 0 ≤ X) (i : Fin 2 ⊕ ρ) : 0 ≤ secondWeight rung X i := by
  rcases i with a | q
  · exact zero_le_two
  · exact mul_nonneg zero_le_three (mul_nonneg hX (nextTo_nonneg _ _))

omit [Fintype ρ] in
lemma entry_inl (i : Fin 2 ⊕ ρ) (a : Fin 2) : entry rung X i (.inl a) = firstWeight rung X i := by rcases i with b | q <;> rfl

/-- All ways through two pulses. -/
lemma sum_entry (i : Fin 2 ⊕ ρ) (a : Fin 2) : ∑ k, entry rung X i k * entry rung X k (.inl a) = secondWeight rung X i := by
  rw [Fintype.sum_sum_type]
  rcases i with b | q
  · simp [entry, secondWeight]
  · simp [entry, secondWeight]; ring

omit [DecidableEq ρ] in
lemma sum_weights (hX : 0 ≤ X) (hX1 : X ≤ 1) (hr : Function.Injective rung) : ∑ j, astray j * firstWeight rung X j ≤ 2 * X ∧ ∑ j, firstWeight rung X j ≤ 4 ∧
    ∑ j, astray j * secondWeight rung X j ≤ 6 * X ∧ ∑ j, secondWeight rung X j ≤ 10 := by
  have h := sum_nextTo_le hr
  have h2 : X * ∑ q, nextTo rung q ≤ X * 2 := mul_le_mul_of_nonneg_left h hX
  simp only [Fintype.sum_sum_type, astray, firstWeight, secondWeight, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Pi.one_apply, zero_mul, one_mul, Finset.sum_const_zero, zero_add,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine ⟨by linarith, ?_, by linarith, ?_⟩ <;> push_cast <;> linarith

omit [Fintype ρ] in
/-- **The entries of a quiet pulse on a ladder**, for an atom whose Doppler shift is smaller than the recoil frequency. -/
lemma norm_spread_le {energy : Fin 2 ⊕ ρ → Space3 → ℝ} {P : PulseShape} {s₀ : ℝ} {g : Space3 → ℝ} {φ : ℝ} {u : Space3 → Space3} {m m' : ℝ} (hP : Gentle P m m')
    (cE : ∀ i, Continuous (energy i)) (cg : Continuous g) (g0 : ∀ v, 0 ≤ g v) {B : ℝ} (hB : ∀ v, g v ≤ B)
    (cu : Continuous u) {σ₀ σ₁ : ℝ} (h0 : σ₀ ≤ s₀) (h1 : s₀ + P.duration ≤ σ₁) {ν : ℝ} (hν : 0 < ν) {κ : Space3} (h01 : ∀ q, rung q ≠ 0 ∧ rung q ≠ 1)
    (gap : ∀ q, ∀ a : Fin 2, hop φ (rungs rung (.inr q)) (rungs rung (.inl a)) ≠ 0 → ν ≤ |energy (.inr q) κ - energy (.inl a) κ|) (hX : spill P B ν m m' ≤ X) (X0 : 0 ≤ X) {s : ℝ}
    (hs : s ∈ Icc σ₀ σ₁) (i j : Fin 2 ⊕ ρ) :
    ‖(ladder energy rung P s₀ g φ).spread u σ₀ σ₁ (beamMatrix (fun a => energy (.inl a)) P s₀ g0 φ u) s κ i j‖ ≤ entry rung X i j := by
  rcases i with a | q <;> rcases j with b | q'
  · rw [Lasers.spread, Matrix.fromBlocks_apply₁₁, entry]
    rw [beamMatrix, Matrix.of_apply, norm_mul, norm_mul, norm_ph, norm_ph, one_mul, mul_one]
    exact entry_norm_bound_of_unitary ((P.scale (g0 (u κ))).matrix_mem_unitaryGroup _ φ (pulseTime_mem P s₀ s)) a b
  · rw [Lasers.spread, Matrix.fromBlocks_apply₁₂, entry, Matrix.zero_apply, norm_zero]
  · rw [Lasers.spread, Matrix.fromBlocks_apply₂₁, Matrix.of_apply, entry]
    by_cases c2 : rung q = 2
    · refine (norm_stray_le hP cE cg g0 hB cu h0 h1 hν (gap q) b hs).trans (hX.trans ?_)
      simp [nextTo, c2]
    · by_cases c1 : rung q = -1
      · refine (norm_stray_le hP cE cg g0 hB cu h0 h1 hν (gap q) b hs).trans (hX.trans ?_)
        simp [nextTo, c1]
      · rw [stray_eq_zero c2 c1 (h01 q), norm_zero]; exact mul_nonneg X0 (nextTo_nonneg _ _)
  · rw [Lasers.spread, Matrix.fromBlocks_apply₂₂, entry]
    by_cases c : q = q'
    · subst c; simp
    · simp [Matrix.one_apply_ne c, c]

end Weights

end PhyslibColdAtoms.Scattering
