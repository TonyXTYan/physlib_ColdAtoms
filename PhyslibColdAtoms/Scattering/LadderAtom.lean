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
* `spread_quiet` : what a quiet pulse does to an atom at one momentum.
* `weighs_astray`, `weighs_all` : **how many atoms are astray after one pulse and after two**, and how many there are in all.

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

/-- **The kinetic energy of one atom over `ħ`**, `ακ²`, up to a shift of the momentum and a constant. -/
def Kinetic₁ (α : ℝ) (E : Space3 → ℝ) : Prop := ∃ (b : Space3) (c : ℝ), ∀ κ, E κ = α * ‖κ‖ ^ 2 + ⟪b, κ⟫_ℝ + c

lemma kinetic₁_shift (α : ℝ) (q : Space3) (d : ℝ) : Kinetic₁ α fun κ => α * ‖κ + q‖ ^ 2 + d := ⟨(2 * α) • q, α * ‖q‖ ^ 2 + d, fun κ => by
  simp only [norm_add_sq_real, real_inner_smul_left]; rw [real_inner_comm]; ring⟩

omit [Fintype ρ] in
/-- All rungs have the kinetic energy of the same atom. -/
lemma kinetic₁_rungEnergy (i : Fin 2 ⊕ ρ) : Kinetic₁ A.c (A.rungEnergy rung i) := by
  obtain ⟨b, c, h⟩ := kinetic₁_shift A.c (A.rungSite rung i) (-(rungs rung i * A.freq))
  exact ⟨b, c, fun κ => by rw [← h, rungEnergy, sub_eq_add_neg]⟩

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

omit [Fintype ρ] [DecidableEq ρ] in
/-- The columns of a unitary matrix have the length one. -/
lemma sum_norm_sq_column {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (b : ι) : ∑ a, ‖U a b‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.1 hU) b) b
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  have e : ∀ a, star U b a * U a b = ((‖U a b‖ ^ 2 : ℝ) : ℂ) := fun a => by
    rw [Matrix.star_apply, mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [e] at h
  exact_mod_cast h

/-- **What a quiet pulse does to one atom at one momentum**: a lossless beam splitter for the two states, at most the amplitude `X` for each of the two rungs next to them, and nothing for the atoms that are
already astray. -/
structure QuietMatrix (rung : ρ → ℤ) (X : ℝ) (U : Matrix (Fin 2 ⊕ ρ) (Fin 2 ⊕ ρ) ℂ) : Prop where
  two : ∀ b, ∑ a, ‖U (.inl a) (.inl b)‖ ^ 2 ≤ 1
  stray : ∀ q b, ‖U (.inr q) (.inl b)‖ ≤ X * nextTo rung q
  back : ∀ a q, U (.inl a) (.inr q) = 0
  stay : ∀ q q', U (.inr q) (.inr q') = if q = q' then 1 else 0

omit [Fintype ρ] [DecidableEq ρ] in
lemma nextTo_sq (rung : ρ → ℤ) (q : ρ) : nextTo rung q ^ 2 = nextTo rung q := by
  unfold nextTo
  by_cases h : rung q = 2
  · simp [h]
  · by_cases h' : rung q = -1 <;> simp [h, h']

/-- **Weights that a quiet pulse keeps in bounds.** `χ` weighs the states after the pulse, and `w` is what this makes of an atom in each state before it. From one of the two states that is `α` after one pulse
and at most `β` after two. -/
structure Weighs (rung : ρ → ℤ) (X : ℝ) (χ w : Fin 2 ⊕ ρ → ℝ) (α β : ℝ) : Prop where
  weight_nonneg : ∀ j, 0 ≤ χ j
  nonneg : ∀ j, 0 ≤ w j
  one : ∀ {U}, QuietMatrix rung X U → ∀ b, ∑ j, χ j ^ 2 * ‖U j b‖ ^ 2 ≤ w b ^ 2
  start : ∀ b, w (.inl b) = α
  two : ∀ {U}, QuietMatrix rung X U → ∀ b, ∑ k, ‖U k (.inl b)‖ * w k ≤ β

omit [DecidableEq ρ] in
lemma sum_stray_sq_le (hr : Function.Injective rung) {y : ρ → ℝ} (y0 : ∀ q, 0 ≤ y q) (h : ∀ q, y q ≤ X * nextTo rung q) : ∑ q, y q ^ 2 ≤ 2 * X ^ 2 := by
  calc _ ≤ ∑ q, X ^ 2 * nextTo rung q := Finset.sum_le_sum fun q _ => (pow_le_pow_left₀ (y0 q) (h q) 2).trans_eq (by rw [mul_pow, nextTo_sq])
    _ ≤ _ := by rw [← Finset.mul_sum, mul_comm]; exact mul_le_mul_of_nonneg_right (sum_nextTo_le hr) (sq_nonneg X)

lemma sum_two_le {y : Fin 2 → ℝ} (h : ∑ a, y a ^ 2 ≤ 1) : ∑ a, y a ≤ Real.sqrt 2 := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [Fin.sum_univ_two] at h ⊢
  linarith [sq_nonneg (y 0 - y 1), sub_sq (y 0) (y 1), add_sq (y 0) (y 1)]

/-- **The atoms that are astray**: at most `√2 X` after one pulse, and at most `4X` after two. -/
lemma weighs_astray (hr : Function.Injective rung) (X0 : 0 ≤ X) : Weighs rung X astray (Sum.elim (fun _ => Real.sqrt 2 * X) fun _ => 1) (Real.sqrt 2 * X) (4 * X) := by
  have r2 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  refine ⟨fun j => (astray_mem j).1, fun j => ?_, fun {U} hU b => ?_, fun b => rfl, fun {U} hU b => ?_⟩
  · rcases j with j | j
    · exact mul_nonneg (Real.sqrt_nonneg _) X0
    · exact zero_le_one
  · simp only [Fintype.sum_sum_type, astray, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Pi.one_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, Finset.sum_const_zero, zero_add,
      one_pow, one_mul]
    rcases b with b | q'
    · refine (sum_stray_sq_le hr (fun _ => norm_nonneg _) fun q => hU.stray q b).trans_eq ?_
      rw [Sum.elim_inl, mul_pow, sq (Real.sqrt 2), r2]
    · simp [hU.stay, apply_ite norm]
  · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_one, ← Finset.sum_mul]
    have h1 := sum_two_le (hU.two b)
    have h2 : ∑ q, ‖U (.inr q) (.inl b)‖ ≤ X * 2 := (Finset.sum_le_sum fun q _ => hU.stray q b).trans (by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (sum_nextTo_le hr) X0)
    have h3 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ Real.sqrt 2 * X from mul_nonneg (Real.sqrt_nonneg _) X0)
    have h4 : Real.sqrt 2 * (Real.sqrt 2 * X) = 2 * X := by rw [← mul_assoc, r2]
    linarith

/-- **All atoms**: at most `√(1 + 2X²)` after one pulse. Quiet lasers don't keep the number of atoms, because they feed the wrong rungs and take nothing from the two states. -/
lemma weighs_all (hr : Function.Injective rung) (X0 : 0 ≤ X) :
    Weighs rung X 1 (Sum.elim (fun _ => Real.sqrt (1 + 2 * X ^ 2)) fun _ => 1) (Real.sqrt (1 + 2 * X ^ 2)) (Real.sqrt 2 * Real.sqrt (1 + 2 * X ^ 2) + 2 * X) := by
  refine ⟨fun j => zero_le_one, fun j => ?_, fun {U} hU b => ?_, fun b => rfl, fun {U} hU b => ?_⟩
  · rcases j with j | j
    · exact Real.sqrt_nonneg _
    · exact zero_le_one
  · simp only [Fintype.sum_sum_type, Pi.one_apply, one_pow, one_mul]
    rcases b with b | q'
    · rw [Sum.elim_inl, Real.sq_sqrt (by positivity)]
      exact add_le_add (hU.two b) (sum_stray_sq_le hr (fun _ => norm_nonneg _) fun q => hU.stray q b)
    · simp [hU.stay, hU.back, apply_ite norm]
  · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_one, ← Finset.sum_mul]
    have h2 : ∑ q, ‖U (.inr q) (.inl b)‖ ≤ X * 2 := (Finset.sum_le_sum fun q _ => hU.stray q b).trans (by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (sum_nextTo_le hr) X0)
    have h3 := mul_le_mul_of_nonneg_right (sum_two_le (hU.two b)) (Real.sqrt_nonneg (1 + 2 * X ^ 2))
    linarith

omit [Fintype ρ] in
/-- **A quiet pulse on a ladder**, for an atom whose Doppler shift is smaller than the recoil frequency. -/
lemma spread_quiet {energy : Fin 2 ⊕ ρ → Space3 → ℝ} {P : PulseShape} {s₀ : ℝ} {g : Space3 → ℝ} {φ : ℝ} {u : Space3 → Space3} {m m' : ℝ} (hP : Gentle P m m')
    (cE : ∀ i, Continuous (energy i)) (cg : Continuous g) (g0 : ∀ v, 0 ≤ g v) {B : ℝ} (hB : ∀ v, g v ≤ B)
    (cu : Continuous u) {σ₀ σ₁ : ℝ} (h0 : σ₀ ≤ s₀) (h1 : s₀ + P.duration ≤ σ₁) {ν : ℝ} (hν : 0 < ν) {κ : Space3} (h01 : ∀ q, rung q ≠ 0 ∧ rung q ≠ 1)
    (gap : ∀ q, ∀ a : Fin 2, hop φ (rungs rung (.inr q)) (rungs rung (.inl a)) ≠ 0 → ν ≤ |energy (.inr q) κ - energy (.inl a) κ|) (hX : spill P B ν m m' ≤ X) (X0 : 0 ≤ X) {s : ℝ}
    (hs : s ∈ Icc σ₀ σ₁) : QuietMatrix rung X ((ladder energy rung P s₀ g φ).spread u σ₀ σ₁ (beamMatrix (fun a => energy (.inl a)) P s₀ g0 φ u) s κ) := by
  refine ⟨fun b => le_of_eq ?_, fun q b => ?_, fun a q => ?_, fun q q' => ?_⟩
  · simp only [Lasers.spread, Matrix.fromBlocks_apply₁₁, beamMatrix, Matrix.of_apply, norm_mul, norm_ph, one_mul, mul_one]
    exact sum_norm_sq_column ((P.scale (g0 (u κ))).matrix_mem_unitaryGroup _ φ (pulseTime_mem P s₀ s)) b
  · rw [Lasers.spread, Matrix.fromBlocks_apply₂₁, Matrix.of_apply]
    by_cases c2 : rung q = 2
    · refine (norm_stray_le hP cE cg g0 hB cu h0 h1 hν (gap q) b hs).trans (hX.trans ?_)
      simp [nextTo, c2]
    · by_cases c1 : rung q = -1
      · refine (norm_stray_le hP cE cg g0 hB cu h0 h1 hν (gap q) b hs).trans (hX.trans ?_)
        simp [nextTo, c1]
      · rw [stray_eq_zero c2 c1 (h01 q), norm_zero]; exact mul_nonneg X0 (nextTo_nonneg _ _)
  · rw [Lasers.spread, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
  · rw [Lasers.spread, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]

end Weights

end PhyslibColdAtoms.Scattering
