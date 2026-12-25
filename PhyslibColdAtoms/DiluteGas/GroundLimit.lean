/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.DiluteGas.GroundState

/-!
# The energy of a gas in any trap that grows at infinity

## Overview

`TrapLimit` proves that the energy of a dilute gas in a trap is the Gross-Pitaevskii energy, once the state `φ` of
that energy exists. `GroundState` proves that it exists. Here both are joined. For every trap `V` that is
continuously differentiable and grows at infinity, and for every repulsive interaction of finite range,

  `L² E₀(N)/N → min_φ ∫ ((ħ²/2m)|∇φ|² + Vφ² + ½ (g/λ) φ⁴)`, with `g = 4πħ²a/m` and `L = λN`.

Nothing is assumed about the state of the atoms or about `φ`.

## Key results

* `exists_gp_state` : **the Gross-Pitaevskii equation has a positive ground state** in such a trap, and it has the
  lowest energy among all states of finite energy.
* `tendsto_trapGround_lowestGP` : **the energy of the gas**, with no assumption about `φ`.
* `tendsto_trapGround_harmonic` : the same for a harmonic trap with three frequencies.

## What is assumed

The interaction is repulsive and of finite range. The trap is continuously differentiable and grows at infinity.
No rate is given. That the atoms condense is proved in `Condensation`.

## References

* E. H. Lieb, R. Seiringer, J. Yngvason, *Phys. Rev. A* **61**, 043602 (2000).
-/

namespace PhyslibColdAtoms.DiluteGas

open MeasureTheory Finset Function Filter Constants
open ManyAtoms (Pos gradSq partialD gpEnergy oneBody)
open GrossPitaevskii (gpOperator FiniteEnergy IsMinimiser)
open Scattering (ShortRange)
open scoped Topology ENNReal

/-! ## A. The condensate has the lowest energy of all states -/

lemma partialD_cutoff_mul {χ : Pos 3 → ℂ} (hχ : ContDiff ℝ 1 χ) (R : ℝ) (x : Pos 3) (a : Fin 3) :
    partialD a (fun x => (cutoff R x : ℂ) * χ x) x =
      (cutoff R x : ℂ) * partialD a χ x + χ x * partialD a (fun y => (cutoff R y : ℂ)) x := by
  have h1 : HasFDerivAt (fun y => (cutoff R y : ℂ)) (fderiv ℝ (fun y => (cutoff R y : ℂ)) x) x :=
    ((Complex.ofRealCLM.contDiff.comp (contDiff_cutoff R)).differentiable one_ne_zero x).hasFDerivAt
  rw [partialD, (h1.fun_mul (hχ.differentiable one_ne_zero x).hasFDerivAt).fderiv]
  simp [partialD]

/-- The gradient of a wave with a cut-off. -/
lemma gradSq_cutoff_le {χ : Pos 3 → ℂ} (hχ : ContDiff ℝ 1 χ) (R : ℝ) (x : Pos 3) :
    gradSq (fun x => (cutoff R x : ℂ) * χ x) x ≤ 2 * gradSq χ x +
      2 * ‖χ x‖ ^ 2 * gradSq (fun y => (cutoff R y : ℂ)) x := by
  simp only [gradSq]
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [partialD_cutoff_mul hχ]
  have h1 : ‖(cutoff R x : ℂ) * partialD a χ x‖ ^ 2 ≤ ‖partialD a χ x‖ ^ 2 := by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (cutoff_nonneg R x)]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (cutoff_nonneg R x) (cutoff_le_one R x))
  have h2 := pow_le_pow_left₀ (norm_nonneg _)
    (norm_add_le ((cutoff R x : ℂ) * partialD a χ x) (χ x * partialD a (fun y => (cutoff R y : ℂ)) x)) 2
  have h3 := add_sq_le (a := ‖(cutoff R x : ℂ) * partialD a χ x‖)
    (b := ‖χ x * partialD a (fun y => (cutoff R y : ℂ)) x‖)
  have h4 : ‖χ x * partialD a (fun y => (cutoff R y : ℂ)) x‖ ^ 2 =
      ‖χ x‖ ^ 2 * ‖partialD a (fun y => (cutoff R y : ℂ)) x‖ ^ 2 := by rw [norm_mul, mul_pow]
  linarith

lemma continuous_gradSq_wave {χ : Pos 3 → ℂ} (hχ : ContDiff ℝ 1 χ) : Continuous (gradSq χ) :=
  continuous_finsetSum _ fun _ _ => ((hχ.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm.pow 2

/-- The kinetic energy of a wave with a cut-off far out. -/
lemma tendsto_cutoff_kinetic' {χ : Pos 3 → ℂ} (hχ : ContDiff ℝ 1 χ) (hn : Integrable fun x => ‖χ x‖ ^ 2)
    (hk : Integrable (gradSq χ)) :
    Tendsto (fun R => ∫ x, gradSq (fun x => (cutoff R x : ℂ) * χ x) x) atTop (𝓝 (∫ x, gradSq χ x)) := by
  obtain ⟨C, hC0, hC⟩ := exists_gradSq_cutoff_le
  have hc : ∀ R, Continuous (gradSq fun x => (cutoff R x : ℂ) * χ x) := fun R =>
    continuous_gradSq_wave ((Complex.ofRealCLM.contDiff.comp (contDiff_cutoff R)).mul hχ)
  have hb : Integrable fun x => 2 * gradSq χ x + 2 * C * ‖χ x‖ ^ 2 := (hk.const_mul 2).add (hn.const_mul (2 * C))
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun R => (hc R).aestronglyMeasurable) ?_ hb (ae_of_all _ fun x => ?_)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    refine ae_of_all _ fun x => ?_
    have h4 : 0 ≤ gradSq (fun x => (cutoff R x : ℂ) * χ x) x := sum_nonneg fun _ _ => sq_nonneg _
    rw [Real.norm_of_nonneg h4]
    have h5 : gradSq (fun y => (cutoff R y : ℂ)) x ≤ C := (hC R x).trans
      (mul_le_of_le_one_left hC0 (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hR)))
    have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 2 * ‖χ x‖ ^ 2)
    have h7 := gradSq_cutoff_le hχ R x
    linarith
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop ‖x‖, eventually_gt_atTop (0 : ℝ)] with R hR hR0
    have h5 : (fun x => (cutoff R x : ℂ) * χ x) =ᶠ[𝓝 x] χ := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hR] with y hy
      rw [cutoff_eq_one hR0 (le_of_lt hy), Complex.ofReal_one, one_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [partialD, partialD, h5.fderiv_eq]

/-- **The condensate has the lowest energy among all states of finite energy.** -/
theorem IsCondensate.le_energy_of_finite {w : Pos 3 → ℝ} {c ν : ℝ} {φ : Pos 3 → ℝ} (h : IsCondensate w c ν φ)
    (hc0 : 0 ≤ c) {χ : Pos 3 → ℂ} (hχ : ContDiff ℝ 1 χ) (hf : FiniteEnergy w χ) (hn : ∫ x, ‖χ x‖ ^ 2 = 1) :
    ν - c * ∫ x, φ x ^ 4 ≤ (∫ x, gradSq χ x) + (∫ x, w x * ‖χ x‖ ^ 2) + c * ∫ x, ‖χ x‖ ^ 4 := by
  have hnorm : ∀ R x, ‖(cutoff R x : ℂ) * χ x‖ ^ 2 = ‖χ x‖ ^ 2 * cutoff R x ^ 2 := fun R x => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cutoff_nonneg R x)]; ring
  have key : ∀ R > 0, ν * (∫ x, ‖χ x‖ ^ 2 * cutoff R x ^ 2) - c * ∫ x, φ x ^ 4 ≤
      (∫ x, gradSq (fun x => (cutoff R x : ℂ) * χ x) x) + (∫ x, w x * ‖χ x‖ ^ 2 * cutoff R x ^ 2) +
        c * ∫ x, ‖χ x‖ ^ 4 := fun R hR => by
    have hψ : ContDiff ℝ 1 fun x => (cutoff R x : ℂ) * χ x :=
      (Complex.ofRealCLM.contDiff.comp (contDiff_cutoff R)).mul hχ
    have hψc : HasCompactSupport fun x => (cutoff R x : ℂ) * χ x := (compactSupport_cutoff hR).mono fun x hx => by
      simp only [mem_support] at hx ⊢
      exact fun h => hx (by simp [h])
    have h1 := h.oneBody_eq hψ hψc
    simp only [hnorm, ← mul_assoc (w _)] at h1
    have h2 : 0 ≤ ∫ x, φ x ^ 2 * gradSq (fun y => (φ y)⁻¹ • ((cutoff R y : ℂ) * χ y)) x :=
      integral_nonneg fun x => mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
    have i0 := h.integrable_four.add hf.interaction
    have hle : ∀ x, 2 * (φ x ^ 2 * (‖χ x‖ ^ 2 * cutoff R x ^ 2)) ≤ φ x ^ 4 + ‖χ x‖ ^ 4 := fun x => by
      have k1 : cutoff R x ^ 2 ≤ 1 := pow_le_one₀ (cutoff_nonneg R x) (cutoff_le_one R x)
      have k2 : ‖χ x‖ ^ 2 * cutoff R x ^ 2 ≤ ‖χ x‖ ^ 2 := mul_le_of_le_one_right (sq_nonneg _) k1
      have k3 := mul_le_mul_of_nonneg_left k2 (sq_nonneg (φ x))
      nlinarith [sq_nonneg (φ x ^ 2 - ‖χ x‖ ^ 2)]
    have h3 : 2 * ∫ x, φ x ^ 2 * (‖χ x‖ ^ 2 * cutoff R x ^ 2) ≤ (∫ x, φ x ^ 4) + ∫ x, ‖χ x‖ ^ 4 := by
      rw [← integral_const_mul, ← integral_add h.integrable_four hf.interaction]
      exact integral_mono_of_nonneg (ae_of_all _ fun x => by positivity) i0 (ae_of_all _ hle)
    have h4 := mul_le_mul_of_nonneg_left h3 hc0
    linarith
  have t1 := ((tendsto_cutoff hf.number).const_mul ν).sub_const (c * ∫ x, φ x ^ 4)
  have t2 := ((tendsto_cutoff_kinetic' hχ hf.number hf.kinetic).add (tendsto_cutoff hf.potential)).add_const
    (c * ∫ x, ‖χ x‖ ^ 4)
  have h5 := le_of_tendsto_of_tendsto t1 t2 ((eventually_gt_atTop 0).mono key)
  rwa [hn, mul_one] at h5

/-! ## B. The ground state of the Gross-Pitaevskii equation -/

variable {m : ℝ}

/-- The Gross-Pitaevskii energy in units of `ħ²/2m`, with the trap counted from `V₀`. -/
lemma gpEnergy_eq_scaled (hm : 0 < m) (g V₀ : ℝ) {V : Pos 3 → ℝ} {χ : Pos 3 → ℂ} (hf : FiniteEnergy V χ) :
    FiniteEnergy (fun x => (V x - V₀) / (ℏ ^ 2 / (2 * m))) χ ∧ gpEnergy m g V χ = ℏ ^ 2 / (2 * m) *
      ((∫ x, gradSq χ x) + (∫ x, (V x - V₀) / (ℏ ^ 2 / (2 * m)) * ‖χ x‖ ^ 2) +
        g / (2 * (ℏ ^ 2 / (2 * m))) * ∫ x, ‖χ x‖ ^ 4) + V₀ * ∫ x, ‖χ x‖ ^ 2 := by
  have hh : 0 < ℏ ^ 2 / (2 * m) := by have := ℏ_pos; positivity
  have e : ∀ x, (V x - V₀) / (ℏ ^ 2 / (2 * m)) * ‖χ x‖ ^ 2 =
      (ℏ ^ 2 / (2 * m))⁻¹ * (V x * ‖χ x‖ ^ 2 - V₀ * ‖χ x‖ ^ 2) := fun x => by
    rw [div_eq_inv_mul]; ring
  have i1 := hf.potential
  have i2 : Integrable fun x => V₀ * ‖χ x‖ ^ 2 := hf.number.const_mul V₀
  have i3 : Integrable fun x => (ℏ ^ 2 / (2 * m))⁻¹ * (V x * ‖χ x‖ ^ 2 - V₀ * ‖χ x‖ ^ 2) := (i1.sub i2).const_mul _
  refine ⟨⟨hf.number, hf.kinetic, i3.congr (ae_of_all _ fun x => (e x).symm), hf.interaction⟩, ?_⟩
  simp only [e]
  rw [integral_const_mul, integral_sub i1 i2, integral_const_mul, gpEnergy, oneBody]
  generalize ℏ ^ 2 / (2 * m) = κ at hh
  field_simp
  ring

/-- **The Gross-Pitaevskii equation has a positive ground state**: for `g ≥ 0`, in a trap `V` that is continuously
differentiable and grows at infinity. It has two continuous derivatives, goes to zero far away, and has the lowest
energy among all states of finite energy. -/
theorem exists_gp_state (hm : 0 < m) {g : ℝ} (hg : 0 ≤ g) {V : Pos 3 → ℝ} (hV : ContDiff ℝ 1 V)
    (hinf : Tendsto V (cocompact (Pos 3)) atTop) : ∃ (φ : Pos 3 → ℝ) (μ : ℝ), ContDiff ℝ 2 φ ∧ (∀ x, 0 < φ x) ∧
      (∀ x, gpOperator m g V (fun x => (φ x : ℂ)) x = μ • (φ x : ℂ)) ∧ ∫ x, φ x ^ 2 = 1 ∧
      Tendsto φ (cocompact (Pos 3)) (𝓝 0) ∧ (FiniteEnergy V fun x => (φ x : ℂ)) ∧
      IsMinimiser m g V fun x => (φ x : ℂ) := by
  have hh : 0 < ℏ ^ 2 / (2 * m) := by have := ℏ_pos; positivity
  obtain ⟨x₀, hx₀⟩ := hV.continuous.exists_forall_le hinf
  set V₀ := V x₀ with hV₀
  have hc : 0 ≤ g / (2 * (ℏ ^ 2 / (2 * m))) := by positivity
  obtain ⟨φ, ν, h, hk, hp⟩ := exists_condensate (w := fun x => (V x - V₀) / (ℏ ^ 2 / (2 * m)))
    ((hV.sub contDiff_const).div_const _) (fun x => div_nonneg (sub_nonneg.2 (hx₀ x)) hh.le)
    ((tendsto_atTop_add_const_right _ (-V₀) hinf).atTop_div_const hh) hc
  have e2 : ∀ x, ‖(φ x : ℂ)‖ ^ 2 = φ x ^ 2 := fun x => by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have e4 : ∀ x, ‖(φ x : ℂ)‖ ^ 4 = φ x ^ 4 := fun x => by
    rw [show 4 = 2 * 2 from rfl, pow_mul, e2, ← pow_mul]
  have hfin : FiniteEnergy V fun x => (φ x : ℂ) :=
    { number := by simpa only [e2] using h.integrable_sq
      kinetic := hk
      potential := by
        simp only [e2]
        refine ((hp.const_mul (ℏ ^ 2 / (2 * m))).add (h.integrable_sq.const_mul V₀)).congr
          (ae_of_all _ fun x => ?_)
        simp only [Pi.add_apply]
        field_simp
        ring
      interaction := by simpa only [e4] using h.integrable_four }
  refine ⟨φ, ℏ ^ 2 / (2 * m) * ν + V₀, h.smooth, h.pos, fun x => ?_, h.norm, h.decay, hfin, ?_⟩
  · rw [gpOperator, lap_ofReal h.smooth]
    simp only [Complex.real_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h1 := h.eqn x
    have h2 : -(ℏ ^ 2 / (2 * m) * lapR φ x) + V x * φ x + g * φ x ^ 2 * φ x =
        (ℏ ^ 2 / (2 * m) * ν + V₀) * φ x := by
      generalize ℏ ^ 2 / (2 * m) = κ at hh h1
      field_simp at h1
      linear_combination h1
    exact_mod_cast h2
  · intro χ hχ hχf hn
    simp only [e2, h.norm] at hn
    obtain ⟨f1, g1⟩ := gpEnergy_eq_scaled hm g V₀ hχf
    obtain ⟨-, g2⟩ := gpEnergy_eq_scaled hm g V₀ hfin
    rw [g1, g2, hn]
    simp only [e2, e4, h.norm]
    rw [h.energy_eq hk hp]
    have h1 := mul_le_mul_of_nonneg_left (h.le_energy_of_finite hc hχ f1 hn) hh.le
    linarith

/-- The Gross-Pitaevskii energies of one atom in the trap `V`. -/
def gpEnergies (m g : ℝ) (V : Pos 3 → ℝ) : Set ℝ :=
  {E | ∃ χ : Pos 3 → ℂ, ContDiff ℝ 1 χ ∧ FiniteEnergy V χ ∧ ∫ x, ‖χ x‖ ^ 2 = 1 ∧ gpEnergy m g V χ = E}

/-- **The lowest Gross-Pitaevskii energy** of one atom in the trap `V`, as an infimum. -/
noncomputable def lowestGP (m g : ℝ) (V : Pos 3 → ℝ) : ℝ := sInf (gpEnergies m g V)

/-- The ground state has the lowest Gross-Pitaevskii energy. -/
lemma lowestGP_eq {g : ℝ} {V : Pos 3 → ℝ} {φ : Pos 3 → ℂ} (hφ : ContDiff ℝ 1 φ) (hf : FiniteEnergy V φ)
    (hn : ∫ x, ‖φ x‖ ^ 2 = 1) (h : IsMinimiser m g V φ) : lowestGP m g V = gpEnergy m g V φ := by
  have hmem : gpEnergy m g V φ ∈ gpEnergies m g V := ⟨φ, hφ, hf, hn, rfl⟩
  have hle : ∀ E ∈ gpEnergies m g V, gpEnergy m g V φ ≤ E := by
    rintro _ ⟨χ, h1, h2, h3, rfl⟩
    exact h χ h1 h2 (h3.trans hn.symm)
  exact le_antisymm (csInf_le ⟨_, hle⟩ hmem) (le_csInf ⟨_, hmem⟩ hle)

/-! ## C. The gas -/

variable {S : ShortRange}

/-- **The energy of a dilute gas in a trap is the lowest Gross-Pitaevskii energy, with `g = 4πħ²a/m`.**

`N` bosons with a repulsive interaction of finite range, of any strength, are in the trap `V` made larger by the
factor `L = λN`. The trap is continuously differentiable and grows at infinity. Then the lowest energy per atom,
times `L²`, tends to the lowest Gross-Pitaevskii energy with the coupling `Ng/L = g/λ`. Nothing is assumed about
the state of the atoms. -/
theorem tendsto_trapGround_lowestGP (hm : 0 < m) (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r) {lam : ℝ} (hlam : 0 < lam)
    {V : Pos 3 → ℝ} (hV : ContDiff ℝ 1 V) (hinf : Tendsto V (cocompact (Pos 3)) atTop) :
    Tendsto (fun N : ℕ => (lam * N) ^ 2 * trapGround m S (stretch V (lam * N)) N / N) atTop
      (𝓝 (lowestGP m (pairCoupling m S / lam) V)) := by
  have ha : 0 ≤ pairCoupling m S / lam := by
    have := scatteringLength_nonneg S hU
    have := ℏ_pos
    rw [pairCoupling]
    positivity
  obtain ⟨φ, μ, h1, h2, h3, h4, h5, h6, h7⟩ := exists_gp_state hm ha hV hinf
  have h8 : ∫ x, ‖(φ x : ℂ)‖ ^ 2 = 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using h4
  rw [lowestGP_eq (Complex.ofRealCLM.contDiff.comp (h1.of_le (by norm_num))) h6 h8 h7]
  exact tendsto_trapGround hm hU hlam hV.continuous h1 h2 h3 h4 h5 h6

/-! ## D. A harmonic trap -/

/-- A harmonic trap with the frequencies `ω a` along the three axes. -/
noncomputable def harmonicTrap (m : ℝ) (ω : Fin 3 → ℝ) (x : Pos 3) : ℝ := ∑ a, m / 2 * ω a ^ 2 * x a ^ 2

lemma contDiff_harmonicTrap (m : ℝ) (ω : Fin 3 → ℝ) : ContDiff ℝ 1 (harmonicTrap m ω) :=
  ContDiff.sum fun a _ => contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) a).pow 2)

lemma tendsto_harmonicTrap (hm : 0 < m) {ω : Fin 3 → ℝ} (hω : ∀ a, 0 < ω a) :
    Tendsto (harmonicTrap m ω) (cocompact (Pos 3)) atTop := by
  obtain ⟨b, hb⟩ := Finite.exists_min ω
  have hk : 0 < m / 2 * ω b ^ 2 := by have := hω b; positivity
  have h1 : Tendsto (fun x : Pos 3 => m / 2 * ω b ^ 2 * ‖x‖ ^ 2) (cocompact (Pos 3)) atTop :=
    ((tendsto_pow_atTop two_ne_zero).comp (tendsto_norm_cocompact_atTop (E := Pos 3))).const_mul_atTop hk
  refine tendsto_atTop_mono (fun x => ?_) h1
  refine (mul_le_mul_of_nonneg_left (norm_sq_le_sqDist x) hk.le).trans ?_
  rw [sqDist, harmonicTrap, mul_sum]
  refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (sq_nonneg _)
  exact pow_le_pow_left₀ (hω b).le (hb a) 2

/-- **The energy of a dilute gas in a harmonic trap** of any three frequencies. -/
theorem tendsto_trapGround_harmonic (hm : 0 < m) (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r) {lam : ℝ} (hlam : 0 < lam)
    {ω : Fin 3 → ℝ} (hω : ∀ a, 0 < ω a) :
    Tendsto (fun N : ℕ => (lam * N) ^ 2 * trapGround m S (stretch (harmonicTrap m ω) (lam * N)) N / N) atTop
      (𝓝 (lowestGP m (pairCoupling m S / lam) (harmonicTrap m ω))) :=
  tendsto_trapGround_lowestGP hm hU hlam (contDiff_harmonicTrap m ω) (tendsto_harmonicTrap hm hω)

end PhyslibColdAtoms.DiluteGas
