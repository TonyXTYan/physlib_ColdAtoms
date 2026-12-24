/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PhyslibColdAtoms.Scattering.ReducedMass
import PhyslibQuantumMechanics.Nonlocality.BellPulses

/-!
# The entangled pair that a collision makes

## Overview

Two different atoms start with one relative momentum `ħκ₀` and interact through a contact term
`g δ(x₁ - x₂)` in a box of volume `Ω`. The total momentum is conserved, so the state is
`∑ c_κ(t) |P₁ + κ⟩|P₂ - κ⟩` with one amplitude for each relative momentum. The contact term couples
every relative momentum to every other with the same strength `G = g/Ω`:

`iħ ċ_κ = ε_κ c_κ + G ∑_κ' c_κ'`, with `ε_κ = ħ²κ²/2m_r`.

Here the relative momenta are any finite set of modes, so there is a largest momentum.

## Key results

* `IsCollidingPair.eq_of_energy_eq` : **all scattered pairs of the same energy have the same
  amplitude and the same phase**, at every time and to all orders in the interaction.
* `IsCollidingPair.sum_normSq` : the probabilities add up to one.
* `IsCollidingPair.first_order` : to first order `c_κ = -(iG/ħ)∫₀ᵗ e^{i(ε_κ-ε₀)s/ħ}ds`, with an
  error of at most `(|G|nt/ħ)²/2` for `n` modes; `IsCollidingPair.norm_firstOrder_le` : without
  energy conservation this stays small, `norm_on_shell_sub_le` : with it, it grows like `t`.
* `IsCollidingPair.bell`, `bell_of_norm_eq`, `chsh` : **two pairs of opposite directions on the halo
  are a Bell state**: a `π/2` Bragg pulse on each atom gives the correlation `-cos(φ_A + φ_B)` and
  the CHSH value `2√2`.
* `reducedState_eq`, `purity_eq_inv_card` : one atom alone is a mixture of its momenta, with purity
  `1/n` when `n` directions are equally likely.

## Hypotheses

Contact interaction with finitely many modes, one sharp total momentum and one sharp initial
relative momentum, one pair per trial, ideal pulses, and only trials with both atoms in the chosen
modes are counted.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open scoped ComplexConjugate Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## A. The amplitudes -/

/-- The amplitudes `c i` of a pair with energies `ε i` of the relative motion, coupled by a contact
term of strength `G` between any two modes, that starts in the mode `i₀`. -/
structure IsCollidingPair (ħ G : ℝ) (ε : ι → ℝ) (i₀ : ι) (c : ι → ℝ → ℂ) : Prop where
  hasDerivAt : ∀ i t, HasDerivAt (c i)
    (-(Complex.I / ħ) * (ε i * c i t + G * ∑ j, c j t)) t
  start : ∀ i, c i 0 = if i = i₀ then 1 else 0

namespace IsCollidingPair

variable {ħ G : ℝ} {ε : ι → ℝ} {i₀ : ι} {c : ι → ℝ → ℂ}

/-- The phase `e^{iεt/ħ}` of free motion, taken out of the amplitudes. -/
noncomputable def turnBack (ħ e t : ℝ) : ℂ := Complex.exp (((e / ħ * t : ℝ) : ℂ) * Complex.I)

lemma norm_turnBack (ħ e t : ℝ) : ‖turnBack ħ e t‖ = 1 := by
  rw [turnBack, Complex.norm_exp_ofReal_mul_I]

@[simp] lemma turnBack_zero (ħ e : ℝ) : turnBack ħ e 0 = 1 := by simp [turnBack]

lemma turnBack_mul (ħ e e' t : ℝ) : turnBack ħ e t * turnBack ħ e' t = turnBack ħ (e + e') t := by
  rw [turnBack, turnBack, turnBack, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma hasDerivAt_turnBack (ħ e t : ℝ) :
    HasDerivAt (turnBack ħ e) (turnBack ħ e t * (Complex.I / ħ * e)) t := by
  have h1 : HasDerivAt (fun t : ℝ => ((e / ħ * t : ℝ) : ℂ)) ((e / ħ * 1 : ℝ) : ℂ) t :=
    ((hasDerivAt_id t).const_mul (e / ħ)).ofReal_comp
  refine (h1.mul_const Complex.I).cexp.congr_deriv ?_
  rw [turnBack]
  push_cast
  ring

lemma continuous_turnBack (ħ e : ℝ) : Continuous (turnBack ħ e) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_turnBack ħ e t).continuousAt

/-- Without the free phase only the interaction changes the amplitudes. -/
lemma hasDerivAt_free (h : IsCollidingPair ħ G ε i₀ c) (i : ι) (t : ℝ) :
    HasDerivAt (fun t => turnBack ħ (ε i) t * c i t)
      (-(Complex.I / ħ) * G * (turnBack ħ (ε i) t * ∑ j, c j t)) t := by
  refine ((hasDerivAt_turnBack ħ (ε i) t).mul (h.hasDerivAt i t)).congr_deriv ?_
  ring

lemma continuous (h : IsCollidingPair ħ G ε i₀ c) (i : ι) : Continuous (c i) :=
  continuous_iff_continuousAt.2 fun t => (h.hasDerivAt i t).continuousAt

/-- **Scattered pairs of the same energy have the same amplitude**, phase included, at every time
and to all orders in the interaction. So the collision fills the halo coherently: the state is one
superposition of all directions. -/
theorem eq_of_energy_eq (h : IsCollidingPair ħ G ε i₀ c) {i j : ι} (hi : i ≠ i₀) (hj : j ≠ i₀)
    (he : ε i = ε j) (t : ℝ) : c i t = c j t := by
  set F : ℝ → ℂ := fun t => turnBack ħ (ε i) t * c i t - turnBack ħ (ε j) t * c j t with hF
  have dF : ∀ t, HasDerivAt F 0 t := fun t =>
    ((h.hasDerivAt_free i t).sub (h.hasDerivAt_free j t)).congr_deriv (by rw [he]; ring)
  have h1 : F t = F 0 :=
    is_const_of_deriv_eq_zero (fun t => (dF t).differentiableAt) (fun t => (dF t).deriv) t 0
  have h0 : F 0 = 0 := by simp [hF, h.start, hi, hj]
  rw [h0, hF] at h1
  simp only [he, ← mul_sub] at h1
  have hne : turnBack ħ (ε j) t ≠ 0 := fun h0 => by
    have := norm_turnBack ħ (ε j) t
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hne)

/-- **The probabilities add up to one** at every time. -/
theorem sum_normSq (h : IsCollidingPair ħ G ε i₀ c) (t : ℝ) : ∑ i, ‖c i t‖ ^ 2 = 1 := by
  set N : ℝ → ℝ := fun t => ∑ i, ‖c i t‖ ^ 2 with hN
  have dN : ∀ t, HasDerivAt N 0 t := fun t => by
    have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (h.hasDerivAt i t).norm_sq
    refine h1.congr_deriv ?_
    set s := ∑ j, c j t with hs
    have h2 : ∀ i, 2 * inner ℝ (c i t) (-(Complex.I / ħ) * (ε i * c i t + G * s)) =
        2 * (G / ħ) * (conj (c i t) * s).im := fun i => by
      have h3 : conj (c i t) * c i t = ((Complex.normSq (c i t) : ℝ) : ℂ) :=
        (Complex.normSq_eq_conj_mul_self).symm
      have h4 : conj (c i t) * (-(Complex.I / ħ) * (ε i * c i t + G * s)) =
          ((-(ε i / ħ * Complex.normSq (c i t)) : ℝ) : ℂ) * Complex.I +
            ((G / ħ : ℝ) : ℂ) * (-Complex.I * (conj (c i t) * s)) := by
        push_cast
        rw [← h3]
        ring
      rw [Complex.inner, mul_comm _ (conj (c i t)), h4]
      simp
      ring
    rw [Finset.sum_congr rfl fun i _ => h2 i, ← Finset.mul_sum, ← Complex.im_sum, ← Finset.sum_mul,
      ← map_sum, ← hs, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_im, mul_zero]
  have h1 : N t = N 0 :=
    is_const_of_deriv_eq_zero (fun t => (dN t).differentiableAt) (fun t => (dN t).deriv) t 0
  change N t = 1
  rw [h1, hN]
  simp [h.start, apply_ite, Finset.sum_ite_eq']

lemma norm_le_one (h : IsCollidingPair ħ G ε i₀ c) (i : ι) (t : ℝ) : ‖c i t‖ ≤ 1 := by
  have h1 : ‖c i t‖ ^ 2 ≤ 1 := by
    rw [← h.sum_normSq t]
    exact Finset.single_le_sum (f := fun i => ‖c i t‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 h1

/-! ## B. First order -/

/-- The amplitude to first order, without the phase of free motion:
`-(iG/ħ)∫₀ᵗ e^{i(ε_i - ε₀)s/ħ}ds`. -/
noncomputable def firstOrder (ħ G : ℝ) (ε : ι → ℝ) (i₀ i : ι) (t : ℝ) : ℂ :=
  -(Complex.I / ħ) * G * ∫ s in (0 : ℝ)..t, turnBack ħ (ε i - ε i₀) s

lemma norm_coupling (hħ : 0 < ħ) (G : ℝ) : ‖(-(Complex.I / ħ) * G : ℂ)‖ = |G| / ħ := by
  rw [norm_mul, norm_neg, norm_div, Complex.norm_I, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hħ.le, Real.norm_eq_abs]
  ring

/-- **First-order perturbation theory with its error.** For `n` modes the amplitudes are those of
first order up to `(|G|nt/ħ)²/2`. -/
theorem first_order (h : IsCollidingPair ħ G ε i₀ c) (hħ : 0 < ħ) (i : ι) {t : ℝ} (ht : 0 ≤ t) :
    ‖turnBack ħ (ε i) t * c i t - (if i = i₀ then 1 else 0) - firstOrder ħ G ε i₀ i t‖ ≤
      (|G| * Fintype.card ι * t / ħ) ^ 2 / 2 := by
  set n : ℝ := ((Fintype.card ι : ℕ) : ℝ) with hn
  set K := |G| / ħ with hK
  have hK0 : 0 ≤ K := by positivity
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have cS : Continuous fun s => ∑ j, c j s := continuous_finsetSum _ fun j _ => h.continuous j
  have cT := fun e => continuous_turnBack ħ e
  -- change of an amplitude as an integral
  have hint : ∀ j s, turnBack ħ (ε j) s * c j s - (if j = i₀ then 1 else 0) =
      ∫ x in (0 : ℝ)..s, -(Complex.I / ħ) * G * (turnBack ħ (ε j) x * ∑ l, c l x) := fun j s => by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h.hasDerivAt_free j x)
      ((continuous_const.mul ((cT _).mul cS)).intervalIntegrable _ _)]
    simp [h.start]
  have hSn : ∀ s, ‖∑ l, c l s‖ ≤ n := fun s => by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun l _ => h.norm_le_one l s).trans ?_)
    simp [hn]
  -- zeroth order
  have h1 : ∀ j s, 0 ≤ s → ‖turnBack ħ (ε j) s * c j s - (if j = i₀ then 1 else 0)‖ ≤ K * n * s :=
    fun j s hs => by
      rw [hint]
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s) (C := K * n)
        (f := fun x => -(Complex.I / ħ) * G * (turnBack ħ (ε j) x * ∑ l, c l x)) fun x _ => by
          rw [norm_mul, norm_coupling hħ, norm_mul, norm_turnBack, one_mul]
          exact mul_le_mul_of_nonneg_left (hSn x) hK0
      rwa [sub_zero, abs_of_nonneg hs] at this
  -- so the sum of the amplitudes is that of the initial mode, up to first order
  have h2 : ∀ s, 0 ≤ s → ‖∑ l, c l s - turnBack ħ (-ε i₀) s‖ ≤ K * n ^ 2 * s := fun s hs => by
    have e : ∑ l, c l s - turnBack ħ (-ε i₀) s =
        ∑ l, turnBack ħ (-ε l) s * (turnBack ħ (ε l) s * c l s - (if l = i₀ then 1 else 0)) := by
      have e1 : ∀ l, turnBack ħ (-ε l) s *
          (turnBack ħ (ε l) s * c l s - (if l = i₀ then 1 else 0)) =
          c l s - (if l = i₀ then turnBack ħ (-ε i₀) s else 0) := fun l => by
        have e2 : turnBack ħ (-ε l) s * turnBack ħ (ε l) s = 1 := by
          rw [turnBack_mul, neg_add_cancel]; simp [turnBack]
        rw [mul_sub, ← mul_assoc, e2, one_mul]
        split_ifs with hl
        · rw [hl, mul_one]
        · rw [mul_zero]
      simp only [e1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [e]
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _l : ι, K * n * s := Finset.sum_le_sum fun l _ => by
          rw [norm_mul, norm_turnBack, one_mul]; exact h1 l s hs
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h3 : turnBack ħ (ε i) t * c i t - (if i = i₀ then 1 else 0) - firstOrder ħ G ε i₀ i t =
      ∫ s in (0 : ℝ)..t, -(Complex.I / ħ) * G *
        (turnBack ħ (ε i) s * (∑ l, c l s - turnBack ħ (-ε i₀) s)) := by
    have i1 : IntervalIntegrable (fun x => -(Complex.I / ħ) * G *
        (turnBack ħ (ε i) x * ∑ l, c l x)) volume 0 t :=
      (continuous_const.mul ((cT _).mul cS)).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun x => -(Complex.I / ħ) * G *
        turnBack ħ (ε i - ε i₀) x) volume 0 t :=
      (continuous_const.mul (cT _)).intervalIntegrable _ _
    rw [hint, firstOrder, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub i1 i2]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [sub_eq_add_neg (ε i), ← turnBack_mul]
    ring
  rw [h3]
  have h4 : ‖∫ s in (0 : ℝ)..t, -(Complex.I / ħ) * G *
      (turnBack ħ (ε i) s * (∑ l, c l s - turnBack ħ (-ε i₀) s))‖ ≤
      ∫ s in (0 : ℝ)..t, K ^ 2 * n ^ 2 * s := by
    refine intervalIntegral.norm_integral_le_of_norm_le ht (ae_of_all _ fun s hs => ?_)
      ((by fun_prop : Continuous fun s : ℝ => K ^ 2 * n ^ 2 * s).intervalIntegrable _ _)
    rw [norm_mul, norm_coupling hħ, norm_mul, norm_turnBack, one_mul]
    calc K * _ ≤ K * (K * n ^ 2 * s) := mul_le_mul_of_nonneg_left (h2 s hs.1.le) hK0
      _ = _ := by ring
  refine h4.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const_mul, integral_id, hK]
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- With energy conservation the first-order amplitude is `-iGt/ħ`. -/
theorem firstOrder_on_shell (ħ G : ℝ) {ε : ι → ℝ} {i₀ i : ι} (he : ε i = ε i₀) (t : ℝ) :
    firstOrder ħ G ε i₀ i t = -(Complex.I / ħ) * G * t := by
  rw [firstOrder, he, sub_self]
  simp [turnBack]

omit [Fintype ι] [DecidableEq ι] in
/-- Without energy conservation it stays below `2|G|/|ε_i - ε₀|` at all times. -/
theorem norm_firstOrder_le (hħ : 0 < ħ) (G : ℝ) {ε : ι → ℝ} {i₀ i : ι} (he : ε i ≠ ε i₀) (t : ℝ) :
    ‖firstOrder ħ G ε i₀ i t‖ ≤ 2 * |G| / |ε i - ε i₀| := by
  set ω := ε i - ε i₀ with hω
  have hω0 : ω ≠ 0 := sub_ne_zero.2 he
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ.ne'
  have hω' : (ω : ℂ) ≠ 0 := by exact_mod_cast hω0
  have hd : ∀ s, HasDerivAt (fun s => (Complex.I / ħ * ω)⁻¹ * turnBack ħ ω s) (turnBack ħ ω s) s :=
    fun s => ((hasDerivAt_turnBack ħ ω s).const_mul _).congr_deriv (by
      field_simp [Complex.I_ne_zero])
  rw [firstOrder, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    ((continuous_turnBack ħ ω).intervalIntegrable _ _), norm_mul, norm_coupling hħ, ← mul_sub,
    norm_mul, norm_inv, norm_mul, norm_div, Complex.norm_I, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hħ.le, Real.norm_eq_abs]
  have h1 : ‖turnBack ħ ω t - turnBack ħ ω 0‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_turnBack, norm_turnBack]; norm_num
  have hω1 : 0 < |ω| := abs_pos.2 hω0
  calc |G| / ħ * ((1 / ħ * |ω|)⁻¹ * ‖turnBack ħ ω t - turnBack ħ ω 0‖)
      ≤ |G| / ħ * ((1 / ħ * |ω|)⁻¹ * 2) := by gcongr
    _ = _ := by field_simp

/-- On the halo the amplitude grows like `|G|t/ħ`, up to the second-order error. -/
theorem norm_on_shell_sub_le (h : IsCollidingPair ħ G ε i₀ c) (hħ : 0 < ħ) {i : ι} (hi : i ≠ i₀)
    (he : ε i = ε i₀) {t : ℝ} (ht : 0 ≤ t) :
    |‖c i t‖ - |G| * t / ħ| ≤ (|G| * Fintype.card ι * t / ħ) ^ 2 / 2 := by
  have h1 := h.first_order hħ i ht
  rw [ite_eq_right hi, sub_zero, firstOrder_on_shell ħ G he] at h1
  have h2 := (abs_norm_sub_norm_le _ _).trans h1
  rw [norm_mul, norm_turnBack, one_mul, norm_mul, norm_coupling hħ, Complex.norm_real,
    Real.norm_of_nonneg ht] at h2
  rwa [div_mul_eq_mul_div] at h2

/-- So at early times pairs do scatter onto the halo. -/
theorem ne_zero_on_shell (h : IsCollidingPair ħ G ε i₀ c) (hħ : 0 < ħ) (hG : G ≠ 0) {i : ι}
    (hi : i ≠ i₀) (he : ε i = ε i₀) {t : ℝ} (ht : 0 < t)
    (ht' : |G| * Fintype.card ι ^ 2 * t / ħ < 2) : c i t ≠ 0 := by
  intro h0
  have h1 := h.norm_on_shell_sub_le hħ hi he ht.le
  have hG' : 0 < |G| := abs_pos.2 hG
  have h3 : 0 < |G| * t / ħ := by positivity
  rw [h0, norm_zero, zero_sub, abs_neg, abs_of_pos h3] at h1
  have h2 : (|G| * Fintype.card ι * t / ħ) ^ 2 / 2 =
      |G| * t / ħ * (|G| * Fintype.card ι ^ 2 * t / ħ / 2) := by ring
  rw [h2] at h1
  nlinarith

end IsCollidingPair

/-! ## C. Two directions: a Bell state -/

section Bell

open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Bragg

/-- The part of the pair state in which atom one is in one of two momenta and atom two in one of
their two partners. Momentum conservation leaves only the amplitudes `u` for the first pair of
opposite directions and `w` for the second. -/
noncomputable def selectedPair (u w : ℂ) : PairState := fun ij =>
  if ij = (0, 0) then u else if ij = (1, 1) then w else 0

/-- With amplitudes of the same size it is a momentum-entangled Bell state, up to a factor. -/
lemma selectedPair_eq (u : ℂ) (α : ℝ) : selectedPair u (ph α * u) =
    (((Real.sqrt 2 : ℝ) : ℂ) * u) • momentumPair α := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul]
    have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    rw [show Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 by linarith, Complex.ofReal_one]
  funext ij
  simp only [selectedPair, Pi.smul_apply, smul_eq_mul, momentumPair]
  split_ifs
  · linear_combination (-u) * h2
  · linear_combination (-(ph α * u)) * h2
  · simp

lemma outProb_smul (U V : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) (Ψ : PairState) (i j : Fin 2) :
    outProb U V (z • Ψ) i j = Complex.normSq z * outProb U V Ψ i j := by
  rw [outProb, outProb, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul]

/-- The correlation of the outcomes among the trials in which both atoms are found in the selected
modes. -/
noncomputable def selectedCorr (U V : Matrix (Fin 2) (Fin 2) ℂ) (Ψ : PairState) : ℝ :=
  corr (outProb U V Ψ) / ∑ i, ∑ j, outProb U V Ψ i j

/-- **Bragg pulses on two pairs of directions** with amplitudes that differ by the phase `α` give
the correlation `-cos(φ_A + φ_B - α)`, however rare the scattering is. -/
theorem selectedCorr_splitter {u : ℂ} (hu : u ≠ 0) (α φA φB : ℝ) :
    selectedCorr (splitter φA) (splitter φB) (selectedPair u (ph α * u)) =
      -Real.cos (φA + φB - α) := by
  set z := ((Real.sqrt 2 : ℝ) : ℂ) * u with hz
  have hz0 : Complex.normSq z ≠ 0 := by
    rw [Ne, Complex.normSq_eq_zero, hz]
    exact mul_ne_zero (by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne') hu
  have h1 := corr_splitter φA φB α
  have h2 : ∑ i, ∑ j, outProb (splitter φA) (splitter φB) (momentumPair α) i j = 1 := by
    simp only [outProb_splitter, Fin.sum_univ_two]
    norm_num
    ring
  have h3 : ∑ i, ∑ j, outProb (splitter φA) (splitter φB) (z • momentumPair α) i j =
      Complex.normSq z := by
    simp only [outProb_smul, ← Finset.mul_sum, h2, mul_one]
  rw [selectedCorr, selectedPair_eq, ← hz, h3, div_eq_iff hz0, ← h1]
  simp only [corr, outProb_smul]
  ring

variable {ħ G : ℝ} {ε : ι → ℝ} {i₀ : ι} {c : ι → ℝ → ℂ}

/-- **The halo is entangled.** Take two directions `a`, `b` on the halo, that is two scattered modes
of the same energy, for atom one, and the opposite ones for atom two. After a `π/2` Bragg pulse that
mixes the two momenta of each atom, the outcomes are correlated as `-cos(φ_A + φ_B)`. The proof does
not use that the directions differ, but only then is `selectedPair` a part of the pair state. -/
theorem IsCollidingPair.bell (h : IsCollidingPair ħ G ε i₀ c) {a b : ι} (_hab : a ≠ b)
    (ha : a ≠ i₀) (hb : b ≠ i₀) (he : ε a = ε b) {t : ℝ} (h0 : c a t ≠ 0) (φA φB : ℝ) :
    selectedCorr (splitter φA) (splitter φB) (selectedPair (c a t) (c b t)) =
      -Real.cos (φA + φB) := by
  have h1 : c b t = ph 0 * c a t := by rw [ph_zero, one_mul, h.eq_of_energy_eq ha hb he]
  rw [h1, selectedCorr_splitter h0, sub_zero]

/-- **It violates the CHSH inequality as much as quantum mechanics allows**: `S = 2√2`. -/
theorem IsCollidingPair.chsh (h : IsCollidingPair ħ G ε i₀ c) {a b : ι} (hab : a ≠ b)
    (ha : a ≠ i₀) (hb : b ≠ i₀) (he : ε a = ε b) {t : ℝ} (h0 : c a t ≠ 0) :
    bellS (fun φA φB => selectedCorr (splitter φA) (splitter φB) (selectedPair (c a t) (c b t)))
      0 (Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) = 2 * Real.sqrt 2 := by
  have h1 := bellS_cos_max 0
  simp only [sub_zero, zero_add] at h1
  simp only [h.bell hab ha hb he h0]
  exact h1

/-- The same for two atoms of masses `m₁`, `m₂` with relative momenta `ħκ i`: any two modes with
different relative momenta of the same length, so any two points of the halo, form a Bell state. -/
theorem IsCollidingPair.bell_of_norm_eq {m₁ m₂ : ℝ} {κ : ι → Space3}
    (h : IsCollidingPair ħ G (fun i => ħ ^ 2 * ‖κ i‖ ^ 2 / (2 * reducedMass m₁ m₂)) i₀ c) {a b : ι}
    (ha : a ≠ i₀) (hb : b ≠ i₀) (hκ : κ a ≠ κ b)
    (hab : ‖κ a‖ = ‖κ b‖) {t : ℝ} (h0 : c a t ≠ 0) (φA φB : ℝ) :
    selectedCorr (splitter φA) (splitter φB) (selectedPair (c a t) (c b t)) =
      -Real.cos (φA + φB) :=
  h.bell (fun e => hκ (congrArg κ e)) ha hb (by simp only [hab]) h0 φA φB

end Bell

/-! ## D. How entangled the whole halo is -/

section Entanglement

/-- The state of the two atoms as a table: atom one in the momentum of mode `x`, atom two in the
partner of mode `y`. The total momentum is sharp, so only `x = y` occurs. -/
def pairTable (c : ι → ℂ) (x y : ι) : ℂ := if x = y then c x else 0

/-- The state of atom one when atom two is ignored. -/
noncomputable def reducedState (c : ι → ℂ) (x x' : ι) : ℂ :=
  ∑ y, pairTable c x y * conj (pairTable c x' y)

/-- **One atom alone is a mixture of its momenta**, without any coherence between them: its partner
carries the information where it went. -/
theorem reducedState_eq (c : ι → ℂ) (x x' : ι) :
    reducedState c x x' = if x = x' then ((‖c x‖ ^ 2 : ℝ) : ℂ) else 0 := by
  have h : ∀ y, pairTable c x y * conj (pairTable c x' y) =
      if x = y then (if x = x' then ((‖c x‖ ^ 2 : ℝ) : ℂ) else 0) else 0 := fun y => by
    rw [pairTable, pairTable]
    by_cases h1 : x = y
    · subst h1
      by_cases h2 : x = x'
      · subst h2
        simp only [ite_true]
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      · rw [ite_eq_right h2, ite_eq_right (Ne.symm h2)]; simp
    · simp [h1]
  simp only [reducedState, h, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The purity `tr ρ₁²` of atom one. It is `1` for a product state and smaller for an entangled
one. -/
noncomputable def purity (c : ι → ℂ) : ℝ := ∑ x, ∑ x', ‖reducedState c x x'‖ ^ 2

/-- `tr ρ₁² = ∑ |c_x|⁴`. -/
theorem purity_eq (c : ι → ℂ) : purity c = ∑ x, (‖c x‖ ^ 2) ^ 2 := by
  refine Finset.sum_congr rfl fun x _ => ?_
  have h : ∀ x', ‖reducedState c x x'‖ ^ 2 = if x = x' then (‖c x‖ ^ 2) ^ 2 else 0 := fun x' => by
    rw [reducedState_eq]
    split_ifs
    · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · simp
  simp only [h, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **`n` directions with equal probability are `n`-fold entangled**: the purity of one atom is
`1/n`. -/
theorem purity_eq_inv_card {c : ι → ℂ} {s : Finset ι} {w : ℝ} (hs : ∀ x ∈ s, ‖c x‖ ^ 2 = w)
    (hs' : ∀ x ∉ s, c x = 0) (h1 : ∑ x, ‖c x‖ ^ 2 = 1) : purity c = 1 / s.card := by
  have e : ∀ f : ℝ → ℝ, f 0 = 0 → ∑ x, f (‖c x‖ ^ 2) = s.card * f w := fun f hf => by
    rw [← Finset.sum_subset (Finset.subset_univ s) fun x _ hx => by simp [hs' x hx, hf],
      Finset.sum_congr rfl fun x hx => by rw [hs x hx], Finset.sum_const, nsmul_eq_mul]
  have e1 := e id rfl
  simp only [id] at e1
  rw [h1] at e1
  have hc : (s.card : ℝ) ≠ 0 := fun h => by rw [h, zero_mul] at e1; exact one_ne_zero e1
  rw [purity_eq, e (fun y => y ^ 2) (by norm_num)]
  have hw : w = 1 / s.card := by field_simp; linarith
  rw [hw]
  field_simp

end Entanglement

end PhyslibColdAtoms.Scattering
