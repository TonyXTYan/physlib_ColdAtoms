/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.PulseMotion
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-!
# What a mirror pulse misses ends up apart from the rest

## Overview

A mirror pulse doesn't move all of an atom to the other path. This file proves from the equation of motion that the parts of an atom that took different paths are at different
places at the second pulse, and that parts at different places don't interfere in any count of atoms.

## Key results

* `norm_interference_le` : **how fast the interference falls**. For two parts whose places differ by `w` per time, the interference after the time `t` is at most
  `½ ∫ ‖F(κ) - F(κ - (π/(t‖w‖²)) w)‖ dκ`, where `F` is the product of the two amplitudes. For smooth amplitudes this falls like `1/t`.
* `countIn` : the number of atoms with momenta in a set.
* `tendsto_countIn_parts` : the counts of parts at different places add up.
* `Lasers.Flies` : the velocities that belong to the energies.
* `tendsto_two_pulses` : the state after two pulses, a sum over the paths.
* `tendsto_count_places` : **the count after two pulses is a sum over the places**. Only the paths that meet at the same place interfere.

## Hypotheses

Two pulses, at about the times `t` and `2t` after the collision. The atoms fly freely before and between them. Two energies at different places differ by an affine function of the momentum that isn't
constant, as for kinetic energies.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [MeasurableSpace S] [BorelSpace S]

/-! ## A. Parts at different places don't interfere -/

omit [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] in
/-- A phase in the form of Mathlib's Fourier transform. -/
lemma ph_eq_fourierChar (t e : ℝ) (w κ : S) : ph (t * (⟪κ, w⟫_ℝ + e)) = ph (t * e) * (Real.fourierChar (-⟪κ, (-(t / (2 * Real.pi))) • w⟫_ℝ) : ℂ) := by
  rw [Real.fourierChar_apply, inner_smul_right, ph, ph, ← Complex.exp_add]
  congr 1
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast; field_simp; ring

/-- **How much two parts of an atom still interfere.** Their phases differ by `t(⟨κ, w⟩ + e)`, since they fly apart with the velocity `w`. What is left of their
interference, summed over the momenta, is at most half of how much the product of their amplitudes changes when `κ` moves by `π/(t|w|)` along `w`. For smooth
amplitudes this falls as `1/t`. -/
theorem norm_interference_le {F : S → ℂ} (hF : Integrable F) {w : S} (hw : w ≠ 0) (e : ℝ) {t : ℝ} (ht : 0 < t) :
    ‖∫ κ, ph (t * (⟪κ, w⟫_ℝ + e)) * F κ‖ ≤ (1 / 2) * ∫ κ, ‖F κ - F (κ - (Real.pi / (t * ‖w‖ ^ 2)) • w)‖ := by
  have n0 : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  have p0 := Real.pi_ne_zero
  obtain ⟨w', hw'⟩ : ∃ w', w' = (-(t / (2 * Real.pi))) • w := ⟨_, rfl⟩
  have w0 : w' ≠ 0 := by rw [hw']; exact smul_ne_zero (by simp [ht.ne', p0]) hw
  have e1 : ∫ κ, ph (t * (⟪κ, w⟫_ℝ + e)) * F κ = ph (t * e) * ∫ κ, Real.fourierChar (-⟪κ, w'⟫_ℝ) • F κ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun κ => ?_)
    simp only [ph_eq_fourierChar, ← hw', Circle.smul_def, smul_eq_mul, mul_assoc]
  have e2 : ∀ κ : S, κ + (1 / (2 * ‖w'‖ ^ 2) : ℝ) • w' = κ - (Real.pi / (t * ‖w‖ ^ 2)) • w := fun κ => by
    rw [sub_eq_add_neg, ← neg_smul, hw', norm_smul, smul_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    congr 2
    field_simp
  rw [e1, norm_mul, norm_ph, one_mul, fourierIntegral_eq_half_sub_half_period_translate w0 hF, norm_smul]
  simp only [e2]
  refine mul_le_mul (by norm_num) ((norm_integral_le_integral_norm _).trans_eq ?_) (norm_nonneg _) (by norm_num)
  exact integral_congr_ae (ae_of_all _ fun κ => Circle.norm_smul _ _)

/-- **Parts that fly apart stop interfering**, for all square-integrable amplitudes. -/
theorem tendsto_interference (F : S → ℂ) {w : S} (hw : w ≠ 0) (e : ℝ) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) :
    Tendsto (fun n => ∫ κ, ph (t n * (⟪κ, w⟫_ℝ + e)) * F κ) atTop (𝓝 0) := by
  have k1 : Tendsto (fun n => (-(t n / (2 * Real.pi))) • w) atTop (cocompact S) := by
    have n0 : 0 < ‖w‖ := norm_pos_iff.2 hw
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    have k0 : Tendsto (fun n => t n * (‖w‖ / (2 * Real.pi))) atTop atTop := ht.atTop_mul_const (by positivity)
    refine tendsto_atTop_mono (fun n => ?_) k0
    rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    calc t n * (‖w‖ / (2 * Real.pi)) ≤ |t n| * (‖w‖ / (2 * Real.pi)) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ = _ := by ring
  have k2 := (tendsto_integral_exp_inner_smul_cocompact F).comp k1
  rw [tendsto_zero_iff_norm_tendsto_zero] at k2 ⊢
  refine k2.congr fun n => ?_
  have e1 : ∫ κ, ph (t n * (⟪κ, w⟫_ℝ + e)) * F κ = ph (t n * e) * ∫ κ, Real.fourierChar (-⟪κ, (-(t n / (2 * Real.pi))) • w⟫_ℝ) • F κ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun κ => ?_)
    simp only [ph_eq_fourierChar, Circle.smul_def, smul_eq_mul, mul_assoc]
  rw [e1, norm_mul, norm_ph, one_mul]; rfl

/-- The number of atoms in the state of the packet `f` with a momentum in `D`. -/
noncomputable def countIn (D : Set S) (f : Packet S) : ℝ := ∫ κ in D, ‖f κ‖ ^ 2

lemma countIn_eq {D : Set S} (mD : MeasurableSet D) (f : Packet S) : countIn D f = ‖mult (D.indicator fun _ => (1 : ℂ)) f‖ ^ 2 := by
  classical
  have t : Tame (D.indicator fun _ => (1 : ℂ)) := ⟨measurable_const.indicator mD, 1, fun x => by by_cases h : x ∈ D <;> simp [h]⟩
  rw [norm_mult_sq t, countIn, ← integral_indicator mD]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases h : x ∈ D <;> simp [h]

/-- Packets that come close to each other have close counts. -/
lemma tendsto_countIn {D : Set S} (mD : MeasurableSet D) {f g : ℕ → Packet S} (h : Tendsto (fun n => ‖f n - g n‖) atTop (𝓝 0)) {c : ℝ}
    (hg : Tendsto (fun n => countIn D (g n)) atTop (𝓝 c)) : Tendsto (fun n => countIn D (f n)) atTop (𝓝 c) := by
  classical
  obtain ⟨P, hP⟩ : ∃ P : Packet S →L[ℂ] Packet S, P = mult (D.indicator fun _ => (1 : ℂ)) := ⟨_, rfl⟩
  have nP : ∀ x, ‖P x‖ ≤ ‖x‖ := fun x => by
    rw [hP]
    exact (norm_mult_le (measurable_const.indicator mD) (C := 1) (fun x => by by_cases h : x ∈ D <;> simp [h]) x).trans_eq (one_mul _)
  simp only [countIn_eq mD, ← hP] at hg ⊢
  have k1 : Tendsto (fun n => ‖P (g n)‖) atTop (𝓝 (Real.sqrt c)) := by
    have := hg.sqrt
    simpa only [Real.sqrt_sq (norm_nonneg _)] using this
  have k2 : Tendsto (fun n => ‖P (f n)‖ - ‖P (g n)‖) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) h
    rw [Real.norm_eq_abs]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [← map_sub]; exact nP _
  have c0 : 0 ≤ c := ge_of_tendsto' hg fun n => sq_nonneg _
  have k3 := (k2.add k1).pow 2
  simp only [sub_add_cancel, zero_add, Real.sq_sqrt c0] at k3
  exact k3

/-- **The parts of an atom at different places are counted one by one.** Each part `l` has the phase `e^{-itθ_l}`, and any two of these phases turn against each other
from one momentum to the next. Then the numbers of atoms of all parts add up in the end. -/
theorem tendsto_countIn_parts {Λ : Type*} [Fintype Λ] {θ : Λ → S → ℝ} (mθ : ∀ l, Measurable (θ l))
    (h : ∀ l l', l ≠ l' → ∃ w : S, w ≠ 0 ∧ ∃ e : ℝ, ∀ κ, θ l κ - θ l' κ = ⟪κ, w⟫_ℝ + e) (H : Λ → Packet S) {D : Set S} (mD : MeasurableSet D) {t : ℕ → ℝ}
    (ht : Tendsto t atTop atTop) :
    Tendsto (fun n => countIn D (∑ l, mult (fun κ => ph (-(t n * θ l κ))) (H l))) atTop (𝓝 (∑ l, countIn D (H l))) := by
  classical
  obtain ⟨P, hP⟩ : ∃ P : Packet S →L[ℂ] Packet S, P = mult (D.indicator fun _ => (1 : ℂ)) := ⟨_, rfl⟩
  have tD : Tame (D.indicator fun _ => (1 : ℂ)) := ⟨measurable_const.indicator mD, 1, fun x => by by_cases h : x ∈ D <;> simp [h]⟩
  have tp : ∀ l n, Tame fun κ => ph (-(t n * θ l κ)) := fun l n => tame_ph (θ := fun κ => -(t n * θ l κ)) ((mθ l).const_mul _).neg
  have comm : ∀ l n x, P (mult (fun κ => ph (-(t n * θ l κ))) x) = mult (fun κ => ph (-(t n * θ l κ))) (P x) := fun l n x => by
    rw [hP, mult_mult tD (tp l n), mult_mult (tp l n) tD]; congr 2; funext κ; exact mul_comm _ _
  have e1 : ∀ n, ((countIn D (∑ l, mult (fun κ => ph (-(t n * θ l κ))) (H l)) : ℝ) : ℂ) =
      ∑ l, ∑ l', ⟪mult (fun κ => ph (-(t n * θ l κ))) (P (H l)), mult (fun κ => ph (-(t n * θ l' κ))) (P (H l'))⟫_ℂ := fun n => by
    rw [countIn_eq mD, ← hP, map_sum]
    simp only [comm]
    rw [Complex.ofReal_pow, ← Complex.coe_algebraMap, ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ), sum_inner]
    simp only [inner_sum]
  have k : ∀ l l', Tendsto (fun n => ⟪mult (fun κ => ph (-(t n * θ l κ))) (P (H l)), mult (fun κ => ph (-(t n * θ l' κ))) (P (H l'))⟫_ℂ) atTop
      (𝓝 (if l = l' then ((countIn D (H l) : ℝ) : ℂ) else 0)) := fun l l' => by
    split_ifs with hl
    · subst hl
      refine tendsto_const_nhds.congr fun n => ?_
      rw [countIn_eq mD, ← hP, inner_self_eq_norm_sq_to_K, norm_mult_ph (θ := fun κ => -(t n * θ l κ)) ((mθ l).const_mul _).neg]
      norm_cast
    · obtain ⟨w, hw, e, he⟩ := h l l' hl
      refine (tendsto_interference (fun κ => conj (P (H l) κ) * P (H l') κ) hw e ht).congr fun n => ?_
      rw [inner_mult_left (tp l n), mult_mult (tp l n).conj (tp l' n), inner_mult ((tp l n).conj.mul (tp l' n))]
      refine integral_congr_ae (ae_of_all _ fun κ => ?_)
      simp only [conj_ph, neg_neg, ← ph_add, ← he]
      congr 2; ring
  have k2 := tendsto_finsetSum Finset.univ fun l _ => tendsto_finsetSum Finset.univ fun l' _ => k l l'
  simp only [← e1, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at k2
  have k3 := (Complex.continuous_re.tendsto _).comp k2
  simpa only [Function.comp_def, Complex.ofReal_re, ← Complex.ofReal_sum] using k3

/-! ## B. Two pulses with a long flight between them -/

variable {ι : Type*} [Fintype ι]

/-- **The velocities of an atom** in its states: the slope of the energy. The energy is the kinetic one, so it has no third order. -/
structure Lasers.Flies (L : Lasers ι S) (v : ι → S → S) : Prop where
  meas : ∀ i, Measurable (v i)
  slope : ∃ R : ι → S → ℝ, ∀ i η κ (ε : ℝ), L.energy i κ - L.energy i (κ - ε • η) = ε * ⟪η, v i κ⟫_ℝ - ε ^ 2 * R i η

omit [FiniteDimensional ℝ S] [BorelSpace S] [Fintype ι] in
/-- What a free flight does to the places. -/
lemma Lasers.Flies.tendsto {L : Lasers ι S} {v : ι → S → S} (h : L.Flies v) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (i : ι) (η κ : S) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n => t n * L.energy i κ - t n * L.energy i (κ - (c * t n)⁻¹ • η)) atTop (𝓝 (c⁻¹ * ⟪η, v i κ⟫_ℝ)) := by
  obtain ⟨R, hR⟩ := h.slope
  have k := ((tendsto_inv_atTop_zero.comp ht).mul_const ((c⁻¹) ^ 2 * R i η)).const_sub (c⁻¹ * ⟪η, v i κ⟫_ℝ)
  simp only [zero_mul, sub_zero] at k
  refine k.congr' ?_
  filter_upwards [ht.eventually_gt_atTop 0] with n hn
  rw [← mul_sub, hR]
  simp only [Function.comp]
  have := hc.ne'
  field_simp

section Two

variable [DecidableEq ι]

/-- An amplitude in one state only. -/
lemma turned_single (W : S → Matrix ι ι ℂ) (j : ι) (x : Packet S) (i : ι) : turned W (Pi.single j x) i = mult (fun κ => W κ i j) x := by
  rw [turned, Finset.sum_eq_single j (fun k _ hk => by rw [Pi.single_eq_of_ne hk, map_zero]) (fun h => absurd (Finset.mem_univ j) h), Pi.single_eq_same]

lemma turned_one (F : ι → Packet S) : turned (fun _ : S => (1 : Matrix ι ι ℂ)) F = F := by
  funext i
  rw [turned, Finset.sum_eq_single i (fun k _ hk => ?_) (fun h => absurd (Finset.mem_univ i) h)]
  · simp only [Matrix.one_apply_eq, mult_one]
  · simp only [Matrix.one_apply_ne hk.symm]
    refine Lp.ext ?_
    filter_upwards [coeFn_mult (tame_const (0 : ℂ)) (F k), Lp.coeFn_zero ℂ 2 (volume : Measure S)] with x h1 h2
    rw [h1, h2]; simp

/-- **The part of an atom** that starts in the state `c.1`, is in the state `c.2` between the two pulses, and ends in the state `i`. `W` is the first pulse at the place of
an atom that starts in a state, and `W'` the second pulse at the place of the pair of states. -/
noncomputable def pathPart (W : ι → S → Matrix ι ι ℂ) (W' : ι × ι → S → Matrix ι ι ℂ) (f : ι → Packet S) (i : ι) (c : ι × ι) : Packet S :=
  mult (fun κ => W' c κ i c.2) (mult (fun κ => W c.1 κ c.2 c.1) (f c.1))

/-- **An atom between two pulses with a long flight before each of them.** It splits up into parts, one for each start `c.1` and each state `c.2` between the pulses, and each part has a place of its own. -/
theorem tendsto_between {L : Lasers ι S} {A B : ℝ} (hA : 0 ≤ A) (hL : L.Regular A B) {v : ι → S → S} (fly : L.Flies v) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁)
    {W : ι → ℝ → S → Matrix ι ι ℂ} (hW : ∀ j, L.Turns (v j) s₀ s₁ (W j)) (W0 : ∀ j κ, W j s₀ κ = 1) (f : ι → Packet S) {a : ℕ → ℝ → ι → Packet S} (ha : ∀ n, L.Moves (t n) s₀ s₁ (a n))
    (start : Tendsto (fun n => ‖a n s₀ - fun i => mult (fun κ => ph (-(t n * L.energy i κ))) (f i)‖) atTop (𝓝 0)) {b : ℕ → ι → Packet S}
    (flight : ∀ n i, b n i = mult (fun κ => ph (-(t n * L.energy i κ))) (a n s₁ i)) :
    Tendsto (fun n => ‖b n - branchSum (fun c : ι × ι => fun κ => t n * (L.energy c.1 κ + L.energy c.2 κ)) fun c => Pi.single c.2 (mult (fun κ => W c.1 s₁ κ c.2 c.1) (f c.1))‖) atTop (𝓝 0) := by
  have mE := fun i => (hL.energy i).measurable
  have tp : ∀ i n, Tame fun κ => ph (-(t n * L.energy i κ)) := fun i n => tame_ph (θ := fun κ => -(t n * L.energy i κ)) ((mE i).const_mul _).neg
  have T0 : ∀ j F, turned (W j s₀) F = F := fun j F => by rw [show W j s₀ = fun _ => 1 from funext (W0 j)]; exact turned_one F
  have k1 := Lasers.Moves.tendsto_branches hL hA ht (Θ := fun j n κ => t n * L.energy j κ) (fun j n => (mE j).const_mul _) fly.meas
    (fun j η κ => by simpa using fly.tendsto ht j η κ one_pos) hW (fun j => Pi.single j (f j)) ha (start.congr fun n => by
      congr 2; funext i
      simp only [branchSum, T0]
      rw [Finset.sum_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk.symm, map_zero]) (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same]) (right_mem_Icc.2 hs)
  refine squeeze_zero_norm (fun n => ?_) k1
  rw [norm_norm]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  refine le_trans (le_of_eq ?_) (norm_le_pi_norm _ i)
  rw [Pi.sub_apply, Pi.sub_apply, ← norm_mult_ph (θ := fun κ => -(t n * L.energy i κ)) ((mE i).const_mul _).neg (a n s₁ i - _), map_sub, ← flight]
  congr 2
  simp only [branchSum, turned_single, map_sum]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk.symm, map_zero]) (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same, mult_mult (tp i n) (tp j n)]
  congr 2
  funext κ
  rw [← ph_add]; congr 1; ring

/-- **An atom during the second of two pulses with a long flight before each of them**, at all times of the pulse at once. The first pulse `L` comes at the time `t` after the collision, the second one `L'` at the time `2t`,
and both have a profile. The atom splits up into parts, one for each way through the states. The first pulse acts on a part with the strength at the place `v_j` of its start
`j`, and the second one with the strength at the place `(v_j + v_k)/2` of its mean velocity. -/
theorem eventually_two_pulses {L L' : Lasers ι S} {A B : ℝ} (hA : 0 ≤ A) (hL : L.Regular A B) (hL' : L'.Regular A B) {v : ι → S → S}
    (fly : L.Flies v) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) {s₀ s₁ r₀ r₁ : ℝ} (hs : s₀ ≤ s₁) {W : ι → ℝ → S → Matrix ι ι ℂ}
    (hW : ∀ j, L.Turns (v j) s₀ s₁ (W j)) (W0 : ∀ j κ, W j s₀ κ = 1) {W' : ι × ι → ℝ → S → Matrix ι ι ℂ}
    (hW' : ∀ c, L'.Turns (fun κ => (1 / 2 : ℝ) • (v c.1 κ + v c.2 κ)) r₀ r₁ (W' c)) (W0' : ∀ c κ, W' c r₀ κ = 1) (f : ι → Packet S)
    {a b : ℕ → ℝ → ι → Packet S} (ha : ∀ n, L.Moves (t n) s₀ s₁ (a n))
    (start : Tendsto (fun n => ‖a n s₀ - fun i => mult (fun κ => ph (-(t n * L.energy i κ))) (f i)‖) atTop (𝓝 0))
    (hb : ∀ n, L'.Moves (2 * t n) r₀ r₁ (b n)) (flight : ∀ n i, b n r₀ i = mult (fun κ => ph (-(t n * L.energy i κ))) (a n s₁ i)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ r ∈ Icc r₀ r₁, ‖b n r - fun i => ∑ c : ι × ι, mult (fun κ => ph (-(t n * (L.energy c.1 κ + L.energy c.2 κ))))
      (pathPart (fun j => W j s₁) (fun c => W' c r) f i c)‖ < ε := by
  have mE := fun i => (hL.energy i).measurable
  have T0' : ∀ c F, turned (W' c r₀) F = F := fun c F => by rw [show W' c r₀ = fun _ => 1 from funext (W0' c)]; exact turned_one F
  have k2 : Tendsto (fun n => ‖b n r₀ - branchSum (fun c : ι × ι => fun κ => t n * (L.energy c.1 κ + L.energy c.2 κ)) fun c => turned (W' c r₀)
      (Pi.single c.2 (mult (fun κ => W c.1 s₁ κ c.2 c.1) (f c.1)))‖) atTop (𝓝 0) := by
    simp only [T0']; exact tendsto_between hA hL fly ht hs hW W0 f ha start flight
  -- the second pulse
  have k3 := Lasers.Moves.eventually_branches hL' hA (ht.const_mul_atTop two_pos) (Θ := fun (c : ι × ι) n κ => t n * (L.energy c.1 κ + L.energy c.2 κ))
    (fun c n => ((mE c.1).add (mE c.2)).const_mul _) (u := fun c κ => (1 / 2 : ℝ) • (v c.1 κ + v c.2 κ))
    (fun c => ((fly.meas c.1).add (fly.meas c.2)).const_smul _) (fun c η κ => by
      have k := (fly.tendsto ht c.1 η κ two_pos).add (fly.tendsto ht c.2 η κ two_pos)
      rw [inner_smul_right, inner_add_right, mul_add, one_div]
      exact k.congr fun n => by ring) hW' (fun c => Pi.single c.2 (mult (fun κ => W c.1 s₁ κ c.2 c.1) (f c.1))) hb k2 hε
  refine k3.mono fun n hn r hr => (le_of_eq ?_).trans_lt (hn r hr)
  congr 2; funext i
  simp only [branchSum, turned_single, pathPart]

/-- **An atom after two pulses with a long flight before each of them.** The first pulse `L` comes at the time `t` after the collision, the second one `L'` at the time `2t`,
and both have a profile. The atom splits up into parts, one for each way through the states. The first pulse acts on a part with the strength at the place `v_j` of its start
`j`, and the second one with the strength at the place `(v_j + v_k)/2` of its mean velocity. -/
theorem tendsto_two_pulses {L L' : Lasers ι S} {A B : ℝ} (hA : 0 ≤ A) (hL : L.Regular A B) (hL' : L'.Regular A B) {v : ι → S → S}
    (fly : L.Flies v) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) {s₀ s₁ r₀ r₁ : ℝ} (hs : s₀ ≤ s₁) (hr : r₀ ≤ r₁) {W : ι → ℝ → S → Matrix ι ι ℂ}
    (hW : ∀ j, L.Turns (v j) s₀ s₁ (W j)) (W0 : ∀ j κ, W j s₀ κ = 1) {W' : ι × ι → ℝ → S → Matrix ι ι ℂ}
    (hW' : ∀ c, L'.Turns (fun κ => (1 / 2 : ℝ) • (v c.1 κ + v c.2 κ)) r₀ r₁ (W' c)) (W0' : ∀ c κ, W' c r₀ κ = 1) (f : ι → Packet S)
    {a b : ℕ → ℝ → ι → Packet S} (ha : ∀ n, L.Moves (t n) s₀ s₁ (a n))
    (start : Tendsto (fun n => ‖a n s₀ - fun i => mult (fun κ => ph (-(t n * L.energy i κ))) (f i)‖) atTop (𝓝 0))
    (hb : ∀ n, L'.Moves (2 * t n) r₀ r₁ (b n)) (flight : ∀ n i, b n r₀ i = mult (fun κ => ph (-(t n * L.energy i κ))) (a n s₁ i)) :
    Tendsto (fun n => ‖b n r₁ - fun i => ∑ c : ι × ι, mult (fun κ => ph (-(t n * (L.energy c.1 κ + L.energy c.2 κ)))) (pathPart (fun j => W j s₁) (fun c => W' c r₁) f i c)‖)
      atTop (𝓝 0) := by
  rw [NormedAddGroup.tendsto_nhds_zero]
  intro ε hε
  filter_upwards [eventually_two_pulses hA hL hL' fly ht hs hW W0 hW' W0' f ha start hb flight hε] with n hn
  rw [norm_norm]; exact hn r₁ (right_mem_Icc.2 hr)

/-- **What the pulses miss ends up apart from the rest, and is counted on its own.** `place c` says at which place a part `c` of the atom is in the end. Parts at the same place have
the same phase and interfere, and parts at different places fly apart. Then the number of atoms in the state `i` with a momentum in `D` is the sum over the places. -/
theorem tendsto_count_places {L L' : Lasers ι S} {A B : ℝ} (hA : 0 ≤ A) (hL : L.Regular A B) (hL' : L'.Regular A B) {v : ι → S → S}
    (fly : L.Flies v) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) {s₀ s₁ r₀ r₁ : ℝ} (hs : s₀ ≤ s₁) (hr : r₀ ≤ r₁) {W : ι → ℝ → S → Matrix ι ι ℂ}
    (hW : ∀ j, L.Turns (v j) s₀ s₁ (W j)) (W0 : ∀ j κ, W j s₀ κ = 1) {W' : ι × ι → ℝ → S → Matrix ι ι ℂ}
    (hW' : ∀ c, L'.Turns (fun κ => (1 / 2 : ℝ) • (v c.1 κ + v c.2 κ)) r₀ r₁ (W' c)) (W0' : ∀ c κ, W' c r₀ κ = 1) (f : ι → Packet S)
    {a b : ℕ → ℝ → ι → Packet S} (ha : ∀ n, L.Moves (t n) s₀ s₁ (a n))
    (start : Tendsto (fun n => ‖a n s₀ - fun i => mult (fun κ => ph (-(t n * L.energy i κ))) (f i)‖) atTop (𝓝 0))
    (hb : ∀ n, L'.Moves (2 * t n) r₀ r₁ (b n)) (flight : ∀ n i, b n r₀ i = mult (fun κ => ph (-(t n * L.energy i κ))) (a n s₁ i))
    {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {place : ι × ι → Λ} {θ : Λ → S → ℝ} (mθ : ∀ l, Measurable (θ l)) (hθ : ∀ c κ, L.energy c.1 κ + L.energy c.2 κ = θ (place c) κ)
    (apart : ∀ l l', l ≠ l' → ∃ w : S, w ≠ 0 ∧ ∃ e : ℝ, ∀ κ, θ l κ - θ l' κ = ⟪κ, w⟫_ℝ + e) {D : Set S} (mD : MeasurableSet D) (i : ι) :
    Tendsto (fun n => countIn D (b n r₁ i)) atTop
      (𝓝 (∑ l, countIn D (∑ c with place c = l, pathPart (fun j => W j s₁) (fun c => W' c r₁) f i c))) := by
  have k1 := tendsto_two_pulses hA hL hL' fly ht hs hr hW W0 hW' W0' f ha start hb flight
  have k2 := tendsto_countIn_parts mθ apart (fun l => ∑ c with place c = l, pathPart (fun j => W j s₁) (fun c => W' c r₁) f i c) mD ht
  refine tendsto_countIn mD (squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) k1) k2
  refine le_trans (le_of_eq ?_) (norm_le_pi_norm _ i)
  rw [Pi.sub_apply]
  congr 2
  simp only [map_sum]
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := place)]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun c hc => ?_
  simp only [hθ, (Finset.mem_filter.1 hc).2]

end Two

end PhyslibColdAtoms.Scattering
