/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.PlaceRate
import PhyslibColdAtoms.Scattering.DerivedCounts
import PhyslibColdAtoms.Scattering.LadderPair

/-!
# How fast a pulse changes with the momentum

## Overview

`PlaceRate` needs to know how much the matrix of a laser pulse changes from one momentum to the next. Three things change with the momentum: the place of the atom in the beam, the detuning, and the phase that the detuning
collects during the pulse. This file bounds the slope of the matrix for two momentum states and any pulse shape.

## Key results

* `norm_le_of_turn` : how far a push takes a vector that otherwise only turns.
* `Lasers.Turns.sloped` : **the slope of the matrix of a pulse** is at most the duration times the strength times `g + b τ w`, with the slope `g` and the strength `b` of the beam, and the slope `w` of the detuning.
* `pairLasers_rated`, `Sloped.pair` : the same for the two atoms of a pair, each in its own beams.
* `FlightNumbers` : the numbers of a flight that don't depend on how long it takes.
* `FlyingAtom.mirror_sloped`, `FlyingAtom.split_sloped` : the slopes of the mirror pulse and of the splitting pulse.

## Hypotheses

Two momentum states for each atom, and real lasers, so that the push is Hermitian. The beams are sums of plane waves (`WaveSum`).
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate

/-! ## A. Amplitudes that only turn -/

/-- **How far a push takes a vector that otherwise only turns.** -/
theorem norm_le_of_turn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d d' : ℝ → E} {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁) (cd : ContinuousOn d (Icc s₀ s₁))
    (dd : ∀ s ∈ Ico s₀ s₁, HasDerivWithinAt d (d' s) (Ici s) s) {q : ℝ} (q0 : 0 ≤ q) (h : ∀ s ∈ Ico s₀ s₁, |(⟪d s, d' s⟫_ℂ).re| ≤ q * ‖d s‖) : ‖d s₁‖ ≤ ‖d s₀‖ + (s₁ - s₀) * q := by
  have dN : ∀ s ∈ Ico s₀ s₁, HasDerivWithinAt (fun s => ‖d s‖ ^ 2) (2 * (⟪d s, d' s⟫_ℂ).re) (Ici s) s := fun s hs => by
    have h3 := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt s ((dd s hs).inner ℂ (dd s hs))
    have ef : (Complex.reCLM ∘ fun s => ⟪d s, d s⟫_ℂ) = fun s => ‖d s‖ ^ 2 := funext fun s => by
      simp only [Function.comp, Complex.reCLM_apply]
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [ef] at h3
    refine h3.congr_deriv ?_
    simp only [Complex.reCLM_apply, Complex.add_re]
    rw [← inner_conj_symm (d' s), Complex.conj_re]; ring
  have key : ∀ θ > (0 : ℝ), Real.sqrt (‖d s₁‖ ^ 2 + θ ^ 2) ≤ Real.sqrt (‖d s₀‖ ^ 2 + θ ^ 2) + (s₁ - s₀) * q := fun θ hθ => by
    have p : ∀ s, 0 < ‖d s‖ ^ 2 + θ ^ 2 := fun s => by positivity
    have g := image_le_of_deriv_right_le_deriv_boundary (f := fun s => Real.sqrt (‖d s‖ ^ 2 + θ ^ 2)) (a := s₀) (b := s₁)
      (f' := fun s => 2 * (⟪d s, d' s⟫_ℂ).re / (2 * Real.sqrt (‖d s‖ ^ 2 + θ ^ 2))) (B := fun s => Real.sqrt (‖d s₀‖ ^ 2 + θ ^ 2) + (s - s₀) * q) (B' := fun _ => q)
      (((cd.norm.pow 2).add continuousOn_const).sqrt) (fun s hs => ((dN s hs).add_const _).sqrt (p s).ne') (by simp) (by fun_prop)
      (fun s _ => by simpa using (((hasDerivWithinAt_id s (Ici s)).sub_const s₀).mul_const q).const_add (Real.sqrt (‖d s₀‖ ^ 2 + θ ^ 2))) (fun s hs => ?_) (right_mem_Icc.2 hs)
    · exact g
    · have h1 := h s hs
      rw [mul_div_mul_left _ _ two_ne_zero, div_le_iff₀ (Real.sqrt_pos.2 (p s))]
      have h2 : ‖d s‖ ≤ Real.sqrt (‖d s‖ ^ 2 + θ ^ 2) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg θ])
      exact (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_left h2 q0))
  have lim : ∀ s, Tendsto (fun θ : ℝ => Real.sqrt (‖d s‖ ^ 2 + θ ^ 2)) (𝓝[>] 0) (𝓝 ‖d s‖) := fun s => by
    have : Continuous fun θ : ℝ => Real.sqrt (‖d s‖ ^ 2 + θ ^ 2) := by fun_prop
    have := this.tendsto 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.sqrt_sq (norm_nonneg _)] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto (lim s₁) ((lim s₀).add_const ((s₁ - s₀) * q)) (eventually_nhdsWithin_of_forall key)

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [MeasurableSpace S] [BorelSpace S]

omit [FiniteDimensional ℝ S] in
/-- A beam that is a sum of plane waves has a bounded strength and slope. -/
lemma WaveSum.bounds {g : S → ℂ} {m n : ℝ} (h : WaveSum g m n) : (∀ x, ‖g x‖ ≤ m) ∧ ∀ x y, ‖g x - g y‖ ≤ m * ‖x - y‖ := by
  obtain ⟨μ, G, sf, iG, i1, -, h1, -, rep⟩ := h
  have ip : ∀ x : S, Integrable (fun η => G η * ph ⟪η, x⟫_ℝ) μ := fun x => by
    have c : Measurable fun η : S => ph ⟪η, x⟫_ℝ := by unfold ph; fun_prop
    exact (iG.bdd_mul (c := 1) c.aestronglyMeasurable (ae_of_all _ fun z => (norm_ph _).le)).congr (ae_of_all _ fun z => mul_comm _ _)
  refine ⟨fun x => ?_, fun x y => ?_⟩
  · rw [rep]
    refine (norm_integral_le_of_norm_le i1 (ae_of_all _ fun η => ?_)).trans h1
    rw [norm_mul, norm_ph]
    exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg η]) (norm_nonneg _)
  · rw [rep, rep, ← integral_sub (ip x) (ip y)]
    refine (norm_integral_le_of_norm_le (i1.mul_const ‖x - y‖) (ae_of_all _ fun η => ?_)).trans ((integral_mul_const _ _).trans_le (by gcongr))
    rw [← mul_sub, norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((norm_ph_sub_le _ _).trans ?_) (norm_nonneg _)
    rw [← inner_sub_right]
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

/-! ## B. The slope of a pulse on two states -/

/-- The right side of the Schrödinger equation for two amplitudes. -/
noncomputable def turnBy (M : Fin 2 → Fin 2 → ℂ) (y : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 fun i => -Complex.I * ∑ k, M i k * y k

/-- A Hermitian push only turns the amplitudes. -/
lemma re_inner_turnBy {M : Fin 2 → Fin 2 → ℂ} (M0 : ∀ i, M i i = 0) (Mc : conj (M 0 1) = M 1 0) (y : EuclideanSpace ℂ (Fin 2)) : (⟪y, turnBy M y⟫_ℂ).re = 0 := by
  rw [turnBy, PiLp.inner_apply]
  simp only [Fin.sum_univ_two, M0, zero_mul, zero_add, add_zero, RCLike.inner_apply]
  rw [← Mc]
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]
  ring

lemma norm_turnBy_le {M : Fin 2 → Fin 2 → ℂ} (M0 : ∀ i, M i i = 0) {Q : ℝ} (Q0 : 0 ≤ Q) (h : ∀ i k, ‖M i k‖ ≤ Q) (y : EuclideanSpace ℂ (Fin 2)) : ‖turnBy M y‖ ≤ Q * ‖y‖ := by
  have q1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h 0 1) 2) (sq_nonneg ‖y 1‖)
  have q2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h 1 0) 2) (sq_nonneg ‖y 0‖)
  have e : ‖y‖ ^ 2 = ‖y 0‖ ^ 2 + ‖y 1‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  rw [turnBy, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  simp only [Fin.sum_univ_two, M0, zero_mul, zero_add, add_zero, norm_mul, norm_neg, Complex.norm_I, one_mul, mul_pow]
  rw [e]
  linarith

/-- The matrix in the equation of motion of an atom at the place `u κ`. -/
noncomputable def Lasers.generator (L : Lasers (Fin 2) S) (u : S → S) (s : ℝ) (κ : S) (i k : Fin 2) : ℂ :=
  L.strength i k s * (L.profile i k (u κ) * ph (s * (L.energy i κ - L.energy k κ)))

/-- One column of the matrix of a pulse. -/
noncomputable def column (W : ℝ → S → Matrix (Fin 2) (Fin 2) ℂ) (κ : S) (j : Fin 2) (s : ℝ) : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 fun i => W s κ i j

section Column

variable {L : Lasers (Fin 2) S} {u : S → S} {s₀ s₁ : ℝ} {W : ℝ → S → Matrix (Fin 2) (Fin 2) ℂ}

omit [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [BorelSpace S] in
lemma Lasers.Turns.hasDerivWithinAt_column (hW : L.Turns u s₀ s₁ W) (κ : S) (j : Fin 2) {s : ℝ} (hs : s ∈ Ico s₀ s₁) :
    HasDerivWithinAt (column W κ j) (turnBy (L.generator u s κ) (column W κ j s)) (Ici s) s := by
  have h := hasDerivWithinAt_pi.2 fun i => hW.deriv s hs κ i j
  exact ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℂ).symm : (Fin 2 → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin 2)).hasFDerivAt.comp_hasDerivWithinAt s h

omit [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [BorelSpace S] in
lemma Lasers.Turns.continuousOn_column (hW : L.Turns u s₀ s₁ W) (κ : S) (j : Fin 2) : ContinuousOn (column W κ j) (Icc s₀ s₁) :=
  (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => hW.cont κ i j)

variable (hH : L.Hermitian) (z : ∀ i s, L.strength i i s = 0)
include hH z

omit [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] in
lemma re_inner_generator (s : ℝ) (κ : S) (y : EuclideanSpace ℂ (Fin 2)) : (⟪y, turnBy (L.generator u s κ) y⟫_ℂ).re = 0 := by
  refine re_inner_turnBy (fun i => by simp only [Lasers.generator, z, zero_mul]) ?_ y
  have h := hH 0 1 s (u κ)
  simp only [Lasers.generator]
  rw [← mul_assoc, map_mul, h, conj_ph, ← mul_assoc]; congr 2; ring

omit [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [BorelSpace S] in
/-- The columns keep their length. -/
lemma Lasers.Turns.norm_column_le (hW : L.Turns u s₀ s₁ W) (W0 : ∀ κ, W s₀ κ = 1) (κ : S) (j : Fin 2) {s : ℝ} (hs : s ∈ Icc s₀ s₁) : ‖column W κ j s‖ ≤ 1 := by
  have h := norm_le_of_turn (q := 0) hs.1 ((hW.continuousOn_column κ j).mono (Icc_subset_Icc_right hs.2)) (fun r hr => hW.hasDerivWithinAt_column κ j ⟨hr.1, hr.2.trans_le hs.2⟩)
    le_rfl fun r _ => by rw [re_inner_generator hH z]; simp
  have n0 : ‖column W κ j s₀‖ = 1 := by
    rw [column, EuclideanSpace.norm_eq]
    simp only [W0, Fin.sum_univ_two]
    fin_cases j <;> simp [Matrix.one_apply]
  rw [n0] at h; simpa using h

omit [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [BorelSpace S] in
/-- **How fast the matrix of a pulse changes with the momentum.** The strength is at most `a`, the beam has the strength and the slope `b` and `g`, and the detuning the slope `w`. The matrix
then has the slope `(s₁ - s₀) a (g + b τ w)` for a pulse within the time `τ`. -/
theorem Lasers.Turns.sloped (hW : L.Turns u s₀ s₁ W) (W0 : ∀ κ, W s₀ κ = 1) (hs : s₀ ≤ s₁) {a b g w τ : ℝ} (ha : ∀ i k s, ‖L.strength i k s‖ ≤ a) (hb : ∀ i k v, ‖L.profile i k v‖ ≤ b)
    (g0 : 0 ≤ g) (hg : ∀ i k κ κ', ‖L.profile i k (u κ) - L.profile i k (u κ')‖ ≤ g * ‖κ - κ'‖) (w0 : 0 ≤ w)
    (hw : ∀ i k κ κ', |(L.energy i κ - L.energy k κ) - (L.energy i κ' - L.energy k κ')| ≤ w * ‖κ - κ'‖) (hτ : ∀ s ∈ Icc s₀ s₁, |s| ≤ τ) :
    Sloped W s₀ s₁ ((s₁ - s₀) * (a * (g + b * τ * w))) := by
  have a0 : 0 ≤ a := (norm_nonneg _).trans (ha 0 0 0)
  have b0 : 0 ≤ b := (norm_nonneg _).trans (hb 0 0 0)
  have τ0 : 0 ≤ τ := (abs_nonneg _).trans (hτ s₀ (left_mem_Icc.2 hs))
  have ent : ∀ (y : EuclideanSpace ℂ (Fin 2)) i, ‖y i‖ ≤ ‖y‖ := fun y i => PiLp.norm_apply_le y i
  -- the change of the generator
  have ch : ∀ s ∈ Icc s₀ s₁, ∀ κ κ' i k, ‖L.generator u s κ i k - L.generator u s κ' i k‖ ≤ a * (g + b * τ * w) * ‖κ - κ'‖ := fun s hs κ κ' i k => by
    have e : L.generator u s κ i k - L.generator u s κ' i k = L.strength i k s * ((L.profile i k (u κ) - L.profile i k (u κ')) * ph (s * (L.energy i κ - L.energy k κ)) +
        L.profile i k (u κ') * (ph (s * (L.energy i κ - L.energy k κ)) - ph (s * (L.energy i κ' - L.energy k κ')))) := by simp only [Lasers.generator]; ring
    rw [e, norm_mul, mul_assoc]
    refine mul_le_mul (ha i k s) ?_ (norm_nonneg _) a0
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_ph, mul_one, norm_mul, add_mul]
    refine add_le_add (hg i k κ κ') ?_
    have h2 := norm_ph_sub_le (s * (L.energy i κ - L.energy k κ)) (s * (L.energy i κ' - L.energy k κ'))
    rw [← mul_sub, abs_mul] at h2
    calc _ ≤ b * (τ * (w * ‖κ - κ'‖)) := mul_le_mul (hb _ _ _) (h2.trans (mul_le_mul (hτ s hs) (hw i k κ κ') (abs_nonneg _) τ0)) (norm_nonneg _) b0
      _ = _ := by ring
  refine ⟨fun s hs κ i j => (ent (column W κ j s) i).trans (hW.norm_column_le hH z W0 κ j hs), fun s hs κ κ' i j => ?_, by have := sub_nonneg.2 hs; positivity⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = a * (g + b * τ * w) * ‖κ - κ'‖ := ⟨_, rfl⟩
  have Q0 : 0 ≤ Q := by rw [hQ]; positivity
  have h := norm_le_of_turn (q := Q) (d := fun s => column W κ j s - column W κ' j s) hs.1 (((hW.continuousOn_column κ j).sub (hW.continuousOn_column κ' j)).mono (Icc_subset_Icc_right hs.2))
    (fun r hr => (hW.hasDerivWithinAt_column κ j ⟨hr.1, hr.2.trans_le hs.2⟩).sub (hW.hasDerivWithinAt_column κ' j ⟨hr.1, hr.2.trans_le hs.2⟩)) Q0 fun r hr => ?_
  · have h3 : column W κ j s₀ - column W κ' j s₀ = 0 := by simp only [column, W0, sub_self]
    rw [h3, norm_zero, zero_add] at h
    refine ((ent (column W κ j s - column W κ' j s) i).trans h).trans ?_
    have : (s - s₀) * Q ≤ (s₁ - s₀) * Q := mul_le_mul_of_nonneg_right (by linarith [hs.2]) Q0
    exact this.trans_eq (by rw [hQ]; ring)
  · have hr' : r ∈ Icc s₀ s₁ := ⟨hr.1, hr.2.le.trans hs.2⟩
    have e : turnBy (L.generator u r κ) (column W κ j r) - turnBy (L.generator u r κ') (column W κ' j r) = turnBy (L.generator u r κ) (column W κ j r - column W κ' j r) +
        turnBy (fun i k => L.generator u r κ i k - L.generator u r κ' i k) (column W κ' j r) := by
      ext i
      simp only [turnBy, Fin.sum_univ_two, PiLp.sub_apply, PiLp.add_apply]
      ring
    rw [e, inner_add_right, Complex.add_re, re_inner_generator hH z, zero_add]
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (norm_turnBy_le (fun i => by simp only [Lasers.generator, z, zero_mul, sub_zero]) Q0 (fun i k => by rw [hQ]; exact ch r hr' κ κ' i k) _).trans ?_
    exact mul_le_of_le_one_right Q0 (hW.norm_column_le hH z W0 κ' j hr')

end Column

/-! ## C. Two atoms -/

section Pair

variable {S₁ S₂ : Type*} [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁] [BorelSpace S₁]
  [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂] [MeasurableSpace S₂] [BorelSpace S₂]

omit [FiniteDimensional ℝ S] [BorelSpace S] in
/-- A beam that acts on one part of the place only. -/
lemma WaveSum.lift {S' : Type*} [NormedAddCommGroup S'] [InnerProductSpace ℝ S'] [FiniteDimensional ℝ S'] [MeasurableSpace S'] [BorelSpace S'] {g : S → ℂ} {m n : ℝ} (h : WaveSum g m n)
    {p : S' → S} {q : S → S'} (mp : Measurable p) (mq : Measurable q) (nq : ∀ η, ‖q η‖ = ‖η‖) (pq : ∀ η, p (q η) = η) (ip : ∀ η x, ⟪q η, x⟫_ℝ = ⟪η, p x⟫_ℝ) :
    WaveSum (fun x => g (p x)) m n := by
  obtain ⟨μ, G, sf, iG, i1, i2, h1, h2, rep⟩ := h
  have hp : MeasurePreserving p (μ.map q) μ := ⟨mp, by rw [Measure.map_map mp mq, show p ∘ q = id from funext pq, Measure.map_id]⟩
  have aG : AEStronglyMeasurable (fun η => G (p η)) (μ.map q) := iG.aestronglyMeasurable.comp_measurePreserving hp
  have a1 : AEStronglyMeasurable (fun η => ‖G (p η)‖ * (1 + ‖η‖)) (μ.map q) := aG.norm.mul (by fun_prop : Continuous fun η : S' => 1 + ‖η‖).aestronglyMeasurable
  have a2 : AEStronglyMeasurable (fun η => ‖G (p η)‖ * ‖η‖ ^ 2) (μ.map q) := aG.norm.mul (by fun_prop : Continuous fun η : S' => ‖η‖ ^ 2).aestronglyMeasurable
  refine ⟨μ.map q, fun η => G (p η), inferInstance, hp.integrable_comp_of_integrable iG, (integrable_map_measure a1 mq.aemeasurable).2 (by simpa only [Function.comp_def, pq, nq] using i1),
    (integrable_map_measure a2 mq.aemeasurable).2 (by simpa only [Function.comp_def, pq, nq] using i2), ?_, ?_, fun x => ?_⟩
  · rw [integral_map mq.aemeasurable a1]; simpa only [pq, nq] using h1
  · rw [integral_map mq.aemeasurable a2]; simpa only [pq, nq] using h2
  · have c : Continuous fun η : S' => ph ⟪η, x⟫_ℝ := by unfold ph; fun_prop
    have k := integral_map mq.aemeasurable (aG.mul c.aestronglyMeasurable)
    simp only [Pi.mul_apply, pq, ip] at k
    exact (rep _).trans k.symm

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]

/-- **The two atoms of a pair in their own beams.** The strengths of the lasers add up, and the rest is that of the worse atom. -/
theorem pairLasers_rated {L₁ : Lasers ι₁ S₁} {L₂ : Lasers ι₂ S₂} {v₁ : ι₁ → S₁ → S₁} {v₂ : ι₂ → S₂ → S₂} {a₁ a₂ m n r : ℝ} (h₁ : L₁.Rated v₁ a₁ m n r) (h₂ : L₂.Rated v₂ a₂ m n r) :
    (pairLasers L₁ L₂).Rated (fun i κ => WithLp.toLp 2 (v₁ i.1 κ.fst, v₂ i.2 κ.snd)) (a₁ + a₂) m n r := by
  obtain ⟨m1, m2⟩ := measurable_both (S₁ := S₁) (S₂ := S₂)
  have ti : ∀ (x : S₁) (y : S₂) (κ : Both S₁ S₂), ⟪(WithLp.toLp 2 (x, y) : Both S₁ S₂), κ⟫_ℝ = ⟪x, κ.fst⟫_ℝ + ⟪y, κ.snd⟫_ℝ := fun x y κ => WithLp.prod_inner_apply _ _
  have nn : ∀ κ : Both S₁ S₂, ‖κ‖ ^ 2 = ‖κ.fst‖ ^ 2 + ‖κ.snd‖ ^ 2 := fun κ => WithLp.prod_norm_sq_eq_of_L2 κ
  refine ⟨fun i s => ?_, fun i k => ?_, ⟨fun i => (WithLp.measurable_toLp 2 _).comp (((h₁.slopes.meas i.1).comp m1).prodMk ((h₂.slopes.meas i.2).comp m2)), fun i η κ => ?_⟩, h₁.r_nonneg⟩
  · have e : ∀ k : ι₁ × ι₂, ‖(pairLasers L₁ L₂).strength i k s‖ ≤ (if i.2 = k.2 then ‖L₁.strength i.1 k.1 s‖ else 0) + if i.1 = k.1 then ‖L₂.strength i.2 k.2 s‖ else 0 := fun k => by
      simp only [pairLasers]
      split_ifs <;> simp
    refine (Finset.sum_le_sum fun k _ => e k).trans ?_
    rw [Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type_right]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact add_le_add (h₁.row i.1 s) (h₂.row i.2 s)
  · by_cases h : i.2 = k.2
    · have e : (pairLasers L₁ L₂).profile i k = fun κ => L₁.profile i.1 k.1 κ.fst := funext fun κ => by simp only [pairLasers, ite_eq_left h]
      rw [e]
      refine (h₁.waves i.1 k.1).lift (p := fun κ : Both S₁ S₂ => κ.fst) (q := fun η => WithLp.toLp 2 (η, 0)) m1 ((WithLp.measurable_toLp 2 _).comp (by fun_prop)) (fun η => ?_)
        (fun η => rfl) fun η x => by rw [ti, inner_zero_left, add_zero]
      simp
    · have e : (pairLasers L₁ L₂).profile i k = fun κ => L₂.profile i.2 k.2 κ.snd := funext fun κ => by simp only [pairLasers, ite_eq_right h]
      rw [e]
      refine (h₂.waves i.2 k.2).lift (p := fun κ : Both S₁ S₂ => κ.snd) (q := fun η => WithLp.toLp 2 (0, η)) m2 ((WithLp.measurable_toLp 2 _).comp (by fun_prop)) (fun η => ?_)
        (fun η => rfl) fun η x => by rw [ti, inner_zero_left, zero_add]
      simp
  · have s1 := h₁.slopes.slope i.1 η.fst κ.fst
    have s2 := h₂.slopes.slope i.2 η.snd κ.snd
    have i1 : ⟪η, WithLp.toLp 2 (v₁ i.1 κ.fst, v₂ i.2 κ.snd)⟫_ℝ = ⟪η.fst, v₁ i.1 κ.fst⟫_ℝ + ⟪η.snd, v₂ i.2 κ.snd⟫_ℝ := WithLp.prod_inner_apply _ _
    simp only [pairLasers, i1, WithLp.sub_fst, WithLp.sub_snd]
    rw [nn, mul_add]
    refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add s1 s2))
    congr 1; ring

omit [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁] [BorelSpace S₁] [InnerProductSpace ℝ S₂]
  [FiniteDimensional ℝ S₂] [MeasurableSpace S₂] [BorelSpace S₂] in
/-- The slopes of the two matrices add up. -/
lemma Sloped.pair {W₁ : ℝ → S₁ → Matrix ι₁ ι₁ ℂ} {W₂ : ℝ → S₂ → Matrix ι₂ ι₂ ℂ} {s₀ s₁ ℓ₁ ℓ₂ : ℝ} (h₁ : Sloped W₁ s₀ s₁ ℓ₁) (h₂ : Sloped W₂ s₀ s₁ ℓ₂) :
    Sloped (fun s (κ : Both S₁ S₂) => Matrix.of fun i j : ι₁ × ι₂ => W₁ s κ.fst i.1 j.1 * W₂ s κ.snd i.2 j.2) s₀ s₁ (ℓ₁ + ℓ₂) := by
  refine ⟨fun s hs κ i j => ?_, fun s hs κ κ' i j => ?_, add_nonneg h₁.nonneg h₂.nonneg⟩
  · rw [Matrix.of_apply, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h₁.le_one s hs _ _ _)).trans (h₂.le_one s hs _ _ _)
  · have n1 : ‖κ.fst - κ'.fst‖ ≤ ‖κ - κ'‖ := by simpa using WithLp.norm_fst_le _ (κ - κ')
    have n2 : ‖κ.snd - κ'.snd‖ ≤ ‖κ - κ'‖ := by simpa using WithLp.norm_snd_le _ (κ - κ')
    have e : W₁ s κ.fst i.1 j.1 * W₂ s κ.snd i.2 j.2 - W₁ s κ'.fst i.1 j.1 * W₂ s κ'.snd i.2 j.2 =
        (W₁ s κ.fst i.1 j.1 - W₁ s κ'.fst i.1 j.1) * W₂ s κ.snd i.2 j.2 + W₁ s κ'.fst i.1 j.1 * (W₂ s κ.snd i.2 j.2 - W₂ s κ'.snd i.2 j.2) := by ring
    rw [Matrix.of_apply, Matrix.of_apply, e, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (h₂.le_one s hs _ _ _)).trans ((h₁.slope s hs _ _ _ _).trans (mul_le_mul_of_nonneg_left n1 h₁.nonneg))
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (h₁.le_one s hs _ _ _)).trans ((h₂.slope s hs _ _ _ _).trans (mul_le_mul_of_nonneg_left n2 h₂.nonneg))

end Pair

/-! ## D. The pulses of an atom -/

omit [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] in
lemma beam_hermitian (energy : Fin 2 → S → ℝ) (P : PulseShape) (s₀ : ℝ) (g : S → ℝ) (φ : ℝ) : (beam energy P s₀ g φ).Hermitian := fun i j s v => by
  simp only [beam, map_mul, Complex.conj_ofReal]
  congr 2
  fin_cases i <;> fin_cases j <;> simp [conj_ph]

omit [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] in
/-- Half of the largest Rabi frequency bounds the strengths. -/
lemma beam_row (energy : Fin 2 → S → ℝ) (P : PulseShape) (s₀ : ℝ) (g : S → ℝ) (φ : ℝ) {a : ℝ} (h : ∀ s, P.strength s ≤ 2 * a) (i : Fin 2) (s : ℝ) :
    ∑ k, ‖(beam energy P s₀ g φ).strength i k s‖ ≤ a := by
  have a0 : 0 ≤ a := by linarith [(P.nonneg 0).trans (h 0)]
  have k : ‖((if s ∈ Ico s₀ (s₀ + P.duration) then P.strength (s - s₀) / 2 else 0 : ℝ) : ℂ)‖ ≤ a := by
    rw [Complex.norm_real]
    split_ifs
    · rw [Real.norm_of_nonneg (by have := P.nonneg (s - s₀); positivity)]; linarith [h (s - s₀)]
    · simpa using a0
  rw [Fin.sum_univ_two]
  fin_cases i <;> simpa [beam, norm_ph] using k

/-- **The numbers of a flight** that don't depend on how long it takes: `a` is half of the largest Rabi frequency, `m` and `n` are the sums over the plane waves of the beams, `r` bounds
`ħ/2m`, `q` the kick `|p - p'|` of the lasers, and `w` is the least velocity at which two paths part. The mirror pulses are over at `σ`, the splitting pulses come between `ρ₀` and `ρ₁`,
and all of it within `τ`. The waves have at most the size `N` and the mean square velocity `V²`. -/
structure FlightNumbers where
  a : ℝ
  m : ℝ
  n : ℝ
  r : ℝ
  q : ℝ
  w : ℝ
  σ : ℝ
  ρ₀ : ℝ
  ρ₁ : ℝ
  τ : ℝ
  N : ℝ
  V : ℝ

/-- What the numbers say of one atom and its lasers. -/
structure FlightNumbers.Bound (F : FlightNumbers) (A : FlyingAtom) : Prop where
  mirror_le : ∀ s, A.mirror.strength s ≤ 2 * F.a
  split_le : ∀ s, A.split.strength s ≤ 2 * F.a
  mirror_waves : WaveSum (fun v => (A.mirrorProfile v : ℂ)) F.m F.n
  split_waves : WaveSum (fun v => (A.splitProfile v : ℂ)) F.m F.n
  c_le : A.c ≤ F.r
  kick_le : ‖A.p - A.p'‖ ≤ F.q
  part : F.w ≤ 2 * A.c * ‖A.p - A.p'‖
  mirror_end : A.mirror.duration ≤ F.σ
  split_start : F.ρ₀ ≤ A.mirror.duration + A.delay
  split_end : A.mirror.duration + A.delay + A.split.duration ≤ F.ρ₁

/-- The order of the times. -/
structure FlightNumbers.Ordered (F : FlightNumbers) : Prop where
  w_pos : 0 < F.w
  σ_le : F.σ ≤ F.τ
  ρ₀_nonneg : 0 ≤ F.ρ₀
  ρ_le : F.ρ₀ ≤ F.ρ₁
  ρ₁_le : F.ρ₁ ≤ F.τ

/-- The slope of the matrix of a pulse for one atom, over the duration of the pulse. -/
def FlightNumbers.steep (F : FlightNumbers) : ℝ := F.a * (2 * F.r * F.m + F.m * F.τ * (2 * F.r * F.q))

namespace FlyingAtom

variable {A : FlyingAtom} {F : FlightNumbers}

lemma energy_slope (i : Fin 2) (η κ : Space3) : A.energy i κ - A.energy i (κ - η) - ⟪η, A.velocity i κ⟫_ℝ = -(A.c * ‖η‖ ^ 2) := by
  have e : κ - η + A.site i = (κ + A.site i) - η := by abel
  simp only [energy, kinetic, velocity]
  rw [e, norm_sub_sq_real, inner_smul_right, real_inner_comm]
  ring

lemma slopes (h : F.Bound A) (i : Fin 2) (η κ : Space3) : |A.energy i κ - A.energy i (κ - η) - ⟪η, A.velocity i κ⟫_ℝ| ≤ F.r * ‖η‖ ^ 2 := by
  have := A.c_pos
  rw [energy_slope, abs_neg, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right h.c_le (sq_nonneg _)

lemma mirror_rated (h : F.Bound A) : A.mirrorLaser.Rated A.velocity F.a F.m F.n F.r :=
  ⟨beam_row _ _ _ _ _ h.mirror_le, fun _ _ => h.mirror_waves, ⟨fun i => (A.continuous_velocity i).measurable, slopes h⟩, A.c_pos.le.trans h.c_le⟩

lemma split_rated (h : F.Bound A) (φ : ℝ) : (A.splitLaser φ).Rated A.velocity F.a F.m F.n F.r :=
  ⟨beam_row _ _ _ _ _ h.split_le, fun _ _ => h.split_waves, ⟨fun i => (A.continuous_velocity i).measurable, slopes h⟩, A.c_pos.le.trans h.c_le⟩

lemma velocity_sub (i : Fin 2) (κ κ' : Space3) : A.velocity i κ - A.velocity i κ' = (2 * A.c) • (κ - κ') := by simp only [velocity]; module

lemma detuning_slope (h : F.Bound A) (i k : Fin 2) (κ κ' : Space3) :
    |(A.energy i κ - A.energy k κ) - (A.energy i κ' - A.energy k κ')| ≤ 2 * F.r * F.q * ‖κ - κ'‖ := by
  have c0 := A.c_pos
  have r0 : 0 ≤ F.r := c0.le.trans h.c_le
  have q0 : 0 ≤ F.q := (norm_nonneg _).trans h.kick_le
  have e1 : (A.energy 0 κ - A.energy 1 κ) - (A.energy 0 κ' - A.energy 1 κ') = ⟪κ - κ', (2 * A.c) • (A.p - A.p')⟫_ℝ := by
    have a1 := A.detuning_eq κ
    have a2 := A.detuning_eq κ'
    simp only [detuning] at a1 a2
    rw [a1, a2, inner_sub_left]; ring
  have k1 : |(A.energy 0 κ - A.energy 1 κ) - (A.energy 0 κ' - A.energy 1 κ')| ≤ 2 * F.r * F.q * ‖κ - κ'‖ := by
    rw [e1]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_comm]
    have := h.c_le
    have := h.kick_le
    gcongr
  have z : 0 ≤ 2 * F.r * F.q * ‖κ - κ'‖ := by positivity
  fin_cases i <;> fin_cases k
  · simpa using z
  · exact k1
  · change |(A.energy 1 κ - A.energy 0 κ) - (A.energy 1 κ' - A.energy 0 κ')| ≤ _
    rw [← abs_neg]
    exact (le_of_eq (by congr 1; ring)).trans k1
  · simpa using z

/-- A profile at a place that moves with twice `c` times the momentum. -/
lemma profile_slope (h : F.Bound A) {g : Space3 → ℝ} (hg : WaveSum (fun v => (g v : ℂ)) F.m F.n) {u : Space3 → Space3} (hu : ∀ κ κ', u κ - u κ' = (2 * A.c) • (κ - κ')) (κ κ' : Space3) :
    ‖(g (u κ) : ℂ) - g (u κ')‖ ≤ 2 * F.r * F.m * ‖κ - κ'‖ := by
  have c0 := A.c_pos
  have m0 : 0 ≤ F.m := (norm_nonneg _).trans (hg.bounds.1 0)
  refine (hg.bounds.2 (u κ) (u κ')).trans ?_
  rw [hu, norm_smul, Real.norm_of_nonneg (by positivity)]
  have := h.c_le
  calc _ = 2 * A.c * F.m * ‖κ - κ'‖ := by ring
    _ ≤ _ := by gcongr

/-- **The slope of the mirror pulse.** -/
theorem mirror_sloped (h : F.Bound A) (o : F.Ordered) (j : Fin 2) : Sloped (A.mirrorTurn j) 0 F.σ (F.σ * F.steep) := by
  have r0 : 0 ≤ F.r := A.c_pos.le.trans h.c_le
  have q0 : 0 ≤ F.q := (norm_nonneg _).trans h.kick_le
  have m0 : 0 ≤ F.m := (norm_nonneg _).trans (h.mirror_waves.bounds.1 0)
  have k := (A.mirror_turns j 0 F.σ).sloped (beam_hermitian _ _ _ _ _) (beam_diagonal _ _ _ _ _) (fun κ => beamMatrix_start _ le_rfl κ) (A.mirror.duration_nonneg.trans h.mirror_end)
    (a := F.a) (b := F.m) (g := 2 * F.r * F.m) (w := 2 * F.r * F.q) (τ := F.τ) (fun i k s => (Finset.single_le_sum (f := fun k => ‖A.mirrorLaser.strength i k s‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ k)).trans
      ((mirror_rated h).row i s)) (fun _ _ v => h.mirror_waves.bounds.1 v) (by positivity) (fun _ _ κ κ' => profile_slope h h.mirror_waves (velocity_sub j) κ κ') (by positivity)
    (fun i k κ κ' => detuning_slope h i k κ κ') fun s hs => by rw [abs_of_nonneg hs.1]; exact hs.2.trans o.σ_le
  rw [sub_zero] at k
  exact k

/-- **The slope of the splitting pulse.** -/
theorem split_sloped (h : F.Bound A) (o : F.Ordered) (φ : ℝ) (c : Fin 2 × Fin 2) : Sloped (A.splitTurn φ c) F.ρ₀ F.ρ₁ ((F.ρ₁ - F.ρ₀) * F.steep) := by
  have r0 : 0 ≤ F.r := A.c_pos.le.trans h.c_le
  have q0 : 0 ≤ F.q := (norm_nonneg _).trans h.kick_le
  have m0 : 0 ≤ F.m := (norm_nonneg _).trans (h.mirror_waves.bounds.1 0)
  exact (A.split_turns φ c F.ρ₀ F.ρ₁).sloped (beam_hermitian _ _ _ _ _) (beam_diagonal _ _ _ _ _) (fun κ => beamMatrix_start _ h.split_start κ) o.ρ_le
    (a := F.a) (b := F.m) (g := 2 * F.r * F.m) (w := 2 * F.r * F.q) (τ := F.τ) (fun i k s => (Finset.single_le_sum (f := fun k => ‖(A.splitLaser φ).strength i k s‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ k)).trans
      ((split_rated h φ).row i s)) (fun _ _ v => h.split_waves.bounds.1 v) (by positivity)
    (fun _ _ κ κ' => profile_slope h h.split_waves (u := fun κ => (1 / 2 : ℝ) • (A.velocity c.1 κ + A.velocity c.2 κ)) (fun κ κ' => by simp only [velocity]; module) κ κ') (by positivity)
    (fun i k κ κ' => detuning_slope h i k κ κ') fun s hs => by rw [abs_of_nonneg (o.ρ₀_nonneg.trans hs.1)]; exact hs.2.trans o.ρ₁_le

end FlyingAtom

end PhyslibColdAtoms.Scattering
