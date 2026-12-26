/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.PlaceOfMomentum

/-!
# What a laser pulse with a profile does to a flying atom

## Overview

The equation of motion of an atom with a few momentum states in a laser beam whose strength depends on the place: `a_i' = -i ∑_j λ_ij(s) e^{isE_i} g_ij(x/T) e^{-isE_j} a_j`, for
the amplitudes without their free phases. The place `x` is an operator here, and doesn't commute with the energies. For a long flight the pulse still acts on each
momentum by itself, with the strength of the beam at the place of this momentum.

## Key results

* `Lasers`, `Lasers.push` : the lasers and the right side of the equation of motion.
* `Lasers.Moves` : **a solution of the equation of motion** during a pulse.
* `Lasers.Turns` : the same for an atom at a known place, a matrix for each momentum.
* `hasDerivWithinAt_branchSum` : the matrices nearly solve the equation of motion, up to `Lasers.placeError`.
* `Lasers.Moves.tendsto_branches` : **the solution tends to what the matrices give**, uniformly during the pulse. The atom may consist of several parts with other
  phases, and each part sees the beam at its own place.

## Hypotheses

Finitely many momentum states. The energies and the profiles are continuous, and the strengths and the profiles are bounded (`Lasers.Regular`). A beam is as wide as a fixed part
of the distance that the atoms fly.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [MeasurableSpace S] [BorelSpace S] {ι : Type*} [Fintype ι]

/-! ## A. The equation of motion -/

/-- **The lasers.** `energy i κ` is the energy over `ħ` of the state `i` for the momentum `κ`. The pulse takes the state `j` to the state `i` with the strength
`strength i j s` at the time `s`, times `profile i j v` at the place `x = vT`, where `T` is the time since the collision. -/
structure Lasers (ι S : Type*) where
  energy : ι → S → ℝ
  strength : ι → ι → ℝ → ℂ
  profile : ι → ι → S → ℂ

/-- What is needed of the lasers: continuous energies, continuous profiles, and bounds. -/
structure Lasers.Regular (L : Lasers ι S) (A B : ℝ) : Prop where
  energy : ∀ i, Continuous (L.energy i)
  profile : ∀ i j, Continuous (L.profile i j)
  strength_le : ∀ i j s, ‖L.strength i j s‖ ≤ A
  profile_le : ∀ i j v, ‖L.profile i j v‖ ≤ B

namespace Lasers

variable (L : Lasers ι S)

/-- The right side of the Schrödinger equation of an atom in the beam, for the amplitudes without their free phases `e^{-isE}`:
`a_i' = -i ∑_j λ_ij(s) e^{isE_i} g_ij(x/T) e^{-isE_j} a_j`. -/
noncomputable def push (T s : ℝ) (a : ι → Packet S) (i : ι) : Packet S :=
  -Complex.I • ∑ j, L.strength i j s • mult (fun κ => ph (s * L.energy i κ)) (atPlace (L.profile i j) T (mult (fun κ => ph (-(s * L.energy j κ))) (a j)))

/-- **An atom in the beam** from the time `s₀` to the time `s₁`. The derivative is from the right, since a laser may be switched on and off at once. -/
structure Moves (T s₀ s₁ : ℝ) (a : ℝ → ι → Packet S) : Prop where
  cont : ContinuousOn a (Icc s₀ s₁)
  deriv : ∀ s ∈ Ico s₀ s₁, HasDerivWithinAt a (L.push T s (a s)) (Ici s) s

/-- **The same for an atom at a known place**: a matrix for each momentum `κ`, for the atom at the place `u κ`. -/
structure Turns [DecidableEq ι] (u : S → S) (s₀ s₁ : ℝ) (W : ℝ → S → Matrix ι ι ℂ) : Prop where
  meas : ∀ s i j, Measurable fun κ => W s κ i j
  bdd : ∃ C, ∀ s ∈ Icc s₀ s₁, ∀ κ i j, ‖W s κ i j‖ ≤ C
  cont : ∀ κ i j, ContinuousOn (fun s => W s κ i j) (Icc s₀ s₁)
  deriv : ∀ s ∈ Ico s₀ s₁, ∀ κ i j, HasDerivWithinAt (fun s => W s κ i j)
    (-Complex.I * ∑ k, L.strength i k s * (L.profile i k (u κ) * ph (s * (L.energy i κ - L.energy k κ))) * W s κ k j) (Ici s) s

variable {L} {A B : ℝ} (hL : L.Regular A B)

include hL in
lemma norm_push_le (hA : 0 ≤ A) (T s : ℝ) (a : ι → Packet S) : ‖L.push T s a‖ ≤ Fintype.card ι * (A * B) * ‖a‖ := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · simp [Subsingleton.elim (L.push T s a) 0]
  have hB : 0 ≤ B := (norm_nonneg _).trans (hL.profile_le i₀ i₀ 0)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [push, norm_smul, norm_neg, Complex.norm_I, one_mul]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (A * B * ‖a‖) fun j _ => ?_).trans_eq (by rw [nsmul_eq_mul, Finset.card_univ]; ring))
  have mE : ∀ i, Measurable fun κ => s * L.energy i κ := fun i => (hL.energy i).measurable.const_mul s
  rw [norm_smul, norm_mult_ph (mE i), mul_assoc]
  refine mul_le_mul (hL.strength_le i j s) ?_ (norm_nonneg _) hA
  refine (norm_atPlace_le (hL.profile i j).measurable (hL.profile_le i j) T _).trans (mul_le_mul_of_nonneg_left ?_ hB)
  rw [norm_mult_ph (θ := fun κ => -(s * L.energy j κ)) (mE j).neg]
  exact norm_le_pi_norm a j

lemma push_sub (T s : ℝ) (a b : ι → Packet S) : L.push T s a - L.push T s b = L.push T s (a - b) := by
  funext i
  simp only [Pi.sub_apply, push, ← smul_sub, ← Finset.sum_sub_distrib, map_sub]

end Lasers

/-! ## B. Limits that hold for all times of a pulse at once -/

/-- Bounded linear maps that fall to zero on each vector do so for all vectors of a compact path at once. -/
lemma eventually_small_on_path {V V' : Type*} [NormedAddCommGroup V] [NormedAddCommGroup V'] {D : ℕ → V →+ V'} {C : ℝ}
    (hC : ∀ n v, ‖D n v‖ ≤ C * ‖v‖) (h : ∀ v, Tendsto (fun n => ‖D n v‖) atTop (𝓝 0)) {γ : ℝ → V} {a b : ℝ} (hγ : ContinuousOn γ (Icc a b)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s ∈ Icc a b, ‖D n (γ s)‖ ≤ ε := by
  have K : IsCompact (γ '' Icc a b) := isCompact_Icc.image_of_continuousOn hγ
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, C * δ ≤ ε / 2 := by
    refine ⟨ε / (2 * (|C| + 1)), by positivity, ?_⟩
    have : C * (ε / (2 * (|C| + 1))) ≤ (|C| + 1) * (ε / (2 * (|C| + 1))) := mul_le_mul_of_nonneg_right ((le_abs_self C).trans (by linarith)) (by positivity)
    refine this.trans_eq ?_
    field_simp
  obtain ⟨t, -, ft, ht⟩ := K.finite_cover_balls hδ
  have h1 : ∀ᶠ n in atTop, ∀ v ∈ t, ‖D n v‖ < ε / 2 := (eventually_all_finite ft).2 fun v _ => (h v).eventually_lt_const (by positivity)
  filter_upwards [h1] with n hn s hs
  obtain ⟨v, hv, hsv⟩ := mem_iUnion₂.1 (ht (mem_image_of_mem γ hs))
  have e : D n (γ s) = D n (γ s - v) + D n v := by rw [← map_add, sub_add_cancel]
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h2 := hC n (γ s - v)
  have h3 : ‖γ s - v‖ ≤ δ := by rw [← dist_eq_norm]; exact (Metric.mem_ball.1 hsv).le
  have h4 : 0 ≤ C ∨ C < 0 := le_or_gt 0 C
  have h5 : C * ‖γ s - v‖ ≤ ε / 2 := by
    rcases h4 with h4 | h4
    · exact (mul_le_mul_of_nonneg_left h3 h4).trans hδ'
    · exact (mul_nonpos_of_nonpos_of_nonneg h4.le (norm_nonneg _)).trans (by positivity)
  linarith [hn v hv]

/-- The bound of Grönwall's lemma falls to zero with its two small numbers. -/
lemma gronwall_small {K x : ℝ} (hK : 0 < K) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ y ∈ Icc 0 x, gronwallBound δ K δ y ≤ ε := by
  have h0 : 0 < Real.exp (K * x) * (1 + 1 / K) := by positivity
  refine ⟨ε / (Real.exp (K * x) * (1 + 1 / K)), by positivity, fun y hy => ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ε / (Real.exp (K * x) * (1 + 1 / K)) := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; positivity
  have h1 : Real.exp (K * y) ≤ Real.exp (K * x) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hy.2 hK.le)
  rw [← hδ, gronwallBound_of_K_ne_0 hK.ne']
  calc δ * Real.exp (K * y) + δ / K * (Real.exp (K * y) - 1) ≤ δ * Real.exp (K * x) + δ / K * Real.exp (K * x) := by
        refine add_le_add (mul_le_mul_of_nonneg_left h1 δ0.le) (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    _ = ε := by rw [hδ]; field_simp

/-! ## C. The amplitudes of an atom at a known place -/

section Turns

variable [DecidableEq ι] {L : Lasers ι S} {A B : ℝ} {u : S → S} {s₀ s₁ : ℝ} {W : ℝ → S → Matrix ι ι ℂ}

/-- The amplitudes after the matrix. -/
noncomputable def turned (W : S → Matrix ι ι ℂ) (F : ι → Packet S) (i : ι) : Packet S := ∑ j, mult (fun κ => W κ i j) (F j)

namespace Lasers.Turns

variable (h : L.Turns u s₀ s₁ W)
include h

omit [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [BorelSpace S] in
lemma tame {s : ℝ} (hs : s ∈ Icc s₀ s₁) (i j : ι) : Tame fun κ => W s κ i j := ⟨h.meas s i j, h.bdd.imp fun _ hC κ => hC s hs κ i j⟩

lemma continuousOn_turned (F : ι → Packet S) : ContinuousOn (fun s => turned (W s) F) (Icc s₀ s₁) := by
  obtain ⟨C, hC⟩ := h.bdd
  refine continuousOn_pi.2 fun i => continuousOn_finsetSum _ fun j _ => fun s hs => ?_
  exact tendsto_mult (Eventually.of_forall fun s => h.meas s i j) (C := C) (eventually_mem_nhdsWithin.mono fun s hs κ => hC s hs κ i j) (h.tame hs i j)
    (fun κ => h.cont κ i j s hs) (F j)

/-- The same with the free phases. -/
lemma continuousOn_phase_turned (cE : ∀ i, Continuous (L.energy i)) (F : ι → Packet S) (k : ι) :
    ContinuousOn (fun s => mult (fun κ => ph (-(s * L.energy k κ))) (turned (W s) F k)) (Icc s₀ s₁) := by
  obtain ⟨C, hC⟩ := h.bdd
  have mE : ∀ s : ℝ, Tame fun κ => ph (-(s * L.energy k κ)) := fun s => tame_ph (θ := fun κ => -(s * L.energy k κ)) ((cE k).measurable.const_mul s).neg
  have e : EqOn (fun s => mult (fun κ => ph (-(s * L.energy k κ))) (turned (W s) F k)) (fun s => ∑ j, mult (fun κ => ph (-(s * L.energy k κ)) * W s κ k j) (F j)) (Icc s₀ s₁) :=
    fun s hs => by
      simp only [turned, map_sum]
      exact Finset.sum_congr rfl fun j _ => mult_mult (mE s) (h.tame hs k j) _
  refine ContinuousOn.congr ?_ e
  have cp : Continuous ph := by unfold ph; fun_prop
  refine continuousOn_finsetSum _ fun j _ => fun s hs => ?_
  exact tendsto_mult (m := fun s κ => ph (-(s * L.energy k κ)) * W s κ k j) (Eventually.of_forall fun s => (mE s).meas.mul (h.meas s k j)) (C := C) (eventually_mem_nhdsWithin.mono fun s hs κ => by
      rw [norm_mul, norm_ph, one_mul]; exact hC s hs κ k j) ((mE s).mul (h.tame hs k j))
    (fun κ => ((cp.comp (by fun_prop : Continuous fun s => -(s * L.energy k κ))).continuousWithinAt).mul (h.cont κ k j s hs)) (F j)

omit [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [BorelSpace S] [MeasurableSpace S] [DecidableEq ι] h in
/-- The rate at which the matrix changes. -/
lemma norm_rate_le (hL : L.Regular A B) (hA : 0 ≤ A) {C : ℝ} (hC : ∀ s ∈ Icc s₀ s₁, ∀ κ i j, ‖W s κ i j‖ ≤ C) {s : ℝ} (hs : s ∈ Icc s₀ s₁) (κ : S) (i j : ι) :
    ‖-Complex.I * ∑ k, L.strength i k s * (L.profile i k (u κ) * ph (s * (L.energy i κ - L.energy k κ))) * W s κ k j‖ ≤ Fintype.card ι * (A * B * C) := by
  rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (A * B * C) fun k _ => ?_).trans_eq (by rw [nsmul_eq_mul, Finset.card_univ]))
  have hB : 0 ≤ B := (norm_nonneg _).trans (hL.profile_le i i 0)
  rw [norm_mul, norm_mul, norm_mul, norm_ph, mul_one]
  exact mul_le_mul (mul_le_mul (hL.strength_le i k s) (hL.profile_le i k (u κ)) (norm_nonneg _) hA) (hC s hs κ k j) (norm_nonneg _) (mul_nonneg hA hB)

/-- **The amplitudes follow the matrix in time.** -/
theorem hasDerivWithinAt_turned (hL : L.Regular A B) (hA : 0 ≤ A) (cu : Measurable u) (F : ι → Packet S) {s : ℝ} (hs : s ∈ Ico s₀ s₁) (i : ι) :
    HasDerivWithinAt (fun s => turned (W s) F i)
      (-Complex.I • ∑ k, L.strength i k s • mult (fun κ => L.profile i k (u κ) * ph (s * (L.energy i κ - L.energy k κ))) (turned (W s) F k)) (Ici s) s := by
  obtain ⟨C, hC⟩ := h.bdd
  have hs' : s ∈ Icc s₀ s₁ := Ico_subset_Icc_self hs
  have tQ : ∀ k, Tame fun κ => L.profile i k (u κ) * ph (s * (L.energy i κ - L.energy k κ)) := fun k =>
    Tame.mul (Tame.comp ⟨(hL.profile i k).measurable, B, hL.profile_le i k⟩ cu) (tame_ph (((hL.energy i).sub (hL.energy k)).measurable.const_mul s))
  obtain ⟨R, hR⟩ : ∃ R : ι → S → ℂ, R = fun j κ => -Complex.I * ∑ k, L.strength i k s * (L.profile i k (u κ) * ph (s * (L.energy i κ - L.energy k κ))) * W s κ k j :=
    ⟨_, rfl⟩
  have mR : ∀ j, Tame (R j) := fun j => ⟨by
    rw [hR]
    exact (Finset.measurable_sum _ fun k _ => ((tQ k).meas.const_mul _).mul (h.meas s k j)).const_mul _, _, fun κ => by rw [hR]; exact norm_rate_le hL hA hC hs' κ i j⟩
  -- each entry
  have key : ∀ j, HasDerivWithinAt (fun s => mult (fun κ => W s κ i j) (F j)) (mult (R j) (F j)) (Ici s) s := fun j => by
    rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left]
    have ev : ∀ᶠ r in 𝓝[>] s, r ∈ Ioc s s₁ := Ioc_mem_nhdsGT hs.2
    have hr : ∀ r ∈ Ioc s s₁, r ∈ Icc s₀ s₁ := fun r hr => ⟨hs.1.trans hr.1.le, hr.2⟩
    have k1 := tendsto_mult (l := 𝓝[>] s) (m := fun r κ => ((r - s)⁻¹ : ℝ) * (W r κ i j - W s κ i j)) (m₀ := R j) (C := Fintype.card ι * (A * B * C))
      (Eventually.of_forall fun r => ((h.meas r i j).sub (h.meas s i j)).const_mul _) (ev.mono fun r hrr κ => ?_) (mR j) (fun κ => ?_) (F j)
    · refine k1.congr' (ev.mono fun r hrr => ?_)
      have t1 := h.tame (hr r hrr) i j
      have t2 := h.tame hs' i j
      rw [slope_def_module, mult_sub_mult t1 t2]
      refine Lp.ext ?_
      filter_upwards [coeFn_mult (Tame.mul (tame_const (((r - s)⁻¹ : ℝ) : ℂ)) (t1.sub t2)) (F j), coeFn_mult (t1.sub t2) (F j),
        Lp.coeFn_smul ((r - s)⁻¹ : ℝ) (mult (fun κ => W r κ i j - W s κ i j) (F j))] with x h1 h2 h3
      rw [h1, h3, Pi.smul_apply, h2, Complex.real_smul]; ring
    · have m := norm_image_sub_le_of_norm_deriv_right_le_segment (a := s) (b := s₁) ((h.cont κ i j).mono (Icc_subset_Icc_left hs.1))
        (fun x hx => h.deriv x ⟨hs.1.trans hx.1, hx.2⟩ κ i j) (C := Fintype.card ι * (A * B * C))
        (fun x hx => norm_rate_le hL hA hC ⟨hs.1.trans hx.1, hx.2.le⟩ κ i j) r ⟨hrr.1.le, hrr.2⟩
      have p : 0 < r - s := sub_pos.2 hrr.1
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ p, mul_comm (r - s)]
      exact m
    · have d := (hasDerivWithinAt_iff_tendsto_slope.1 (h.deriv s hs κ i j))
      rw [Ici_sdiff_left] at d
      rw [hR]
      refine d.congr fun r => ?_
      rw [slope_def_module, Complex.real_smul]
  have sum := HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ => key j
  refine sum.congr_deriv ?_
  -- the sums in the other order
  have e : ∀ j, mult (R j) (F j) = -Complex.I • ∑ k, L.strength i k s • mult (fun κ => L.profile i k (u κ) * ph (s * (L.energy i κ - L.energy k κ))) (mult (fun κ => W s κ k j) (F j)) := fun j => by
    refine Lp.ext ?_
    have c1 := Lp.coeFn_smul (-Complex.I) (∑ k, L.strength i k s • mult (fun κ => L.profile i k (u κ) * ph (s * (L.energy i κ - L.energy k κ))) (mult (fun κ => W s κ k j) (F j)))
    have c2 := Lp.coeFn_finsetSum (s := Finset.univ) (f := fun k => L.strength i k s • mult (fun κ => L.profile i k (u κ) * ph (s * (L.energy i κ - L.energy k κ))) (mult (fun κ => W s κ k j) (F j)))
    have c3 := ae_all_iff.2 fun k => Lp.coeFn_smul (L.strength i k s) (mult (fun κ => L.profile i k (u κ) * ph (s * (L.energy i κ - L.energy k κ))) (mult (fun κ => W s κ k j) (F j)))
    have c4 := ae_all_iff.2 fun k => coeFn_mult (tQ k) (mult (fun κ => W s κ k j) (F j))
    have c5 := ae_all_iff.2 fun k => coeFn_mult (h.tame hs' k j) (F j)
    filter_upwards [coeFn_mult (mR j) (F j), c1, c2, c3, c4, c5] with x h0 h1 h2 h3 h4 h5
    rw [h0, h1, Pi.smul_apply, h2, Finset.sum_apply]
    simp only [h3, Pi.smul_apply, h4, h5, smul_eq_mul, hR]
    rw [mul_assoc, Finset.sum_mul]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => by ring)
  simp only [e, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.smul_sum, turned, map_sum]

end Lasers.Turns

/-! ## D. An atom that is at several places -/

section Branches

variable {β : Type*} [Fintype β]

/-- The sum of several packets, each with its own fast phase. -/
noncomputable def branchSum (θ : β → S → ℝ) (G : β → ι → Packet S) (i : ι) : Packet S := ∑ b, mult (fun κ => ph (-θ b κ)) (G b i)

/-- How far a function of the place is from the function of the momentum, for a packet with a fast phase. -/
noncomputable def placeGap (g : S → ℂ) (u : S → S) (T : ℝ) (θ : S → ℝ) : Packet S →L[ℂ] Packet S :=
  atPlace g T ∘L mult (fun κ => ph (-θ κ)) - mult (fun κ => ph (-θ κ)) ∘L mult (fun κ => g (u κ))

lemma placeGap_apply (g : S → ℂ) (u : S → S) (T : ℝ) (θ : S → ℝ) (f : Packet S) :
    placeGap g u T θ f = atPlace g T (mult (fun κ => ph (-θ κ)) f) - mult (fun κ => ph (-θ κ)) (mult (fun κ => g (u κ)) f) := rfl

lemma norm_placeGap_le {g : S → ℂ} (cg : Continuous g) {B : ℝ} (hB : ∀ x, ‖g x‖ ≤ B) {u : S → S} (cu : Measurable u) (T : ℝ) {θ : S → ℝ} (mθ : Measurable θ)
    (f : Packet S) : ‖placeGap g u T θ f‖ ≤ 2 * B * ‖f‖ := by
  rw [placeGap_apply]
  refine (norm_sub_le _ _).trans ?_
  have h1 := norm_atPlace_le cg.measurable hB T (mult (fun κ => ph (-θ κ)) f)
  have h2 := norm_mult_le (cg.measurable.comp cu) (fun κ => hB (u κ)) f
  rw [norm_mult_ph (θ := fun κ => -θ κ) mθ.neg] at h1 ⊢
  simp only [Function.comp_def] at h2
  linarith

/-- One term of the equation of motion, and what is left when the place is read off from the momentum. -/
lemma push_term {g : S → ℂ} (cg : Continuous g) {B : ℝ} (hB : ∀ x, ‖g x‖ ≤ B) {u : S → S} (cu : Measurable u) (T s : ℝ) {θ e e' : S → ℝ} (mθ : Measurable θ)
    (me : Measurable e) (me' : Measurable e') (f : Packet S) :
    mult (fun κ => ph (s * e κ)) (atPlace g T (mult (fun κ => ph (-(s * e' κ))) (mult (fun κ => ph (-θ κ)) f))) -
      mult (fun κ => ph (-θ κ)) (mult (fun κ => g (u κ) * ph (s * (e κ - e' κ))) f) =
    mult (fun κ => ph (s * e κ)) (placeGap g u T θ (mult (fun κ => ph (-(s * e' κ))) f)) := by
  have t1 : Tame fun κ => ph (s * e κ) := tame_ph (θ := fun κ => s * e κ) (me.const_mul s)
  have t2 : Tame fun κ => ph (-(s * e' κ)) := tame_ph (θ := fun κ => -(s * e' κ)) (me'.const_mul s).neg
  have t3 : Tame fun κ => ph (-θ κ) := tame_ph_neg mθ
  have t4 : Tame fun κ => g (u κ) := Tame.comp ⟨cg.measurable, B, hB⟩ cu
  have t5 : Tame fun κ => ph (s * (e κ - e' κ)) := tame_ph (θ := fun κ => s * (e κ - e' κ)) ((me.sub me').const_mul s)
  rw [placeGap_apply, map_sub, mult_mult t2 t3, mult_mult t3 t2, mult_mult t4 t2, mult_mult t3 (t4.mul t2), mult_mult t1 (t3.mul (t4.mul t2)), mult_mult t3 (t4.mul t5)]
  have a1 : (fun κ => ph (-(s * e' κ)) * ph (-θ κ)) = fun κ => ph (-θ κ) * ph (-(s * e' κ)) := funext fun κ => mul_comm _ _
  have a2 : (fun κ => ph (-θ κ) * (g (u κ) * ph (s * (e κ - e' κ)))) = fun κ => ph (s * e κ) * (ph (-θ κ) * (g (u κ) * ph (-(s * e' κ)))) := funext fun κ => by
    rw [show s * (e κ - e' κ) = s * e κ + -(s * e' κ) by ring, ph_add]; ring
  rw [a1, a2]

/-- What is missing in the equation of motion when the places are read off from the momenta. -/
noncomputable def Lasers.placeError (L : Lasers ι S) (u : β → S → S) (T : ℝ) (Θ : β → S → ℝ) (s : ℝ) (G : β → ι → Packet S) (i : ι) : Packet S :=
  Complex.I • ∑ b, ∑ k, L.strength i k s • mult (fun κ => ph (s * L.energy i κ)) (placeGap (L.profile i k) (u b) T (Θ b) (mult (fun κ => ph (-(s * L.energy k κ))) (G b k)))

/-- **The amplitudes of the model nearly solve the equation of motion.** -/
theorem hasDerivWithinAt_branchSum {L : Lasers ι S} {A B : ℝ} (hL : L.Regular A B) (hA : 0 ≤ A) (T : ℝ) {Θ : β → S → ℝ} (cΘ : ∀ b, Measurable (Θ b))
    {u : β → S → S} (cu : ∀ b, Measurable (u b)) {s₀ s₁ : ℝ} {W : β → ℝ → S → Matrix ι ι ℂ} (hW : ∀ b, L.Turns (u b) s₀ s₁ (W b)) (F : β → ι → Packet S)
    {s : ℝ} (hs : s ∈ Ico s₀ s₁) :
    HasDerivWithinAt (fun s => branchSum Θ fun b => turned (W b s) (F b))
      (L.push T s (branchSum Θ fun b => turned (W b s) (F b)) + L.placeError u T Θ s fun b => turned (W b s) (F b)) (Ici s) s := by
  have mE := fun i => (hL.energy i).measurable
  refine hasDerivWithinAt_pi.2 fun i => ?_
  have d := HasDerivWithinAt.fun_sum (u := Finset.univ) fun b _ => ((mult (fun κ => ph (-Θ b κ))).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt s
    ((hW b).hasDerivWithinAt_turned hL hA (cu b) (F b) hs i)
  refine d.congr_deriv ?_
  have e1 := fun b k => push_term (hL.profile i k) (hL.profile_le i k) (cu b) T s (cΘ b) (mE i) (mE k) (turned (W b s) (F b) k)
  rw [Pi.add_apply, Lasers.placeError]
  simp only [← e1, smul_sub, Finset.sum_sub_distrib]
  rw [Lasers.push]
  simp only [branchSum, map_sum, map_smul, Finset.smul_sum, ContinuousLinearMap.coe_restrictScalars']
  rw [Finset.sum_comm (s := Finset.univ (α := ι)) (t := Finset.univ (α := β))]
  simp only [neg_smul, Finset.sum_neg_distrib]
  abel

omit [DecidableEq ι] in
lemma norm_placeError_le {L : Lasers ι S} {A B : ℝ} (hL : L.Regular A B) (u : β → S → S) (T : ℝ) (Θ : β → S → ℝ) (s : ℝ) (G : β → ι → Packet S) (i : ι) :
    ‖L.placeError u T Θ s G i‖ ≤ A * ∑ b, ∑ k, ‖placeGap (L.profile i k) (u b) T (Θ b) (mult (fun κ => ph (-(s * L.energy k κ))) (G b k))‖ := by
  rw [Lasers.placeError, norm_smul, Complex.norm_I, one_mul, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_smul, norm_mult_ph (θ := fun κ => s * L.energy i κ) ((hL.energy i).measurable.const_mul s)]
  exact mul_le_mul_of_nonneg_right (hL.strength_le i k s) (norm_nonneg _)

/-- **What a pulse does to an atom after a long flight**, at all times of the pulse at once. The atom may be at several places `b`, with a packet `e^{-iΘ_b}F_b` at each. At the place `b` the pulse
acts as the matrix `W b` for an atom that rests there. The packets of all places add up. -/
theorem Lasers.Moves.eventually_branches {L : Lasers ι S} {A B : ℝ} (hL : L.Regular A B) (hA : 0 ≤ A) {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) {Θ : β → ℕ → S → ℝ}
    (cΘ : ∀ b n, Measurable (Θ b n)) {u : β → S → S} (cu : ∀ b, Measurable (u b))
    (h : ∀ b η κ, Tendsto (fun n => Θ b n κ - Θ b n (κ - (T n)⁻¹ • η)) atTop (𝓝 ⟪η, u b κ⟫_ℝ)) {s₀ s₁ : ℝ} {W : β → ℝ → S → Matrix ι ι ℂ}
    (hW : ∀ b, L.Turns (u b) s₀ s₁ (W b)) (F : β → ι → Packet S) {a : ℕ → ℝ → ι → Packet S} (ha : ∀ n, L.Moves (T n) s₀ s₁ (a n))
    (start : Tendsto (fun n => ‖a n s₀ - branchSum (fun b => Θ b n) fun b => turned (W b s₀) (F b)‖) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s ∈ Icc s₀ s₁, ‖a n s - branchSum (fun b => Θ b n) fun b => turned (W b s) (F b)‖ < ε := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact Eventually.of_forall fun n s _ => by simpa [Subsingleton.elim (a n s - branchSum _ _) 0] using hε
  have hB : 0 ≤ B := (norm_nonneg _).trans (hL.profile_le i₀ i₀ 0)
  have t3 : ∀ b n, Tame fun κ => ph (-Θ b n κ) := fun b n => tame_ph_neg (cΘ b n)
  have mE := fun i => (hL.energy i).measurable
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ → ι → Packet S, c = fun n s => branchSum (fun b => Θ b n) fun b => turned (W b s) (F b) := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : β → ι → ℝ → Packet S, γ = fun b k s => mult (fun κ => ph (-(s * L.energy k κ))) (turned (W b s) (F b) k) := ⟨_, rfl⟩
  -- the sum of the packets nearly solves the equation of motion
  obtain ⟨c', hc'⟩ : ∃ c' : ℕ → ℝ → ι → Packet S, c' = fun n s => L.push (T n) s (c n s) + L.placeError u (T n) (fun b => Θ b n) s fun b => turned (W b s) (F b) := ⟨_, rfl⟩
  have dc : ∀ n, ∀ r ∈ Ico s₀ s₁, HasDerivWithinAt (c n) (c' n r) (Ici r) r := fun n r hr => by
    have h := hasDerivWithinAt_branchSum hL hA (T n) (fun b => cΘ b n) cu hW F hr
    simpa only [hc, hc'] using h
  have cc : ∀ n, ContinuousOn (c n) (Icc s₀ s₁) := fun n => by
    refine continuousOn_pi.2 fun i => ?_
    rw [hc]
    exact continuousOn_finsetSum _ fun b _ => (mult (fun κ => ph (-Θ b n κ))).continuous.comp_continuousOn (continuousOn_pi.1 ((hW b).continuousOn_turned (F b)) i)
  have res : ∀ n r i, ‖c' n r i - L.push (T n) r (c n r) i‖ ≤ A * ∑ b, ∑ k, ‖placeGap (L.profile i k) (u b) (T n) (Θ b n) (γ b k r)‖ := fun n r i => by
    have h := norm_placeError_le hL u (T n) (fun b => Θ b n) r (fun b => turned (W b r) (F b)) i
    rw [hc']; simp only [Pi.add_apply, add_sub_cancel_left]
    simpa only [hγ] using h
  -- the distance stays small
  obtain ⟨K, hK⟩ : ∃ K : NNReal, (K : ℝ) = Fintype.card ι * (A * B) + 1 := ⟨⟨_, by positivity⟩, rfl⟩
  have K0 : 0 < (K : ℝ) := by rw [hK]; positivity
  obtain ⟨δ, δ0, hδ⟩ := gronwall_small (x := s₁ - s₀) K0 (half_pos hε)
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = A * (Fintype.card β * (Fintype.card ι : ℝ)) + 1 := ⟨_, rfl⟩
  have N0 : 0 < N := by rw [hN]; positivity
  have small : ∀ᶠ n in atTop, ∀ b i k, ∀ r ∈ Icc s₀ s₁, ‖placeGap (L.profile i k) (u b) (T n) (Θ b n) (γ b k r)‖ ≤ δ / N := by
    refine eventually_all.2 fun b => eventually_all.2 fun i => eventually_all.2 fun k => ?_
    refine eventually_small_on_path (D := fun n => (placeGap (L.profile i k) (u b) (T n) (Θ b n) : Packet S →L[ℂ] Packet S).toLinearMap.toAddMonoidHom) (C := 2 * B)
      (fun n v => norm_placeGap_le (hL.profile i k) (hL.profile_le i k) (cu b) (T n) (cΘ b n) v)
      (fun v => tendsto_atPlace (cΘ b) (cu b) hT (h b) (hL.profile i k) (hL.profile_le i k) v) (γ := γ b k) ?_ (by positivity)
    rw [hγ]; exact (hW b).continuousOn_phase_turned hL.energy (F b) k
  filter_upwards [small, start.eventually_lt_const δ0] with n hn hn' s hs
  have g := dist_le_of_approx_trajectories_ODE (v := fun r => L.push (T n) r) (K := K) (f := a n) (f' := fun r => L.push (T n) r (a n r)) (g := c n) (g' := c' n)
    (a := s₀) (b := s₁) (εf := 0) (εg := δ) (δ := δ) (fun r => LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm, dist_eq_norm, Lasers.push_sub, hK]
      refine (Lasers.norm_push_le hL hA _ _ _).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))
    (ha n).cont (ha n).deriv (fun r _ => by rw [dist_self]) (cc n) (dc n) (fun r hr => by
      rw [dist_eq_norm]
      refine (pi_norm_le_iff_of_nonneg δ0.le).2 fun i => ((res n r i).trans ?_)
      have b1 : ∑ b, ∑ k, ‖placeGap (L.profile i k) (u b) (T n) (Θ b n) (γ b k r)‖ ≤ ∑ _b : β, ∑ _k : ι, δ / N :=
        Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun k _ => hn b i k r (Ico_subset_Icc_self hr)
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at b1
      refine (mul_le_mul_of_nonneg_left b1 hA).trans ?_
      have : A * (Fintype.card β * (Fintype.card ι * (δ / N))) = (N - 1) / N * δ := by rw [hN]; ring
      rw [this]
      exact mul_le_of_le_one_left δ0.le ((div_le_one N0).2 (by linarith)))
    (by rw [dist_eq_norm, hc]; exact hn'.le) s hs
  rw [zero_add, dist_eq_norm] at g
  have g2 := g.trans (hδ (s - s₀) ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  rw [hc] at g2
  exact g2.trans_lt (by linarith)

/-- The same at one time of the pulse. -/
theorem Lasers.Moves.tendsto_branches {L : Lasers ι S} {A B : ℝ} (hL : L.Regular A B) (hA : 0 ≤ A) {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) {Θ : β → ℕ → S → ℝ}
    (cΘ : ∀ b n, Measurable (Θ b n)) {u : β → S → S} (cu : ∀ b, Measurable (u b))
    (h : ∀ b η κ, Tendsto (fun n => Θ b n κ - Θ b n (κ - (T n)⁻¹ • η)) atTop (𝓝 ⟪η, u b κ⟫_ℝ)) {s₀ s₁ : ℝ} {W : β → ℝ → S → Matrix ι ι ℂ}
    (hW : ∀ b, L.Turns (u b) s₀ s₁ (W b)) (F : β → ι → Packet S) {a : ℕ → ℝ → ι → Packet S} (ha : ∀ n, L.Moves (T n) s₀ s₁ (a n))
    (start : Tendsto (fun n => ‖a n s₀ - branchSum (fun b => Θ b n) fun b => turned (W b s₀) (F b)‖) atTop (𝓝 0)) {s : ℝ} (hs : s ∈ Icc s₀ s₁) :
    Tendsto (fun n => ‖a n s - branchSum (fun b => Θ b n) fun b => turned (W b s) (F b)‖) atTop (𝓝 0) := by
  rw [NormedAddGroup.tendsto_nhds_zero]
  intro ε hε
  filter_upwards [Lasers.Moves.eventually_branches hL hA hT cΘ cu h hW F ha start hε] with n hn
  rw [norm_norm]; exact hn s hs

end Branches

end Turns

end PhyslibColdAtoms.Scattering
