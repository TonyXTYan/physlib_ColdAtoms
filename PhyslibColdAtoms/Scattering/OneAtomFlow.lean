/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.AtomsApart
import PhyslibColdAtoms.Scattering.LadderMotion
import PhyslibColdAtoms.Scattering.PulseSolutions

/-!
# The motion of a pair is the motion of its atoms, one after the other

## Overview

The lasers of the two atoms of a pair act on different atoms. So the motion of the pair in both lasers is the motion in the lasers of one atom, followed by the motion in those of the other one, although both pulses
come at the same time.

## Key results

* `Lasers.endMap` : the amplitudes at the end of a pulse as a linear map of those at its start. It keeps the number of atoms, and `endMap_surjective` says that every end has a start.
* `endMap_factor` : **the motion in two lasers whose pushes commute is one motion after the other.**

## Hypotheses

Real lasers (`Lasers.Hermitian`) that are switched on and off, with bounded strengths and profiles.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type*} [Fintype ι]

/-! ## A. The amplitudes at the end of a pulse -/

/-- The right side of the equation of motion as a linear map of the amplitudes. -/
noncomputable def Lasers.pushMap (L : Lasers ι S) (T s : ℝ) : (ι → Packet S) →L[ℂ] (ι → Packet S) :=
  ContinuousLinearMap.pi fun i => -Complex.I • ∑ j, L.strength i j s • ((mult fun κ => ph (s * L.energy i κ)) ∘L atPlace (L.profile i j) T ∘L (mult fun κ => ph (-(s * L.energy j κ))) ∘L
    ContinuousLinearMap.proj j)

lemma Lasers.pushMap_apply (L : Lasers ι S) (T s : ℝ) (x : ι → Packet S) : L.pushMap T s x = L.push T s x := by
  funext i
  simp [Lasers.pushMap, Lasers.push]

/-- Real lasers with bounds that are switched on and off. -/
structure Lasers.Sound (L : Lasers ι S) (A B : ℝ) : Prop where
  regular : L.Regular A B
  nonneg : 0 ≤ A
  hermitian : L.Hermitian
  switched : Lasers.Switched fun s i j => L.strength i j s

namespace Lasers

variable {L : Lasers ι S} {A B T s₀ s₁ s₂ : ℝ}

lemma Moves.mono_right {a : ℝ → ι → Packet S} (h : L.Moves T s₀ s₁ a) (hs : s₂ ≤ s₁) : L.Moves T s₀ s₂ a :=
  ⟨h.cont.mono (Icc_subset_Icc_right hs), fun s hs' => h.deriv s ⟨hs'.1, hs'.2.trans_le hs⟩⟩

lemma Moves.mono_left {a : ℝ → ι → Packet S} (h : L.Moves T s₀ s₁ a) (hs : s₀ ≤ s₂) : L.Moves T s₂ s₁ a :=
  ⟨h.cont.mono (Icc_subset_Icc_left hs), fun s hs' => h.deriv s ⟨hs.trans hs'.1, hs'.2⟩⟩

lemma Moves.congr {a b : ℝ → ι → Packet S} (h : L.Moves T s₀ s₁ a) (e : ∀ s ∈ Icc s₀ s₁, b s = a s) : L.Moves T s₀ s₁ b :=
  ⟨h.cont.congr e, fun s hs => by
    rw [e s (Ico_subset_Icc_self hs)]
    refine (h.deriv s hs).congr_of_eventuallyEq ?_ (e s (Ico_subset_Icc_self hs))
    filter_upwards [Ico_mem_nhdsGE hs.2] with r hr using e r ⟨hs.1.trans hr.1, hr.2.le⟩⟩

/-- A linear map that commutes with the push takes solutions to solutions. -/
lemma Moves.map {a : ℝ → ι → Packet S} (h : L.Moves T s₀ s₁ a) (Q : (ι → Packet S) →L[ℂ] (ι → Packet S)) (hQ : ∀ s, Commute Q (L.pushMap T s)) : L.Moves T s₀ s₁ fun s => Q (a s) :=
  ⟨Q.continuous.comp_continuousOn h.cont, fun s hs => by
    refine ((Q.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt s (h.deriv s hs)).congr_deriv ?_
    have e := DFunLike.congr_fun (hQ s).eq (a s)
    simp only [mul_apply_eq_comp, pushMap_apply] at e
    exact e⟩

lemma Moves.add {a b : ℝ → ι → Packet S} (h : L.Moves T s₀ s₁ a) (h' : L.Moves T s₀ s₁ b) : L.Moves T s₀ s₁ (a + b) :=
  ⟨h.cont.add h'.cont, fun s hs => ((h.deriv s hs).add (h'.deriv s hs)).congr_deriv (by simp only [← pushMap_apply, Pi.add_apply, map_add])⟩

lemma Moves.smul {a : ℝ → ι → Packet S} (h : L.Moves T s₀ s₁ a) (c : ℂ) : L.Moves T s₀ s₁ (c • a) :=
  ⟨h.cont.const_smul c, fun s hs => ((h.deriv s hs).const_smul c).congr_deriv (by simp only [← pushMap_apply, Pi.smul_apply, map_smul])⟩

lemma norm_le_sizeOf₂' (x : ι → Packet S) : ‖x‖ ≤ sizeOf₂ x := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => by
  exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun i => ‖x i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

lemma sizeOf₂_le_card (x : ι → Packet S) : sizeOf₂ x ≤ Fintype.card ι * ‖x‖ :=
  (sizeOf₂_le_sum x).trans ((Finset.sum_le_card_nsmul _ _ ‖x‖ fun i _ => norm_le_pi_norm x i).trans_eq (by rw [nsmul_eq_mul, Finset.card_univ]))

open Classical in
/-- **The amplitudes at the time `s` as a linear map of those at the time `s₀`.** -/
noncomputable def endMap (h : L.Sound A B) (T s₀ s : ℝ) : (ι → Packet S) →L[ℂ] (ι → Packet S) :=
  LinearMap.mkContinuous
    { toFun := fun x => if hs : s₀ ≤ s then (solvable h.regular h.switched T hs x).choose s else 0
      map_add' := fun x y => by
        split_ifs with hs
        · have cx := (solvable h.regular h.switched T hs x).choose_spec
          have cy := (solvable h.regular h.switched T hs y).choose_spec
          have cz := (solvable h.regular h.switched T hs (x + y)).choose_spec
          exact cz.1.unique h.regular h.nonneg (cx.1.add cy.1) (by rw [cz.2, Pi.add_apply, cx.2, cy.2]) s ⟨hs, le_rfl⟩
        · simp
      map_smul' := fun c x => by
        split_ifs with hs
        · have cx := (solvable h.regular h.switched T hs x).choose_spec
          have cz := (solvable h.regular h.switched T hs (c • x)).choose_spec
          exact cz.1.unique h.regular h.nonneg (cx.1.smul c) (by rw [cz.2, Pi.smul_apply, cx.2]) s ⟨hs, le_rfl⟩
        · simp }
    (Fintype.card ι) fun x => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs with hs
      · have cx := (solvable h.regular h.switched T hs x).choose_spec
        exact (norm_le_sizeOf₂' _).trans ((cx.1.sizeOf₂_le h.regular h.hermitian ⟨hs, le_rfl⟩).trans (by rw [cx.2]; exact sizeOf₂_le_card x))
      · rw [norm_zero]; positivity

/-- Every solution is given by this map. -/
lemma Moves.eq_endMap (h : L.Sound A B) {a : ℝ → ι → Packet S} (ha : L.Moves T s₀ s₁ a) {s : ℝ} (hs : s ∈ Icc s₀ s₁) : a s = endMap h T s₀ s (a s₀) := by
  have cx := (solvable h.regular h.switched T hs.1 (a s₀)).choose_spec
  have e : endMap h T s₀ s (a s₀) = (solvable h.regular h.switched T hs.1 (a s₀)).choose s := by
    simp only [endMap, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]; exact dite_eq_left hs.1
  rw [e]
  exact (ha.mono_right hs.2).unique h.regular h.nonneg cx.1 cx.2.symm s ⟨hs.1, le_rfl⟩

lemma moves_endMap (h : L.Sound A B) (T : ℝ) (hs : s₀ ≤ s₁) (x : ι → Packet S) : L.Moves T s₀ s₁ fun s => endMap h T s₀ s x := by
  obtain ⟨a, ha, a0⟩ := solvable h.regular h.switched T hs x
  exact ha.congr fun s hs => by rw [ha.eq_endMap h hs, a0]

lemma endMap_start (h : L.Sound A B) (T s₀ : ℝ) (x : ι → Packet S) : endMap h T s₀ s₀ x = x := by
  obtain ⟨a, ha, a0⟩ := solvable h.regular h.switched T le_rfl x (s₀ := s₀)
  rw [← a0]; exact (ha.eq_endMap h ⟨le_rfl, le_rfl⟩).symm

lemma norm_endMap_le (h : L.Sound A B) (T s₀ s : ℝ) (x : ι → Packet S) : ‖endMap h T s₀ s x‖ ≤ Fintype.card ι * ‖x‖ :=
  (ContinuousLinearMap.le_of_opNorm_le _ (LinearMap.mkContinuous_norm_le _ (by positivity) _) x)

/-- It commutes with whatever commutes with the push. -/
lemma commute_endMap (h : L.Sound A B) (T : ℝ) (hs : s₀ ≤ s₁) {Q : (ι → Packet S) →L[ℂ] (ι → Packet S)} (hQ : ∀ s, Commute Q (L.pushMap T s)) : Commute Q (endMap h T s₀ s₁) := by
  refine ContinuousLinearMap.ext fun x => ?_
  have k := ((moves_endMap h T hs x).map Q hQ).eq_endMap h (s := s₁) ⟨hs, le_rfl⟩
  simp only [endMap_start] at k
  exact k

/-! ## B. Every end has a start -/

lemma endMap_trans (h : L.Sound A B) (T : ℝ) (h01 : s₀ ≤ s₁) (h12 : s₁ ≤ s₂) (x : ι → Packet S) : endMap h T s₀ s₂ x = endMap h T s₁ s₂ (endMap h T s₀ s₁ x) :=
  ((moves_endMap h T (h01.trans h12) x).mono_left h01).eq_endMap h ⟨h12, le_rfl⟩

/-- For a short time the map is close to the identity, so it takes every value. -/
lemma endMap_surjective_short (h : L.Sound A B) (T : ℝ) (hs : s₀ ≤ s₁) (small : |Fintype.card ι * (A * B)| * Fintype.card ι * (s₁ - s₀) ≤ 1 / 2) : Function.Surjective (endMap h T s₀ s₁) := by
  have near : ‖1 - endMap h T s₀ s₁‖ < 1 := by
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by norm_num : (0 : ℝ) ≤ 1 / 2) fun x => ?_) (by norm_num : (1 / 2 : ℝ) < 1)
    have m := moves_endMap h T hs x
    have k := norm_image_sub_le_of_norm_deriv_right_le_segment (f := fun s => endMap h T s₀ s x) (C := |Fintype.card ι * (A * B)| * (Fintype.card ι * ‖x‖)) m.cont m.deriv (fun s _ =>
      (norm_push_le h.regular h.nonneg T s _).trans (mul_le_mul (le_abs_self _) (norm_endMap_le h T s₀ s x) (norm_nonneg _) (abs_nonneg _))) s₁ ⟨hs, le_rfl⟩
    rw [endMap_start] at k
    rw [sub_apply, one_apply_eq_self, norm_sub_rev]
    refine k.trans ?_
    calc _ = |Fintype.card ι * (A * B)| * Fintype.card ι * (s₁ - s₀) * ‖x‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right small (norm_nonneg _)
  have u := isUnit_one_sub_of_norm_lt_one near
  rw [sub_sub_cancel] at u
  obtain ⟨u, hu⟩ := u
  intro y
  refine ⟨(↑u⁻¹ : (ι → Packet S) →L[ℂ] (ι → Packet S)) y, ?_⟩
  rw [← hu, ← mul_apply_eq_comp, Units.mul_inv, one_apply_eq_self]

/-- **Every end has a start.** -/
theorem endMap_surjective (h : L.Sound A B) (T : ℝ) (hs : s₀ ≤ s₁) : Function.Surjective (endMap h T s₀ s₁) := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = |Fintype.card ι * (A * B)| * Fintype.card ι := ⟨_, rfl⟩
  have K0 : 0 ≤ K := by rw [hK]; positivity
  have step : ∀ n : ℕ, ∀ r, s₀ ≤ r → K * (r - s₀) ≤ n * (1 / 2) → Function.Surjective (endMap h T s₀ r) := by
    intro n
    induction n with
    | zero => exact fun r hr hn => endMap_surjective_short h T hr (by rw [← hK]; simp at hn; linarith)
    | succ n ih =>
      intro r hr hn
      push_cast at hn
      obtain ⟨q, hq⟩ : ∃ q : ℝ, q = s₀ + (n / (n + 1) : ℝ) * (r - s₀) := ⟨_, rfl⟩
      have n0 : (0 : ℝ) < n + 1 := by positivity
      have d0 : 0 ≤ r - s₀ := by linarith
      have f1 : (n / (n + 1) : ℝ) ≤ 1 := by rw [div_le_one n0]; linarith
      have q0 : s₀ ≤ q := by rw [hq]; have : 0 ≤ (n / (n + 1) : ℝ) * (r - s₀) := by positivity
                             linarith
      have q1 : q ≤ r := by rw [hq]; have := mul_le_mul_of_nonneg_right f1 d0; linarith
      have e1 : K * (q - s₀) ≤ n * (1 / 2) := by
        rw [hq, show K * (s₀ + (n / (n + 1) : ℝ) * (r - s₀) - s₀) = (n / (n + 1) : ℝ) * (K * (r - s₀)) by ring]
        refine (mul_le_mul_of_nonneg_left hn (by positivity)).trans_eq (by field_simp)
      have e2 : K * (r - q) ≤ 1 / 2 := by
        rw [hq, show K * (r - (s₀ + (n / (n + 1) : ℝ) * (r - s₀))) = (1 / (n + 1) : ℝ) * (K * (r - s₀)) by field_simp; ring]
        refine (mul_le_mul_of_nonneg_left hn (by positivity)).trans_eq (by field_simp)
      have s2 := endMap_surjective_short h T q1 (by rw [← hK]; exact e2)
      intro y
      obtain ⟨z, rfl⟩ := s2 y
      obtain ⟨x, rfl⟩ := ih q q0 e1 z
      exact ⟨x, endMap_trans h T q0 q1 x⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (2 * (K * (s₁ - s₀)))
  exact step n s₁ hs (by linarith)

/-! ## C. Two lasers whose pushes commute -/

/-- **The motion in two lasers whose pushes commute is one motion after the other.** -/
theorem endMap_factor {La Lb : Lasers ι S} {A' B' A'' B'' : ℝ} (h : L.Sound A B) (ha : La.Sound A' B') (hb : Lb.Sound A'' B'') (T : ℝ) (sum : ∀ s, L.pushMap T s = La.pushMap T s + Lb.pushMap T s)
    (comm : ∀ r s, Commute (La.pushMap T r) (Lb.pushMap T s)) (hs : s₀ ≤ s₁) : endMap h T s₀ s₁ = endMap ha T s₀ s₁ * endMap hb T s₀ s₁ := by
  refine ContinuousLinearMap.ext fun x => ?_
  have mb := moves_endMap hb T hs x
  obtain ⟨b, hb'⟩ : ∃ b : ℝ → ι → Packet S, b = fun s => endMap hb T s₀ s x := ⟨_, rfl⟩
  rw [← hb'] at mb
  have ma := fun y => moves_endMap ha T hs y
  -- the product solves the equation of motion of both
  have near : ∀ {l : Filter ℝ} {s : ℝ} {y : ℝ → ι → Packet S} {y₀ : ι → Packet S}, Tendsto y l (𝓝 y₀) → Tendsto (fun r => endMap ha T s₀ r y₀) l (𝓝 (endMap ha T s₀ s y₀)) →
      Tendsto (fun r => endMap ha T s₀ r (y r)) l (𝓝 (endMap ha T s₀ s y₀)) := fun {l s y y₀} h1 h2 => by
    have z : Tendsto (fun r => endMap ha T s₀ r (y r - y₀)) l (𝓝 0) := by
      refine squeeze_zero_norm (fun r => norm_endMap_le ha T s₀ r _) ?_
      simpa using (tendsto_iff_norm_sub_tendsto_zero.1 h1).const_mul (Fintype.card ι : ℝ)
    have := z.add h2
    simpa only [map_sub, sub_add_cancel, zero_add] using this
  have m : L.Moves T s₀ s₁ fun s => endMap ha T s₀ s (b s) := by
    refine ⟨fun s hs => near (mb.cont s hs) ((ma (b s)).cont s hs), fun s hs => ?_⟩
    have hs' := Ico_subset_Icc_self hs
    have d1 := hasDerivWithinAt_iff_tendsto_slope.1 (mb.deriv s hs)
    have d2 := hasDerivWithinAt_iff_tendsto_slope.1 ((ma (b s)).deriv s hs)
    have c3 : Tendsto (fun r => endMap ha T s₀ r (Lb.push T s (b s))) (𝓝[Ici s \ {s}] s) (𝓝 (endMap ha T s₀ s (Lb.push T s (b s)))) :=
      (((ma (Lb.push T s (b s))).deriv s hs).continuousWithinAt).mono_left (nhdsWithin_mono _ sdiff_subset)
    refine hasDerivWithinAt_iff_tendsto_slope.2 ?_
    have k := (near d1 c3).add d2
    have e : endMap ha T s₀ s (Lb.push T s (b s)) + La.push T s (endMap ha T s₀ s (b s)) = L.push T s (endMap ha T s₀ s (b s)) := by
      rw [← pushMap_apply L, sum, add_apply, pushMap_apply, add_comm]
      congr 1
      have := DFunLike.congr_fun (commute_endMap ha T hs.1 (Q := Lb.pushMap T s) fun r => (comm r s).symm).eq (b s)
      simp only [mul_apply_eq_comp, pushMap_apply] at this
      rw [← this, pushMap_apply]
    rw [e] at k
    refine k.congr fun r => ?_
    simp only [slope_def_module]
    have c : ∀ (c : ℝ) (y : ι → Packet S), endMap ha T s₀ r (c • y) = c • endMap ha T s₀ r y := fun c y => (endMap ha T s₀ r).map_smul_of_tower c y
    rw [c, map_sub, ← smul_add, sub_add_sub_cancel]
  have k := m.eq_endMap h ⟨hs, le_rfl⟩
  have b0 : b s₀ = x := by rw [hb']; exact endMap_start hb T s₀ x
  simp only [b0, endMap_start] at k
  rw [mul_apply_eq_comp, ← k, hb']

end Lasers

end PhyslibColdAtoms.Scattering
