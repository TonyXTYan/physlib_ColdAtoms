/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.LadderMotion
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Atoms outside the selected momenta stay outside

## Overview

A laser pulse moves an atom between the rungs of its momentum ladder. The offset `κ` from the rung stays the same, up to the spread of momenta that the finite width of the beam allows. After a flight of the time `T` the
beam has the width of a fixed part of `T`, so this spread falls as `1/T`. This file proves it for any number of states and for all lasers with the same bounds at once, so that the lasers may differ from trial to trial.

## Key results

* `inSpace_mult_ph` : a plane wave in the momentum is a shift in space.
* `eventually_commute` : after a long flight, multiplication by a smooth function of the momentum and by a function of the place `x/T` commute, up to any small part of the whole.
* `exists_window` : a smooth function that is 1 on a compact set and leaves little of given packets outside this set.
* `Lasers.Moves.window_le` : **the atoms in a smooth window of momenta don't become more** during a pulse, up to any small part of the whole.

## Hypotheses

The profiles of the beams are bounded and uniformly continuous. This is a limit for long flights, with no rate.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter FourierTransform
open PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate ContDiff Manifold

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [MeasurableSpace S] [BorelSpace S]

/-! ## A. Functions of the momentum and of the place -/

lemma fourier_shift (a : S) (g : SchwartzMap S ℂ) (κ : S) : 𝓕 (g.compSubConstCLM ℂ (-a)) κ = ph (2 * Real.pi * ⟪a, κ⟫_ℝ) * 𝓕 g κ := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq,
      ← integral_sub_right_eq_self (fun v => Real.fourierChar (-⟪v, κ⟫_ℝ) • (g.compSubConstCLM ℂ (-a)) v) a, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add, sub_add_cancel, inner_sub_left, neg_sub, AddChar.map_sub_eq_div, Circle.smul_def, Circle.coe_div,
    Real.fourierChar_apply, ph, smul_eq_mul]
  rw [div_mul_eq_mul_div, div_eq_mul_inv, ← Complex.exp_neg, show -⟪v, κ⟫_ℝ = 0 - ⟪v, κ⟫_ℝ by ring]
  rw [← mul_assoc, mul_right_comm, ← Complex.exp_add, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- **A plane wave in the momentum** moves the packet in space. -/
theorem inSpace_mult_ph (a : S) (f : Packet S) : inSpace (mult (fun κ => ph (2 * Real.pi * ⟪a, κ⟫_ℝ)) f) = shift (-a) (inSpace f) := by
  have ms : Continuous fun f : Packet S => shift (-a) f := (Lp.isometry_compMeasurePreserving (measurePreserving_shift (-a))).continuous
  have t : Tame fun κ : S => ph (2 * Real.pi * ⟪a, κ⟫_ℝ) := tame_ph (by fun_prop)
  obtain ⟨g, rfl⟩ := (inSpace (S := S)).symm.surjective f
  rw [LinearIsometryEquiv.apply_symm_apply, ← LinearIsometryEquiv.eq_symm_apply]
  have cl : IsClosed {g : Packet S | mult (fun κ => ph (2 * Real.pi * ⟪a, κ⟫_ℝ)) (inSpace.symm g) = inSpace.symm (shift (-a) g)} :=
    isClosed_eq ((ContinuousLinearMap.continuous _).comp inSpace.symm.continuous) (inSpace.symm.continuous.comp ms)
  have d := (SchwartzMap.denseRange_toLpCLM (F := ℂ) (E := S) (μ := volume) (p := 2) ENNReal.ofNat_ne_top)
  refine d.induction_on (p := fun g => g ∈ {g : Packet S | mult (fun κ => ph (2 * Real.pi * ⟪a, κ⟫_ℝ)) (inSpace.symm g) = inSpace.symm (shift (-a) g)}) g cl fun g => ?_
  have F : ∀ g : SchwartzMap S ℂ, inSpace.symm (g.toLp 2) = (𝓕 g).toLp 2 := fun g => SchwartzMap.toLp_fourier_eq g
  change mult _ (inSpace.symm (g.toLp 2)) = inSpace.symm (shift (-a) (g.toLp 2))
  rw [shift_toLp, F, F]
  refine Lp.ext ?_
  filter_upwards [(𝓕 (g.compSubConstCLM ℂ (-a))).coeFn_toLp 2 volume, coeFn_mult t ((𝓕 g).toLp 2), (𝓕 g).coeFn_toLp 2 volume] with y h1 h2 h3
  rw [h1, h2, h3, fourier_shift]

/-- How much a function of the place `x/T` and a plane wave in the momentum fail to commute. -/
lemma norm_planeWave_place_le {g : S → ℂ} (cg : Tame g) (T : ℝ) (a : S) {c : ℝ} (hc : ∀ x, ‖g (x + (2 * Real.pi / T) • a) - g x‖ ≤ c) (f : Packet S) :
    ‖atPlace g T (mult (fun κ => ph (2 * Real.pi * ⟪a, κ⟫_ℝ)) f) - mult (fun κ => ph (2 * Real.pi * ⟪a, κ⟫_ℝ)) (atPlace g T f)‖ ≤ c * ‖f‖ := by
  have t := cg.scaled (2 * Real.pi / T)
  have t' : Tame fun y => g ((2 * Real.pi / T) • (y - -a)) := ⟨t.meas.comp (by fun_prop : Measurable fun y : S => y - -a), t.bdd.imp fun _ h _ => h _⟩
  rw [← inSpace.norm_map, map_sub, inSpace_mult_ph, atPlace_apply, atPlace_apply, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply, inSpace_mult_ph,
    shift_mult t, mult_sub_mult t t', ← inSpace.norm_map f, ← norm_shift (-a) (inSpace f)]
  refine norm_mult_le (t.sub t').meas (fun y => ?_) _
  rw [norm_sub_rev, sub_neg_eq_add, smul_add]
  exact hc _

/-- Multiplication by a function of the momentum, as a sum of plane waves. -/
lemma inner_mult_planeWaves (h : SchwartzMap S ℂ) (u f : Packet S) : Integrable (fun a => 𝓕 h a * ⟪u, mult (fun κ => ph (2 * Real.pi * ⟪a, κ⟫_ℝ)) f⟫_ℂ) ∧
    ⟪u, mult h f⟫_ℂ = ∫ a, 𝓕 h a * ⟪u, mult (fun κ => ph (2 * Real.pi * ⟪a, κ⟫_ℝ)) f⟫_ℂ := by
  have th : Tame h := ⟨h.continuous.measurable, by obtain ⟨C, -, hC⟩ := h.decay 0 0; exact ⟨C, fun x => by simpa using hC x⟩⟩
  have t : ∀ a : S, Tame fun κ : S => ph (2 * Real.pi * ⟪a, κ⟫_ℝ) := fun a => tame_ph (by fun_prop)
  have iF : Integrable fun κ => conj (u κ) * f κ := L2.integrable_inner (𝕜 := ℂ) u f |>.congr (ae_of_all _ fun κ => by simp [mul_comm])
  have ip : Integrable (Function.uncurry fun a κ => 𝓕 h a * (ph (2 * Real.pi * ⟪a, κ⟫_ℝ) * (conj (u κ) * f κ))) (volume.prod volume) := by
    have k := (𝓕 h).integrable (μ := volume).mul_prod iF
    have c : Continuous fun y : S × S => ph (2 * Real.pi * ⟪y.1, y.2⟫_ℝ) := by unfold ph; fun_prop
    have := k.bdd_mul (c := 1) c.aestronglyMeasurable (ae_of_all _ fun y => (norm_ph _).le)
    refine this.congr (ae_of_all _ fun y => ?_)
    simp only [Function.uncurry]; ring
  have e : ∀ a, 𝓕 h a * ⟪u, mult (fun κ => ph (2 * Real.pi * ⟪a, κ⟫_ℝ)) f⟫_ℂ = ∫ κ, 𝓕 h a * (ph (2 * Real.pi * ⟪a, κ⟫_ℝ) * (conj (u κ) * f κ)) := fun a => by
    rw [inner_mult (t a), integral_const_mul]
  simp only [e]
  refine ⟨ip.integral_prod_left, ?_⟩
  rw [integral_integral_swap ip, inner_mult th]
  refine integral_congr_ae (ae_of_all _ fun κ => ?_)
  have inv : h κ = ∫ a, ph (2 * Real.pi * ⟪a, κ⟫_ℝ) * 𝓕 h a := by
    have k : h κ = 𝓕⁻ (𝓕 h) κ := by rw [FourierTransform.fourierInv_fourier_eq]
    rw [k, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    simp only [Circle.smul_def, Real.fourierChar_apply, ph, smul_eq_mul]
  simp only
  rw [inv, ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  simp only; ring

/-- **After a long flight the momentum and the place `x/T` commute**, up to any small part of the whole. -/
theorem eventually_commute (h : SchwartzMap S ℂ) {g : S → ℂ} (ug : UniformContinuous g) {B : ℝ} (hB : ∀ x, ‖g x‖ ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ f, ‖atPlace g T (mult h f) - mult h (atPlace g T f)‖ ≤ ε * ‖f‖ := by
  have tg : Tame g := ⟨ug.continuous.measurable, B, hB⟩
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have th : Tame h := ⟨h.continuous.measurable, by obtain ⟨C, -, hC⟩ := h.decay 0 0; exact ⟨C, fun x => by simpa using hC x⟩⟩
  -- how much `g` changes over the way of a plane wave
  obtain ⟨c, hc⟩ : ∃ c : ℝ → S → ℝ, c = fun T a => ⨆ x, ‖g (x + (2 * Real.pi / T) • a) - g x‖ := ⟨_, rfl⟩
  have two : ∀ T a x, ‖g (x + (2 * Real.pi / T) • a) - g x‖ ≤ 2 * B := fun T a x => (norm_sub_le _ _).trans (by linarith [hB (x + (2 * Real.pi / T) • a), hB x])
  have bd : ∀ T a, BddAbove (range fun x => ‖g (x + (2 * Real.pi / T) • a) - g x‖) := fun T a => ⟨2 * B, by rintro _ ⟨x, rfl⟩; exact two T a x⟩
  have c_ge : ∀ T a x, ‖g (x + (2 * Real.pi / T) • a) - g x‖ ≤ c T a := fun T a x => by rw [hc]; exact le_ciSup (bd T a) x
  have c0 : ∀ T a, 0 ≤ c T a := fun T a => (norm_nonneg _).trans (c_ge T a 0)
  have c_le : ∀ T a, c T a ≤ 2 * B := fun T a => by rw [hc]; exact ciSup_le (two T a)
  have cm : ∀ T, Measurable (c T) := fun T => by
    rw [hc]
    refine (lowerSemicontinuous_ciSup (fun a => bd T a) fun x => Continuous.lowerSemicontinuous ?_).measurable
    exact ((ug.continuous.comp (by fun_prop)).sub continuous_const).norm
  have lim : ∀ a, Tendsto (fun T => c T a) atTop (𝓝 0) := fun a => by
    refine Metric.tendsto_nhds.2 fun e he => ?_
    obtain ⟨d, hd, hd'⟩ := Metric.uniformContinuous_iff.1 ug (e / 2) (half_pos he)
    have z : Tendsto (fun T : ℝ => ‖(2 * Real.pi / T) • a‖) atTop (𝓝 0) := by
      have := ((tendsto_const_nhds (x := 2 * Real.pi)).div_atTop tendsto_id).smul_const a
      simpa using this.norm
    filter_upwards [z.eventually (gt_mem_nhds hd)] with T hT
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (c0 _ _)]
    refine lt_of_le_of_lt ?_ (half_lt_self he)
    rw [hc]
    refine ciSup_le fun x => ?_
    rw [← dist_eq_norm]
    exact (hd' (by rwa [dist_eq_norm, add_sub_cancel_left])).le
  have iF := (𝓕 h).integrable (μ := volume)
  have small : Tendsto (fun T => ∫ a, ‖𝓕 h a‖ * c T a) atTop (𝓝 0) := by
    have k := tendsto_integral_filter_of_dominated_convergence (μ := (volume : Measure S)) (l := (atTop : Filter ℝ)) (F := fun T a => ‖𝓕 h a‖ * c T a) (f := fun _ => 0) (fun a => ‖𝓕 h a‖ * (2 * B))
      (Eventually.of_forall fun T => (iF.norm.aestronglyMeasurable.mul (cm T).aestronglyMeasurable))
      (Eventually.of_forall fun T => ae_of_all _ fun a => by
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (c0 _ _))]; exact mul_le_mul_of_nonneg_left (c_le _ _) (norm_nonneg _))
      (iF.norm.mul_const _) (ae_of_all _ fun a => by simpa using (lim a).const_mul ‖𝓕 h a‖)
    simpa using k
  filter_upwards [small.eventually (gt_mem_nhds hε)] with T hT f
  obtain ⟨v, hv⟩ : ∃ v, v = atPlace g T (mult h f) - mult h (atPlace g T f) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : S → Packet S, w = fun a => atPlace g T (mult (fun κ => ph (2 * Real.pi * ⟪a, κ⟫_ℝ)) f) - mult (fun κ => ph (2 * Real.pi * ⟪a, κ⟫_ℝ)) (atPlace g T f) := ⟨_, rfl⟩
  have e : ∀ u, ⟪u, v⟫_ℂ = ∫ a, 𝓕 h a * ⟪u, w a⟫_ℂ := fun u => by
    obtain ⟨i1, k1⟩ := inner_mult_planeWaves h ((atPlace g T).adjoint u) f
    obtain ⟨i2, k2⟩ := inner_mult_planeWaves h u (atPlace g T f)
    rw [hv, inner_sub_right, ← ContinuousLinearMap.adjoint_inner_left, k1, k2, ← integral_sub i1 i2]
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    simp only [hw]
    rw [inner_sub_right, ← ContinuousLinearMap.adjoint_inner_left (atPlace g T) _ u]; ring
  have ic : Integrable fun a => ‖𝓕 h a‖ * c T a := (iF.norm.mul_const (2 * B)).mono' (iF.norm.aestronglyMeasurable.mul (cm T).aestronglyMeasurable)
    (ae_of_all _ fun a => by rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (c0 _ _))]; exact mul_le_mul_of_nonneg_left (c_le _ _) (norm_nonneg _))
  have k : ‖v‖ * ‖v‖ ≤ ε * ‖f‖ * ‖v‖ := by
    have n1 : ‖⟪v, v⟫_ℂ‖ = ‖v‖ * ‖v‖ := by rw [inner_self_eq_norm_sq_to_K]; simp [sq]
    rw [← n1, e v]
    calc _ ≤ ∫ a, ‖𝓕 h a‖ * c T a * (‖v‖ * ‖f‖) := by
          refine norm_integral_le_of_norm_le (ic.mul_const _) (ae_of_all _ fun a => ?_)
          have := norm_planeWave_place_le tg T a (c_ge T a) f
          rw [norm_mul, mul_assoc]
          refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) (norm_nonneg _)
          rw [hw]
          calc _ ≤ ‖v‖ * (c T a * ‖f‖) := mul_le_mul_of_nonneg_left this (norm_nonneg _)
            _ = _ := by ring
      _ = (∫ a, ‖𝓕 h a‖ * c T a) * (‖v‖ * ‖f‖) := integral_mul_const _ _
      _ ≤ ε * (‖v‖ * ‖f‖) := mul_le_mul_of_nonneg_right hT.le (by positivity)
      _ = _ := by ring
  rw [← hv]
  rcases (norm_nonneg v).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · exact le_of_mul_le_mul_right k h0

/-! ## B. A smooth window of momenta -/

omit [FiniteDimensional ℝ S] in
lemma tame_schwartz (h : SchwartzMap S ℂ) : Tame h := ⟨h.continuous.measurable, by obtain ⟨C, -, hC⟩ := h.decay 0 0; exact ⟨C, fun x => by simpa using hC x⟩⟩

variable {ι : Type*} [Fintype ι]

/-- **A smooth window** that is 1 on a compact set `K` and leaves as little as we like of packets that vanish on `K`. -/
theorem exists_window {K : Set S} (cK : IsCompact K) (f : ι → Packet S) (hf : ∀ j, ∀ᵐ κ, κ ∈ K → f j κ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : SchwartzMap S ℂ, (∀ κ ∈ K, h κ = 1) ∧ (∀ κ, ‖h κ‖ ≤ 1) ∧ sizeOf₂ (fun j => mult h (f j)) ≤ ε := by
  obtain ⟨U, hU⟩ : ∃ U : ℕ → Set S, U = fun n : ℕ => Metric.thickening (1 / ((n : ℝ) + 1)) K := ⟨_, rfl⟩
  have d0 : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have UK : ⋂ n, U n = K := by
    rw [hU]
    conv_rhs => rw [← cK.isClosed.closure_eq, Metric.closure_eq_iInter_thickening' K (range fun n : ℕ => 1 / ((n : ℝ) + 1)) (by rintro _ ⟨n, rfl⟩; exact d0 n)
      (fun ε hε => by
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
        exact ⟨_, ⟨n, rfl⟩, d0 n, hn.le⟩)]
    simp
  have anti : Antitone U := by
    rw [hU]; exact fun m n h => Metric.thickening_mono (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)) _
  have small : Tendsto (fun n => ∑ j, ∫ κ in U n, ‖f j κ‖ ^ 2) atTop (𝓝 0) := by
    have one : ∀ j, Tendsto (fun n => ∫ κ in U n, ‖f j κ‖ ^ 2) atTop (𝓝 0) := fun j => by
      have k := tendsto_setIntegral_of_antitone (μ := (volume : Measure S)) (f := fun κ => ‖f j κ‖ ^ 2) (fun n => by rw [hU]; exact Metric.isOpen_thickening.measurableSet) anti
        ⟨0, (integrable_norm_sq_packet (f j)).integrableOn⟩
      rw [UK] at k
      have z : ∫ κ in K, ‖f j κ‖ ^ 2 = 0 := by
        refine setIntegral_eq_zero_of_ae_eq_zero ?_
        filter_upwards [hf j] with κ h1 h2
        rw [h1 h2]; simp
      rwa [z] at k
    simpa using tendsto_finsetSum Finset.univ fun j _ => one j
  obtain ⟨n, hn⟩ := (small.eventually (gt_mem_nhds (show 0 < ε ^ 2 by positivity))).exists
  have oU : IsOpen (U n) := by rw [hU]; exact Metric.isOpen_thickening
  have KU : K ⊆ interior (U n) := by rw [oU.interior_eq, hU]; exact Metric.self_subset_thickening (d0 n) K
  obtain ⟨g, g1, g0, gI⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) 𝓘(ℝ, S) cK.isClosed KU
  have cs : HasCompactSupport fun κ => ((g κ : ℝ) : ℂ) := by
    refine HasCompactSupport.of_support_subset_isCompact (cK.cthickening (r := 1 / ((n : ℝ) + 1))) fun κ h => ?_
    by_contra hκ
    refine h ?_
    have : κ ∉ U n := fun h' => hκ (by rw [hU] at h'; exact Metric.thickening_subset_cthickening _ _ h')
    simp [g0 κ this]
  have sm : ContDiff ℝ ∞ fun κ => ((g κ : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp g.contMDiff.contDiff
  have v : ∀ κ, cs.toSchwartzMap sm κ = ((g κ : ℝ) : ℂ) := fun κ => rfl
  have b : ∀ κ, ‖cs.toSchwartzMap sm κ‖ ≤ 1 := fun κ => by rw [v, Complex.norm_real, Real.norm_of_nonneg (gI κ).1]; exact (gI κ).2
  refine ⟨cs.toSchwartzMap sm, fun κ hκ => ?_, b, ?_⟩
  · rw [v, g1.self_of_nhdsSet κ hκ]; simp
  · refine Real.sqrt_le_iff.2 ⟨hε.le, le_trans (Finset.sum_le_sum fun j _ => ?_) hn.le⟩
    rw [norm_mult_sq (tame_schwartz _), ← integral_indicator oU.measurableSet]
    refine integral_mono ?_ ((integrable_norm_sq_packet (f j)).indicator oU.measurableSet) fun κ => ?_
    · refine (integrable_norm_sq_packet (f j)).bdd_mul (c := 1) ((tame_schwartz _).meas.norm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun κ => ?_)
      rw [Real.norm_of_nonneg (by positivity)]; exact pow_le_one₀ (norm_nonneg _) (b κ)
    · by_cases h : κ ∈ U n
      · simp only [indicator_of_mem h]
        exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (b κ))
      · simp only [indicator_of_notMem h, v, g0 κ h]; simp

/-! ## C. The window during a pulse -/

/-- What a pulse does to a smooth window of momenta. -/
lemma norm_push_window_le {L : Lasers ι S} {A B : ℝ} (hL : L.Regular A B) (A0 : 0 ≤ A) (h : SchwartzMap S ℂ) {T c : ℝ} (c0 : 0 ≤ c)
    (hc : ∀ i j f, ‖atPlace (L.profile i j) T (mult h f) - mult h (atPlace (L.profile i j) T f)‖ ≤ c * ‖f‖) (s : ℝ) (a : ι → Packet S) :
    sizeOf₂ ((fun i => mult h (L.push T s a i)) - L.push T s fun i => mult h (a i)) ≤ Fintype.card ι * (Fintype.card ι * (A * c)) * sizeOf₂ a := by
  have th := tame_schwartz h
  have m : ∀ i, Measurable fun κ => s * L.energy i κ := fun i => (hL.energy i).measurable.const_mul s
  have comm : ∀ {q : S → ℂ}, Tame q → ∀ f, mult h (mult q f) = mult q (mult h f) := fun {q} hq f => by
    rw [mult_mult th hq, mult_mult hq th]; simp only [mul_comm]
  have one : ∀ i, ‖mult h (L.push T s a i) - L.push T s (fun i => mult h (a i)) i‖ ≤ Fintype.card ι * (A * c) * sizeOf₂ a := fun i => by
    simp only [Lasers.push, map_smul, map_sum, ← smul_sub, ← Finset.sum_sub_distrib]
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (A * c * sizeOf₂ a) fun j _ => ?_).trans_eq (by rw [nsmul_eq_mul, Finset.card_univ]; ring))
    rw [norm_smul, comm (tame_ph (m i)), ← comm (tame_ph_neg (m j)), ← map_sub, norm_mult_ph (m i), mul_assoc]
    refine mul_le_mul (hL.strength_le i j s) ?_ (norm_nonneg _) A0
    rw [norm_sub_rev]
    refine (hc i j _).trans (mul_le_mul_of_nonneg_left ?_ c0)
    rw [norm_mult_ph (θ := fun κ => -(s * L.energy j κ)) (m j).neg]; exact norm_le_sizeOf₂ a j
  refine (sizeOf₂_le_sum _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => one i).trans_eq ?_)
  rw [nsmul_eq_mul, Finset.card_univ]; ring

/-- **The atoms in a smooth window of momenta don't become more during a pulse**, up to any small part of the whole, for all lasers with the same beams and the same largest strength. -/
theorem Lasers.Moves.window_le (h : SchwartzMap S ℂ) {G : ι → ι → S → ℂ} (uG : ∀ i j, UniformContinuous (G i j)) {A B : ℝ} (A0 : 0 ≤ A) (hG : ∀ i j v, ‖G i j v‖ ≤ B) {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ T in atTop, ∀ L : Lasers ι S, L.profile = G → L.Regular A B → L.Hermitian → ∀ a, L.Moves T s₀ s₁ a →
      sizeOf₂ (fun i => mult h (a s₁ i)) ≤ sizeOf₂ (fun i => mult h (a s₀ i)) + ε * sizeOf₂ (a s₀) := by
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = Fintype.card ι * (Fintype.card ι * A) * (s₁ - s₀) := ⟨_, rfl⟩
  have N0 : 0 ≤ N := by rw [hN]; have := sub_nonneg.2 hs; positivity
  obtain ⟨c, hc⟩ : ∃ c, c = ε / (N + 1) := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; positivity
  have k : ∀ᶠ T in atTop, ∀ i j f, ‖atPlace (G i j) T (mult h f) - mult h (atPlace (G i j) T f)‖ ≤ c * ‖f‖ :=
    eventually_all.2 fun i => eventually_all.2 fun j => eventually_commute h (uG i j) (hG i j) c0
  filter_upwards [k] with T hT L e hL hH a ha
  obtain ⟨Q, hQ⟩ : ∃ Q : (ι → Packet S) →L[ℂ] (ι → Packet S), Q = ContinuousLinearMap.pi fun i => mult h ∘L ContinuousLinearMap.proj i := ⟨_, rfl⟩
  have eQ : ∀ x, Q x = fun i => mult h (x i) := fun x => by rw [hQ]; rfl
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = Fintype.card ι * (Fintype.card ι * (A * c)) * sizeOf₂ (a s₀) := ⟨_, rfl⟩
  have key := _root_.PhyslibColdAtoms.Scattering.sizeOf₂_le (d := fun s => Q (a s)) (e := fun s => Q (L.push T s (a s)) - L.push T s (Q (a s))) (H := fun s => C * s) (H' := fun _ => C) (T := T) hL hH hs
    (Q.continuous.comp_continuousOn ha.cont) (fun s hs' => by
      have := ((Q.restrictScalars ℝ).hasFDerivAt (x := a s)).comp_hasDerivWithinAt s (ha.deriv s hs')
      rw [add_sub_cancel]; exact this) (by fun_prop) (fun s _ => by simpa using ((hasDerivAt_id s).const_mul C).hasDerivWithinAt) (fun s hs' => by
      rw [eQ, eQ, hC]
      refine (norm_push_window_le hL A0 h c0.le (by rw [e]; exact hT) s (a s)).trans (mul_le_mul_of_nonneg_left (ha.sizeOf₂_le hL hH ⟨hs'.1, hs'.2.le⟩) (by positivity)))
  simp only [eQ] at key
  refine key.trans (add_le_add_right ?_ _)
  have e2 : C * s₁ - C * s₀ = N * c * sizeOf₂ (a s₀) := by rw [hC, hN]; ring
  rw [e2]
  refine mul_le_mul_of_nonneg_right ?_ (sizeOf₂_nonneg _)
  rw [hc, mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

end PhyslibColdAtoms.Scattering
