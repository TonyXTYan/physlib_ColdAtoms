/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.TwoSlopes

/-!
# The partial waves at a fixed distance as smooth functions of the energy

## Overview

`RegularWave` solves the radial equation by repeated integrals from the core outwards. Up to a fixed distance `b` this is an
equation `v = f₀ + K_U v - k² K₁ v` between bounded functions, whose operator can be inverted at every `k`. So the wave and its
slope at a fixed distance are smooth functions of `k`, even though the potential may jump.

## Key results

* `gainOp` : the operator `K_W`; `isUnit_one_sub_gainOp` : `1 - K_W` can be inverted.
* `LongTail.contDiff_radial` : **each partial wave and its slope at a fixed distance are smooth in `k`**.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open scoped Topology Interval BoundedContinuousFunction Nat

variable {d : ℕ} {W W' : ℝ → ℝ} {M M' c b : ℝ}

section Banach

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- `1 - T` can be inverted if a power of `T` is small. -/
lemma isUnit_one_sub_of_pow {T : X →L[ℝ] X} {n : ℕ} (h : ‖T ^ (n + 1)‖ < 1) : IsUnit (1 - T) := by
  have h2 : IsUnit (1 - T ^ (n + 1)) := isUnit_one_sub_of_norm_lt_one h
  rw [← mul_neg_geom_sum] at h2
  exact ((Commute.isUnit_mul_iff ((Commute.one_left _).sub_left
    (Commute.sum_right _ _ _ fun i _ => (Commute.refl T).pow_right i))).1 h2).1

/-- The solution of a linear equation is as smooth as the operator. -/
lemma contDiff_inverse_apply {n : WithTop ℕ∞} (A B : X →L[ℝ] X) (y : X) (hu : ∀ k : ℝ, IsUnit (A + k ^ 2 • B)) :
    ContDiff ℝ n fun k : ℝ => Ring.inverse (A + k ^ 2 • B) y := by
  refine ContDiff.clm_apply (contDiff_iff_contDiffAt.2 fun k => ?_) contDiff_const
  obtain ⟨u, hu⟩ := hu k
  have h4 := contDiffAt_ringInverse ℝ (n := n) u
  rw [hu] at h4
  have cT : ContDiff ℝ n fun k : ℝ => A + k ^ 2 • B := contDiff_const.add ((contDiff_id.pow 2).smul contDiff_const)
  exact h4.comp k cT.contDiffAt

end Banach

/-- The nearest point between `c` and `b`. -/
noncomputable def clip (c b r : ℝ) : ℝ := max c (min b r)

lemma continuous_clip : Continuous (clip c b) := by unfold clip; fun_prop

lemma clip_mem (hcb : c ≤ b) (r : ℝ) : clip c b r ∈ Icc c b := ⟨le_max_left _ _, max_le hcb (min_le_left _ _)⟩

lemma clip_of_mem {r : ℝ} (hr : r ∈ Icc c b) : clip c b r = r := by rw [clip, min_eq_right hr.2, max_eq_right hr.1]

lemma abs_gainSlope_le' (hW : BoundedBy W M) (hc : 0 ≤ c) (x : ℝ →ᵇ ℝ) {t : ℝ} (ht : c ≤ t) :
    |gainSlope d W x c t| ≤ M * ‖x‖ * (t - c) := by
  refine (abs_gainSlope_le hW x.continuous hc ht).trans ?_
  have h1 : ∫ s in c..t, M * |x s| ≤ ∫ _ in c..t, M * ‖x‖ := intervalIntegral.integral_mono_on ht
    ((continuous_const.mul x.continuous.abs).intervalIntegrable _ _) (by simp)
    fun s _ => mul_le_mul_of_nonneg_left (x.norm_coe_le_norm s) hW.nonneg
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  linarith

/-- One repeated integral, up to the distance `b`. -/
noncomputable def gainFun (d : ℕ) (W : ℝ → ℝ) (c b : ℝ) (x : ℝ → ℝ) (r : ℝ) : ℝ := ∫ t in c..clip c b r, gainSlope d W x c t

lemma continuous_gainFun (hW : BoundedBy W M) (hc : 0 ≤ c) (x : ℝ →ᵇ ℝ) : Continuous (gainFun d W c b x) :=
  (intervalIntegral.continuous_primitive (fun _ _ => (continuous_gainSlope hW x.continuous hc).intervalIntegrable _ _) c).comp
    continuous_clip

lemma abs_gainFun_le (hW : BoundedBy W M) (hc : 0 ≤ c) (hcb : c ≤ b) (x : ℝ →ᵇ ℝ) (r : ℝ) :
    ‖gainFun d W c b x r‖ ≤ M * (b - c) ^ 2 * ‖x‖ := by
  have hm := clip_mem hcb r
  have hM := hW.nonneg
  have h1 : ∀ t ∈ Ι c (clip c b r), ‖gainSlope d W x c t‖ ≤ M * ‖x‖ * (b - c) := fun t ht => by
    rw [uIoc_of_le hm.1] at ht
    refine (abs_gainSlope_le' hW hc x ht.1.le).trans ?_
    have := ht.2.trans hm.2
    gcongr
  refine (intervalIntegral.norm_integral_le_of_norm_le_const h1).trans ?_
  rw [abs_of_nonneg (sub_nonneg.2 hm.1)]
  have h2 : clip c b r - c ≤ b - c := by linarith [hm.2]
  have h3 : 0 ≤ b - c := sub_nonneg.2 hcb
  calc M * ‖x‖ * (b - c) * (clip c b r - c) ≤ M * ‖x‖ * (b - c) * (b - c) := by gcongr
    _ = _ := by ring

lemma gained_add (hW : BoundedBy W M) {x y : ℝ → ℝ} (hx : Continuous x) (hy : Continuous y) (r : ℝ) :
    gained d W (fun s => x s + y s) c r = gained d W x c r + gained d W y c r := by
  rw [gained, gained, gained, ← intervalIntegral.integral_add (intervalIntegrable_gained hW hx _ _) (intervalIntegrable_gained hW hy _ _)]
  exact intervalIntegral.integral_congr fun s _ => by ring

lemma gained_smul (m : ℝ) (x : ℝ → ℝ) (r : ℝ) : gained d W (fun s => m * x s) c r = m * gained d W x c r := by
  rw [gained, gained, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun s _ => by ring

lemma gainSlope_eq (W x : ℝ → ℝ) (t : ℝ) : gainSlope d W x c t = gained d W x c (max c t) / max c t ^ d := by
  rcases le_total t c with h | h
  · rw [gainSlope_of_le _ _ h, max_eq_left h, gained, intervalIntegral.integral_same, zero_div]
  · rw [gainSlope_of_ge _ _ h, max_eq_right h]

/-- **The operator of repeated integrals.** -/
noncomputable def gainOp (d : ℕ) (hW : BoundedBy W M) (hc : 0 ≤ c) (hcb : c ≤ b) : (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun x => BoundedContinuousFunction.ofNormedAddCommGroup (gainFun d W c b x) (continuous_gainFun hW hc x) _
        (abs_gainFun_le hW hc hcb x)
      map_add' := fun x y => by
        ext r
        change gainFun d W c b (fun s => x s + y s) r = gainFun d W c b x r + gainFun d W c b y r
        rw [gainFun, gainFun, gainFun, ← intervalIntegral.integral_add
          ((continuous_gainSlope hW x.continuous hc).intervalIntegrable _ _) ((continuous_gainSlope hW y.continuous hc).intervalIntegrable _ _)]
        exact intervalIntegral.integral_congr fun t _ => by
          simp only [gainSlope_eq, gained_add hW x.continuous y.continuous, add_div]
      map_smul' := fun m x => by
        ext r
        change gainFun d W c b (fun s => m * x s) r = m * gainFun d W c b x r
        rw [gainFun, gainFun, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun t _ => by simp only [gainSlope_eq, gained_smul, mul_div_assoc] }
    (M * (b - c) ^ 2) fun x => (BoundedContinuousFunction.norm_le
      (mul_nonneg (mul_nonneg hW.nonneg (sq_nonneg _)) (norm_nonneg _))).2 fun r => abs_gainFun_le hW hc hcb x r

lemma gainOp_apply (hW : BoundedBy W M) (hc : 0 ≤ c) (hcb : c ≤ b) (x : ℝ →ᵇ ℝ) (r : ℝ) :
    gainOp d hW hc hcb x r = gainFun d W c b x r := rfl

lemma gained_congr' {x y : ℝ → ℝ} {t : ℝ} (ht : c ≤ t) (h : ∀ s ∈ Icc c t, x s = y s) : gained d W x c t = gained d W y c t := by
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht] at hs
  simp only [h s hs]

/-- Repeating the operator gives the terms of the wave. -/
lemma gainOp_pow_apply (hW : BoundedBy W M) (hc : 0 ≤ c) (hcb : c ≤ b) (x : ℝ →ᵇ ℝ) (n : ℕ) :
    ∀ r ∈ Icc c b, (gainOp d hW hc hcb ^ n) x r = regTerm d W c x n r := by
  induction n with
  | zero => intro r _; rfl
  | succ n ih =>
    intro r hr
    rw [pow_succ', mul_apply_eq_comp, gainOp_apply, gainFun, clip_of_mem hr]
    change _ = ∫ t in c..r, gainSlope d W (regTerm d W c x n) c t
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hr.1] at ht
    simp only [gainSlope_eq, max_eq_right ht.1]
    rw [gained_congr' (y := regTerm d W c x n) ht.1 fun s hs => ih s ⟨hs.1, hs.2.trans (ht.2.trans hr.2)⟩]

/-- **`1 - K_W` can be inverted**, however large the potential is. -/
lemma isUnit_one_sub_gainOp (hW : BoundedBy W M) (hc : 0 ≤ c) (hcb : c ≤ b) : IsUnit (1 - gainOp d hW hc hcb) := by
  have hM := hW.nonneg
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (M * (b - c) ^ 2) ^ (n + 1) / (n + 1)! < 1 :=
    (((FloorSemiring.tendsto_pow_div_factorial_atTop (M * (b - c) ^ 2)).comp (tendsto_add_atTop_nat 1)).eventually_lt_const one_pos).exists
  have h1 : ‖gainOp d hW hc hcb ^ (n + 1)‖ < 1 := by
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (M := (M * (b - c) ^ 2) ^ (n + 1) / (n + 1)!) (by positivity) fun x => ?_) hn
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun r => ?_
    have e : (gainOp d hW hc hcb ^ (n + 1)) x r = (gainOp d hW hc hcb ^ (n + 1)) x (clip c b r) := by
      rw [pow_succ', mul_apply_eq_comp, gainOp_apply, gainOp_apply, gainFun, gainFun, clip_of_mem (clip_mem hcb r)]
    rw [e, gainOp_pow_apply hW hc hcb x (n + 1) _ (clip_mem hcb r)]
    have h3 := clip_mem hcb r
    refine (abs_regTerm_le hW x.continuous hc (L := b) (B := ‖x‖) (fun r _ => x.norm_coe_le_norm r) (n + 1) _ h3).trans ?_
    have h4 : clip c b r - c ≤ b - c := by linarith [h3.2]
    have h5 : 0 ≤ clip c b r - c := by linarith [h3.1]
    calc ‖x‖ * M ^ (n + 1) / (n + 1)! * (clip c b r - c) ^ (2 * (n + 1)) ≤ ‖x‖ * M ^ (n + 1) / (n + 1)! * (b - c) ^ (2 * (n + 1)) := by gcongr
      _ = _ := by rw [mul_pow, ← pow_mul]; ring
  exact isUnit_one_sub_of_pow h1

/-- The operators for `W` and `W - m`. -/
lemma gained_sub_const (hW : BoundedBy W M) (m : ℝ) {x : ℝ → ℝ} (hx : Continuous x) (r : ℝ) :
    gained d (fun s => W s - m) x c r = gained d W x c r - m * gained d (fun _ => 1) x c r := by
  have h1 : BoundedBy (fun _ : ℝ => (1 : ℝ)) 1 := ⟨measurable_const, fun _ => by simp⟩
  rw [gained, gained, gained, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (intervalIntegrable_gained hW hx _ _)
    ((intervalIntegrable_gained h1 hx _ _).const_mul m)]
  exact intervalIntegral.integral_congr fun s _ => by ring

/-- The gained slope at a fixed distance as a linear map. -/
noncomputable def gainAt (d : ℕ) (hW : BoundedBy W M) (hc : 0 ≤ c) (hcb : c ≤ b) : (ℝ →ᵇ ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x => gained d W x c b
      map_add' := fun x y => gained_add hW x.continuous y.continuous b
      map_smul' := fun m x => gained_smul m x b } (b ^ d * M * (b - c)) fun x => by
    have h1 : ∀ s ∈ Ι c b, ‖s ^ d * (W s * x s)‖ ≤ b ^ d * (M * ‖x‖) := fun s hs => by
      rw [uIoc_of_le hcb] at hs
      have hs0 : 0 ≤ s := hc.trans hs.1.le
      have hb0 : 0 ≤ b := hs0.trans hs.2
      rw [norm_mul, norm_mul, norm_pow, Real.norm_of_nonneg hs0]
      have h2 := hW.abs_le s
      have h3 := x.norm_coe_le_norm s
      have := hW.nonneg
      have := hs.2
      rw [Real.norm_eq_abs]
      gcongr
    refine (intervalIntegral.norm_integral_le_of_norm_le_const h1).trans (le_of_eq ?_)
    rw [abs_of_nonneg (sub_nonneg.2 hcb)]
    ring

namespace LongTail

variable (L : LongTail)

/-- **Each partial wave and its slope at a fixed distance are smooth functions of the wave number.** -/
theorem contDiff_regular (d : ℕ) {b : ℝ} (hb : L.core ≤ b) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun k => L.regular d k b) ∧ ContDiff ℝ n fun k => L.flux d k b := by
  have hc := L.core_nonneg
  have h1 : BoundedBy (fun _ : ℝ => (1 : ℝ)) 1 := ⟨measurable_const, fun _ => by simp⟩
  have hU : BoundedBy L.U L.bound := L.boundedBy
  have hW := fun k => L.coeff_boundedBy k
  have hf := (L.cut L.core le_rfl).continuous_regStart d
  -- a bounded version of a continuous function
  classical
  let bd : (ℝ → ℝ) → ℝ →ᵇ ℝ := fun f => if h : Continuous f then
    BoundedContinuousFunction.mkOfCompact (α := Icc L.core b) ⟨fun r => f r, h.comp continuous_subtype_val⟩ |>.compContinuous
      ⟨fun r => ⟨clip L.core b r, clip_mem hb r⟩, continuous_clip.subtype_mk _⟩ else 0
  have hbd : ∀ {f : ℝ → ℝ}, Continuous f → ∀ r, bd f r = f (clip L.core b r) := fun {f} hf r => by
    simp only [bd, dite_eq_left hf]; rfl
  set T : ℝ → (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ) := fun k => 1 - gainOp d hU hc hb + k ^ 2 • gainOp d h1 hc hb with hT
  have eT : ∀ k, T k = 1 - gainOp d (hW k) hc hb := fun k => by
    ext x r
    change x r - gainFun d L.U L.core b x r + k ^ 2 * gainFun d (fun _ => 1) L.core b x r = x r - gainFun d (L.coeff k) L.core b x r
    have h2 : gainFun d (L.coeff k) L.core b x r = gainFun d L.U L.core b x r - k ^ 2 * gainFun d (fun _ => 1) L.core b x r := by
      rw [gainFun, gainFun, gainFun, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
        ((continuous_gainSlope hU x.continuous hc).intervalIntegrable _ _)
        (((continuous_gainSlope h1 x.continuous hc).intervalIntegrable _ _).const_mul _)]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [gainSlope_eq]
      rw [show L.coeff k = fun s => L.U s - k ^ 2 from rfl, gained_sub_const hU (k ^ 2) x.continuous]
      ring
    rw [h2]; ring
  have hv : ∀ k, Continuous (L.regular d k) := fun k => continuous_regWave (d := d) (hW k) hf hc
  obtain ⟨v, hvdef⟩ : ∃ v : ℝ → ℝ →ᵇ ℝ, ∀ k, v k = bd (L.regular d k) := ⟨_, fun _ => rfl⟩
  have ev : ∀ k, v k = Ring.inverse (T k) (bd ((L.cut L.core le_rfl).regStart d)) := fun k => by
    have hu : IsUnit (T k) := by rw [eT]; exact isUnit_one_sub_gainOp (hW k) hc hb
    have h2 : T k (v k) = bd ((L.cut L.core le_rfl).regStart d) := by
      rw [eT]
      ext r
      change v k r - gainFun d (L.coeff k) L.core b (v k) r = _
      rw [hbd hf, hvdef, hbd (hv k)]
      have hr := clip_mem hb r
      have h3 := regWave_eq (d := d) (hW k) hf hc (clip L.core b r)
      change L.regular d k (clip L.core b r) = _ at h3
      rw [h3, gainFun]
      have h4 : ∫ t in L.core..clip L.core b r, gainSlope d (L.coeff k) (bd (L.regular d k)) L.core t =
          ∫ t in L.core..clip L.core b r, gainSlope d (L.coeff k) (L.regular d k) L.core t := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le hr.1] at ht
        simp only [gainSlope_eq, max_eq_right ht.1]
        rw [gained_congr' (y := L.regular d k) ht.1 fun s hs => ?_]
        rw [hbd (hv k), clip_of_mem ⟨hs.1, hs.2.trans (ht.2.trans hr.2)⟩]
      rw [h4]
      exact add_sub_cancel_right _ _
    have h3 := congrArg (fun S : (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ) => S (v k)) (Ring.inverse_mul_cancel _ hu)
    simp only [mul_apply_eq_comp, one_apply_eq_self] at h3
    rw [← h3, h2]
  have cv : ContDiff ℝ n v := by
    rw [funext ev]
    exact contDiff_inverse_apply (1 - gainOp d hU hc hb) (gainOp d h1 hc hb) _ fun k => by
      have := eT k
      simp only [hT] at this
      rw [this]
      exact isUnit_one_sub_gainOp (hW k) hc hb
  constructor
  · have e : (fun k => L.regular d k b) = fun k => BoundedContinuousFunction.evalCLM ℝ b (v k) := funext fun k => by
      change _ = v k b
      rw [hvdef, hbd (hv k), clip_of_mem (right_mem_Icc.2 hb)]
    rw [e]
    exact (BoundedContinuousFunction.evalCLM ℝ b).contDiff.comp cv
  · have e : (fun k => L.flux d k b) = fun k => (L.cut L.core le_rfl).slopeStart +
        (gainAt d hU hc hb (v k) - k ^ 2 * gainAt d h1 hc hb (v k)) := funext fun k => by
      rw [flux]
      congr 1
      change _ = gained d L.U (v k) L.core b - k ^ 2 * gained d (fun _ => 1) (v k) L.core b
      rw [← gained_sub_const hU (k ^ 2) (v k).continuous]
      refine gained_congr' hb fun s hs => ?_
      rw [hvdef, hbd (hv k), clip_of_mem hs]
    rw [e]
    exact contDiff_const.add (((gainAt d hU hc hb).contDiff.comp cv).sub ((contDiff_id.pow 2).mul ((gainAt d h1 hc hb).contDiff.comp cv)))

theorem contDiff_radial (l : ℕ) {b : ℝ} (hb : L.core ≤ b) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun k => L.radial l k b) ∧ ContDiff ℝ n fun k => L.radialSlope l k b := by
  obtain ⟨h1, h2⟩ := L.contDiff_regular (2 * l + 2) hb (n := n)
  exact ⟨contDiff_const.mul h1, (contDiff_const.mul h1).add (h2.div_const _)⟩

end LongTail

end PhyslibColdAtoms.Scattering
