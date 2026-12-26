/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.DerivedBell
import PhyslibColdAtoms.Scattering.FlightTime

/-!
# Few pairs are near the edge of a selection with an edge of finite area

## Overview

`FlightTime` needs that few pairs are so close to the edge of the selected momenta that a small change of the momentum takes them in or out. For a selection whose
edge has a finite area, the volume that such a change moves across the edge is at most the area times the change. So for a bounded amplitude the number of such pairs falls
like `1/T`. Balls have this property, and so have the pairs whose total momentum and offset both lie in such sets.

## Key results

* `EdgeArea D β` : a shift by `a` moves at most the volume `β|a|` across the edge of `D`.
* `EdgeArea.edge` : **few pairs are near such an edge**, `e = B²β/T` for amplitudes of at most `B`.
* `edgeArea_closedBall` : a ball of the radius `r` has `β = 8 r²` times the volume of the unit ball.
* `edgeArea_selected` : the pairs with a total momentum in one such set and an offset in another.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter Metric
open scoped Topology InnerProductSpace ENNReal

section General

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [MeasurableSpace S] [BorelSpace S]

/-- **An edge of finite area**: a shift by `a` moves at most the volume `β|a|` into the set or out of it. -/
def EdgeArea (D : Set S) (β : ℝ) : Prop := ∀ a : S, volume {κ | ¬(κ + a ∈ D ↔ κ ∈ D)} ≤ ENNReal.ofReal (β * ‖a‖)

omit [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] in
lemma measurableSet_crossing {D : Set S} (mD : MeasurableSet D) (a : S) : MeasurableSet {κ | ¬(κ + a ∈ D ↔ κ ∈ D)} := by
  have h1 : MeasurableSet {κ | κ + a ∈ D} := mD.preimage (measurable_add_const a)
  exact ((h1.iff mD).compl)

/-- **Few pairs are near an edge of finite area.** -/
theorem EdgeArea.edge {D : Set S} (mD : MeasurableSet D) {β B T : ℝ} (h : EdgeArea D β) (hβ : 0 ≤ β) (hT : 0 < T) {f : Packet S} (hf : ∀ᵐ κ, ‖f κ‖ ≤ B) :
    Edge D T (B ^ 2 * β / T) f := fun η => by
  classical
  obtain ⟨X, hX⟩ : ∃ X, X = {κ : S | ¬(κ + T⁻¹ • η ∈ D ↔ κ ∈ D)} := ⟨_, rfl⟩
  have mX : MeasurableSet X := hX ▸ measurableSet_crossing mD _
  have vX : volume X ≤ ENNReal.ofReal (β * ‖T⁻¹ • η‖) := hX ▸ h _
  have fin : volume X ≠ ∞ := (vX.trans_lt ENNReal.ofReal_lt_top).ne
  have pt : ∀ᵐ κ, ‖chosen D (κ + T⁻¹ • η) - chosen D κ‖ * ‖f κ‖ ^ 2 ≤ X.indicator (fun _ => B ^ 2) κ := by
    filter_upwards [hf] with κ hκ
    have hs : ‖f κ‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hκ 2
    by_cases h1 : κ + T⁻¹ • η ∈ D <;> by_cases h2 : κ ∈ D <;> simp [chosen, hX, h1, h2, hs]
  refine (integral_mono_of_nonneg (ae_of_all _ fun κ => by positivity) ((integrable_indicator_iff mX).2 (integrableOn_const fin)) pt).trans ?_
  rw [integral_indicator mX, setIntegral_const, smul_eq_mul]
  have v : volume.real X ≤ β * ‖T⁻¹ • η‖ := ENNReal.toReal_le_of_le_ofReal (by positivity) vX
  rw [norm_smul, Real.norm_of_nonneg (by positivity)] at v
  calc _ ≤ β * (T⁻¹ * ‖η‖) * B ^ 2 := mul_le_mul_of_nonneg_right v (sq_nonneg _)
    _ = B ^ 2 * β / T * ‖η‖ := by rw [div_eq_mul_inv]; ring
    _ ≤ _ := by
      have : 0 ≤ B ^ 2 * β / T := by positivity
      nlinarith

end General

/-! ## A. A ball -/

/-- The volume of the unit ball. -/
noncomputable def unitBall : ℝ := (volume : Measure Space3).real (ball 0 1)

lemma unitBall_nonneg : 0 ≤ unitBall := measureReal_nonneg

lemma volume_closedBall_eq (c : Space3) {r : ℝ} (hr : 0 ≤ r) : (volume : Measure Space3) (closedBall c r) = ENNReal.ofReal (r ^ 3 * unitBall) := by
  rw [Measure.addHaar_closedBall _ _ hr, unitBall, ENNReal.ofReal_mul (by positivity), Measure.real, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  simp

/-- **A ball** has an edge of finite area. -/
theorem edgeArea_closedBall (c : Space3) {r : ℝ} (hr : 0 ≤ r) : EdgeArea (closedBall c r) (8 * r ^ 2 * unitBall) := fun a => by
  have u0 := unitBall_nonneg
  have a0 := norm_nonneg a
  have tri : ∀ κ : Space3, dist κ c ≤ dist (κ + a) c + ‖a‖ ∧ dist (κ + a) c ≤ dist κ c + ‖a‖ := fun κ => by
    have e : dist κ (κ + a) = ‖a‖ := by rw [dist_eq_norm, sub_add_cancel_left, norm_neg]
    have h1 := dist_triangle κ (κ + a) c
    have h2 := dist_triangle (κ + a) κ c
    rw [dist_comm (κ + a) κ] at h2
    constructor <;> linarith
  rcases le_or_gt ‖a‖ r with h | h
  · have sub : {κ | ¬(κ + a ∈ closedBall c r ↔ κ ∈ closedBall c r)} ⊆ closedBall c (r + ‖a‖) \ ball c (r - ‖a‖) := fun κ hκ => by
      simp only [mem_ofPred_eq, mem_closedBall] at hκ
      simp only [Set.mem_sdiff, mem_closedBall, mem_ball, not_lt]
      obtain ⟨t1, t2⟩ := tri κ
      by_cases h1 : dist κ c ≤ r
      · have h2 : ¬ dist (κ + a) c ≤ r := fun h2 => hκ (iff_of_true h2 h1)
        constructor <;> linarith
      · have h2 : dist (κ + a) c ≤ r := by
          by_contra h2; exact hκ (iff_of_false h2 h1)
        constructor <;> linarith
    have v : (volume : Measure Space3) (ball c (r - ‖a‖)) = ENNReal.ofReal ((r - ‖a‖) ^ 3 * unitBall) := by
      rw [← Measure.addHaar_closedBall_eq_addHaar_ball, volume_closedBall_eq c (sub_nonneg.2 h)]
    refine (measure_mono sub).trans ?_
    rw [measure_sdiff (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))) measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
      volume_closedBall_eq c (by positivity), v, ← ENNReal.ofReal_sub _ (by have := sub_nonneg.2 h; positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : (r + ‖a‖) ^ 3 - (r - ‖a‖) ^ 3 ≤ 8 * r ^ 2 * ‖a‖ := by
      have h3 : ‖a‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ a0 h 2
      nlinarith [mul_le_mul_of_nonneg_right h3 a0]
    calc _ = ((r + ‖a‖) ^ 3 - (r - ‖a‖) ^ 3) * unitBall := by ring
      _ ≤ 8 * r ^ 2 * ‖a‖ * unitBall := mul_le_mul_of_nonneg_right this u0
      _ = _ := by ring
  · have sub : {κ | ¬(κ + a ∈ closedBall c r ↔ κ ∈ closedBall c r)} ⊆ (fun κ => κ + a) ⁻¹' closedBall c r ∪ closedBall c r := fun κ hκ => by
      by_contra hn
      simp only [mem_union, mem_preimage, not_or] at hn
      exact hκ (iff_of_false hn.1 hn.2)
    refine (measure_mono sub).trans ((measure_union_le _ _).trans ?_)
    rw [measure_preimage_add_right, volume_closedBall_eq c hr, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : r ^ 3 ≤ r ^ 2 * ‖a‖ := by nlinarith [mul_le_mul_of_nonneg_left h.le (sq_nonneg r)]
    nlinarith [mul_le_mul_of_nonneg_right h3 u0, mul_nonneg (mul_nonneg (sq_nonneg r) a0) u0]

/-! ## B. The pairs with a total momentum in one set and an offset in another -/

lemma TwoMasses.μ_le (M : TwoMasses) : 0 ≤ M.μ₁ ∧ M.μ₁ ≤ 1 ∧ 0 ≤ M.μ₂ ∧ M.μ₂ ≤ 1 := by
  have h1 : 0 ≤ M.μ₁ := by have := M.m₁_pos; have := M.total_pos; unfold TwoMasses.μ₁; positivity
  have h2 : 0 ≤ M.μ₂ := by have := M.m₂_pos; have := M.total_pos; unfold TwoMasses.μ₂; positivity
  have h3 := M.μ_add
  refine ⟨h1, ?_, h2, ?_⟩ <;> linarith

lemma norm_fst_snd_le (a : Both Space3 Space3) : ‖a.fst‖ ≤ ‖a‖ ∧ ‖a.snd‖ ≤ ‖a‖ := by
  have h := WithLp.prod_norm_sq_eq_of_L2 a
  constructor <;> refine le_of_sq_le_sq ?_ (norm_nonneg _) <;> rw [h] <;> nlinarith [sq_nonneg ‖a.fst‖, sq_nonneg ‖a.snd‖]

/-- The change of the total momentum and of the offset when the momenta of both atoms change by `a`. -/
lemma norm_total_offset_le (M : TwoMasses) (a : Both Space3 Space3) : ‖a.fst + a.snd‖ ≤ 2 * ‖a‖ ∧ ‖M.μ₂ • a.fst - M.μ₁ • a.snd‖ ≤ 2 * ‖a‖ := by
  obtain ⟨h1, h2⟩ := norm_fst_snd_le a
  obtain ⟨m0, m1, n0, n1⟩ := M.μ_le
  constructor
  · exact (norm_add_le _ _).trans (by linarith)
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg m0, Real.norm_of_nonneg n0]
    have := mul_le_mul n1 h1 (norm_nonneg _) zero_le_one
    have := mul_le_mul m1 h2 (norm_nonneg _) zero_le_one
    linarith

lemma measurePreserving_pair (M : TwoMasses) :
    MeasurePreserving (fun y : Space3 × Space3 => (WithLp.toLp 2 (M.split y) : Both Space3 Space3)) volume volume :=
  (WithLp.volume_preserving_toLp Space3 Space3).comp (measurePreserving_split M)

/-- **The selected pairs have an edge of finite area** when the total momenta and the offsets have. -/
theorem edgeArea_selected (M : TwoMasses) {W V : Set Space3} (mW : MeasurableSet W) (mV : MeasurableSet V) (fW : volume W ≠ ∞) (fV : volume V ≠ ∞) {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hW : EdgeArea W β) (hV : EdgeArea V γ) : EdgeArea (bothIn (M.selected W V)) (4 * β * volume.real V + 2 * γ * volume.real W) := fun a => by
  obtain ⟨P', hP⟩ : ∃ P' : Space3, P' = a.fst + a.snd := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Space3, b = M.μ₂ • a.fst - M.μ₁ • a.snd := ⟨_, rfl⟩
  have h3 : M.μ₂ = 1 - M.μ₁ := by linarith [M.μ_add]
  have mS := measurableSet_bothIn (measurableSet_selected M mW mV)
  have key : ∀ y : Space3 × Space3, ((WithLp.toLp 2 (M.split y) : Both Space3 Space3) + a ∈ bothIn (M.selected W V) ↔ y.1 + P' ∈ W ∧ y.2 + b ∈ V) := fun y => by
    have e : (WithLp.toLp 2 (M.split y) : Both Space3 Space3) + a = WithLp.toLp 2 (M.split (y.1 + P', y.2 + b)) := by
      refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
      · change M.μ₁ • y.1 + y.2 + a.fst = M.μ₁ • (y.1 + P') + (y.2 + b)
        rw [hP, hb, h3]; module
      · change M.μ₂ • y.1 - y.2 + a.snd = M.μ₂ • (y.1 + P') - (y.2 + b)
        rw [hP, hb, h3]; module
    rw [e]; exact split_mem M W V _
  have key0 : ∀ y : Space3 × Space3, ((WithLp.toLp 2 (M.split y) : Both Space3 Space3) ∈ bothIn (M.selected W V) ↔ y.1 ∈ W ∧ y.2 ∈ V) := fun y => split_mem M W V y
  rw [← (measurePreserving_pair M).measure_preimage (measurableSet_crossing mS a).nullMeasurableSet]
  obtain ⟨X, hX⟩ : ∃ X, X = {P : Space3 | ¬(P + P' ∈ W ↔ P ∈ W)} := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = {x : Space3 | ¬(x + b ∈ V ↔ x ∈ V)} := ⟨_, rfl⟩
  have sub : (fun y : Space3 × Space3 => (WithLp.toLp 2 (M.split y) : Both Space3 Space3)) ⁻¹' {κ | ¬(κ + a ∈ bothIn (M.selected W V) ↔ κ ∈ bothIn (M.selected W V))} ⊆
      (X ×ˢ V ∪ X ×ˢ ((fun x => x + b) ⁻¹' V)) ∪ W ×ˢ Y := fun y hy => by
    simp only [mem_preimage, mem_ofPred_eq, key, key0] at hy
    simp only [hX, hY, mem_union, mem_prod, mem_ofPred_eq, mem_preimage]
    tauto
  refine (measure_mono sub).trans ((measure_union_le _ _).trans ((add_le_add (measure_union_le _ _) le_rfl).trans ?_))
  rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, measure_preimage_add_right]
  obtain ⟨n1, n2⟩ := norm_total_offset_le M a
  have x1 : volume X ≤ ENNReal.ofReal (β * (2 * ‖a‖)) := by rw [hX]; exact (hW P').trans (ENNReal.ofReal_le_ofReal (by rw [hP]; gcongr))
  have y1 : volume Y ≤ ENNReal.ofReal (γ * (2 * ‖a‖)) := by rw [hY]; exact (hV b).trans (ENNReal.ofReal_le_ofReal (by rw [hb]; gcongr))
  have eV : volume V = ENNReal.ofReal (volume.real V) := (ENNReal.ofReal_toReal fV).symm
  have eW : volume W = ENNReal.ofReal (volume.real W) := (ENNReal.ofReal_toReal fW).symm
  have v0 : 0 ≤ volume.real V := measureReal_nonneg
  have w0 : 0 ≤ volume.real W := measureReal_nonneg
  rw [eV, eW]
  calc _ ≤ ENNReal.ofReal (β * (2 * ‖a‖)) * ENNReal.ofReal (volume.real V) + ENNReal.ofReal (β * (2 * ‖a‖)) * ENNReal.ofReal (volume.real V) +
        ENNReal.ofReal (volume.real W) * ENNReal.ofReal (γ * (2 * ‖a‖)) := by gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul w0, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring

end PhyslibColdAtoms.Scattering
