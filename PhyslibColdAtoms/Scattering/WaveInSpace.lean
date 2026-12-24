/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.HighWaveSeries
import PhyslibColdAtoms.Scattering.SeriesInSpace
import PhyslibColdAtoms.Scattering.TailAllWaves

/-!
# The scattering wave of two atoms in space

## Overview

`HigherWaves` and `TailAllWaves` add up the partial amplitudes `f_l`. Here the partial waves
themselves are added up in space,

`ψ(x) = Σ_l (2l+1) i^l u_l(r)/((A_l - iB_l) kr) P_l(cos ϑ)`,

with `A_l ŝ_l + B_l ĉ_l` the form of `u_l` far away. For any bounded potential, hard core included,
with `|U| ≤ D/r⁶` from some distance on, and at any energy, the series converges and `ψ` solves
`Δψ = (U - k²)ψ`. No condition on the low waves is needed. `WaveFarAway` shows that `ψ` is the plane
wave plus an outgoing one.

## Key results

* `LongTail.waveInSpace` : the wave.
* `LongTail.waveInSpace_core` : it is zero at the surface of a hard core.
* `LongTail.laplacian_waveInSpace` : it solves the equation of the relative motion.

## Hypotheses

The equation is shown at every point outside the core where the potential is continuous, except at
the centre `x = 0` when there is no core.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter Constants InnerProductSpace Laplacian
open scoped Topology Interval

/-! ## A. From the radial functions to `u/r` -/

/-- `u/r` and its slope are bounded with a Lipschitz constant, in terms of a bound on `u` and `u'`. -/
lemma TailWave.exists_boundedLip {U : ℝ → ℝ} {k a b W : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hW : ∀ r, |U r - k ^ 2| ≤ W) : ∃ C, 0 ≤ C ∧ ∀ (l : ℕ) (u p : ℝ → ℝ) (Q : ℝ),
      TailWave U l k a u p → 0 ≤ Q → (∀ r ∈ Icc a b, |u r| ≤ Q ∧ |p r| ≤ Q) →
      BoundedLip (Ioo a b) (fun r => u r / r) (C * (l + 1) ^ 2 * Q) ∧
        BoundedLip (Ioo a b) (fun r => p r / r - u r / r ^ 2) (C * (l + 1) ^ 2 * Q) := by
  have hW0 : 0 ≤ W := (abs_nonneg _).trans (hW 0)
  set α := a⁻¹ with hα
  have hα0 : 0 < α := inv_pos.2 ha
  set C := (α ^ 2 + W) * α + 2 * α ^ 2 + 2 * α ^ 3 + α with hC
  refine ⟨C, by positivity, fun l u p Q hT hQ hb => ?_⟩
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hq1 : 1 ≤ ((l : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
  have inv_le : ∀ r ∈ Icc a b, r⁻¹ ≤ α := fun r hr => inv_anti₀ ha hr.1
  -- the slope, and the second derivative where it exists
  have d0 : ∀ r ∈ Icc a b, HasDerivAt (fun r => u r / r) (p r / r - u r / r ^ 2) r := fun r hr => by
    have hr0 := (ha.trans_le hr.1).ne'
    refine ((hT.hasDerivAt r hr.1).div (hasDerivAt_id' r) hr0).congr_deriv ?_
    field_simp
  have d1 : ∀ᵐ r, r ∈ Ioo a b → HasDerivAt (fun r => p r / r - u r / r ^ 2)
      ((l * (l + 1) / r ^ 2 + (U r - k ^ 2)) * u r / r - 2 * p r / r ^ 2 + 2 * u r / r ^ 3) r := by
    filter_upwards [hT.eq] with r hr hrab
    have hr0 := (ha.trans hrab.1).ne'
    refine (((hr hrab.1).div (hasDerivAt_id' r) hr0).sub ((hT.hasDerivAt r hrab.1.le).div
      (hasDerivAt_pow 2 r) (pow_ne_zero 2 hr0))).congr_deriv ?_
    push_cast
    field_simp
    ring
  -- their sizes
  have b0 : ∀ r ∈ Icc a b, |u r / r| ≤ α * Q := fun r hr => by
    have hr0 := ha.trans_le hr.1
    rw [abs_div, abs_of_pos hr0, div_eq_mul_inv, mul_comm]
    exact mul_le_mul (inv_le r hr) (hb r hr).1 (abs_nonneg _) hα0.le
  have b1 : ∀ r ∈ Icc a b, |p r / r - u r / r ^ 2| ≤ (α + α ^ 2) * Q := fun r hr => by
    have hr0 := ha.trans_le hr.1
    have h1 := inv_le r hr
    have hi : 0 < r⁻¹ := inv_pos.2 hr0
    calc |p r / r - u r / r ^ 2| ≤ |p r| * r⁻¹ + |u r| * r⁻¹ ^ 2 := by
          refine (abs_sub _ _).trans (le_of_eq ?_)
          rw [abs_div, abs_div, abs_of_pos hr0, abs_of_pos (pow_pos hr0 2), inv_pow]
          rfl
      _ ≤ Q * α + Q * α ^ 2 := by gcongr; exacts [(hb r hr).2, (hb r hr).1]
      _ = _ := by ring
  have b2 : ∀ r ∈ Icc a b, |(l * (l + 1) / r ^ 2 + (U r - k ^ 2)) * u r / r - 2 * p r / r ^ 2 +
      2 * u r / r ^ 3| ≤ C * (l + 1) ^ 2 * Q := fun r hr => by
    have hr0 := ha.trans_le hr.1
    have h1 := inv_le r hr
    have hi : 0 < r⁻¹ := inv_pos.2 hr0
    have hl2 : (l : ℝ) * (l + 1) ≤ (l + 1) ^ 2 := by nlinarith
    calc |(l * (l + 1) / r ^ 2 + (U r - k ^ 2)) * u r / r - 2 * p r / r ^ 2 + 2 * u r / r ^ 3|
        ≤ (l * (l + 1) * r⁻¹ ^ 2 + |U r - k ^ 2|) * |u r| * r⁻¹ + 2 * |p r| * r⁻¹ ^ 2 +
            2 * |u r| * r⁻¹ ^ 3 := by
          have e : (l * (l + 1) / r ^ 2 + (U r - k ^ 2)) * u r / r - 2 * p r / r ^ 2 + 2 * u r / r ^ 3 =
              (l * (l + 1) * r⁻¹ ^ 2 + (U r - k ^ 2)) * u r * r⁻¹ - 2 * p r * r⁻¹ ^ 2 +
                2 * u r * r⁻¹ ^ 3 := by
            simp only [div_eq_mul_inv, inv_pow]
          rw [e]
          refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) ?_)
          · rw [abs_mul, abs_mul, abs_of_pos hi]
            gcongr
            refine (abs_add_le _ _).trans (le_of_eq ?_)
            rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ l * (l + 1) * r⁻¹ ^ 2)]
          · rw [abs_mul, abs_mul, abs_two, abs_of_pos (pow_pos hi 2)]
          · rw [abs_mul, abs_mul, abs_two, abs_of_pos (pow_pos hi 3)]
      _ ≤ ((l + 1) ^ 2 * α ^ 2 + (l + 1) ^ 2 * W) * Q * α + 2 * ((l + 1) ^ 2 * Q) * α ^ 2 +
            2 * ((l + 1) ^ 2 * Q) * α ^ 3 := by
          have h3 := hb r hr
          have h4 : Q ≤ ((l : ℝ) + 1) ^ 2 * Q := le_mul_of_one_le_left hQ hq1
          have h5 : |U r - k ^ 2| ≤ ((l : ℝ) + 1) ^ 2 * W := (hW r).trans (le_mul_of_one_le_left hW0 hq1)
          have h6 := h3.1.trans h4
          have h7 := h3.2.trans h4
          gcongr
          exact h3.1
      _ ≤ _ := by
          rw [hC]
          have : 0 ≤ α * ((l + 1) ^ 2 * Q) := by positivity
          linarith
  have hX : ∀ y : ℝ, 0 ≤ y → y ≤ C → y * Q ≤ C * (l + 1) ^ 2 * Q := fun y hy hyC => by
    have h1 : y ≤ C * (l + 1) ^ 2 := by
      calc y ≤ C * 1 := by rw [mul_one]; exact hyC
        _ ≤ _ := by gcongr
    exact mul_le_mul_of_nonneg_right h1 hQ
  have hαC : α ≤ C := by
    rw [hC]; have : 0 ≤ (α ^ 2 + W) * α + 2 * α ^ 2 + 2 * α ^ 3 := by positivity
    linarith
  have hαC' : α + α ^ 2 ≤ C := by
    rw [hC]; have : 0 ≤ (α ^ 2 + W) * α + α ^ 2 + 2 * α ^ 3 := by positivity
    linarith
  -- a Lipschitz constant from a bound on the slope
  have lip : ∀ {f f' : ℝ → ℝ} {M : ℝ}, (∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      AbsolutelyContinuousOnInterval f x y) → (∀ᵐ r, r ∈ Ioo a b → HasDerivAt f (f' r) r ∧ |f' r| ≤ M) →
      ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, ‖f x - f y‖ ≤ M * ‖x - y‖ := by
    intro f f' M hf hd
    have key : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, x ≤ y → |f y - f x| ≤ M * (y - x) := fun x hx y hy hxy => by
      have h1 := abs_sub_le_of_ac (g := fun r => M * r) (g' := fun _ => M) hxy
        (hf x (Ioo_subset_Icc_self hx) y (Ioo_subset_Icc_self hy))
        (fun z _ => by simpa using (hasDerivAt_id z).const_mul M) continuousOn_const (by
          filter_upwards [hd] with r hr hrxy using hr ⟨hx.1.trans hrxy.1, hrxy.2.trans hy.2⟩)
      linarith
    intro x hx y hy
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    rcases le_total x y with h | h
    · rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 h)]; exact key x hx y hy h
    · rw [abs_of_nonneg (sub_nonneg.2 h)]; exact key y hy x hx h
  have ne : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∀ z ∈ uIcc x y, z ≠ 0 := fun x hx y hy z hz =>
    (ha.trans_le (uIcc_subset_Icc hx hy hz).1).ne'
  have acu : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, AbsolutelyContinuousOnInterval u x y := fun x hx y hy =>
    (hT.ac_value le_rfl hab).mono (by rw [uIcc_of_le hab]; exact uIcc_subset_Icc hx hy)
  have acp : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, AbsolutelyContinuousOnInterval p x y := fun x hx y hy =>
    (hT.ac_slope le_rfl hab).mono (by rw [uIcc_of_le hab]; exact uIcc_subset_Icc hx hy)
  have ac1 : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, AbsolutelyContinuousOnInterval (fun r => u r / r) x y :=
    fun x hx y hy => by
      have h := (acu x hx y hy).mul (ShortRange.ac_inv_pow 1 (ne x hx y hy))
      refine h.congr fun z _ => ?_
      simp [div_eq_mul_inv]
  have ac2 : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      AbsolutelyContinuousOnInterval (fun r => p r / r - u r / r ^ 2) x y := fun x hx y hy => by
    have h := ((acp x hx y hy).mul (ShortRange.ac_inv_pow 1 (ne x hx y hy))).sub
      ((acu x hx y hy).mul (ShortRange.ac_inv_pow 2 (ne x hx y hy)))
    refine h.congr fun z _ => ?_
    simp [div_eq_mul_inv]
  refine ⟨⟨fun r hr => (b0 r (Ioo_subset_Icc_self hr)).trans (hX α hα0.le hαC),
    lip ac1 (ae_of_all _ fun r hr => ⟨d0 r (Ioo_subset_Icc_self hr),
      (b1 r (Ioo_subset_Icc_self hr)).trans (hX _ (by positivity) hαC')⟩)⟩,
    ⟨fun r hr => (b1 r (Ioo_subset_Icc_self hr)).trans (hX _ (by positivity) hαC'),
      lip (f' := fun r => (l * (l + 1) / r ^ 2 + (U r - k ^ 2)) * u r / r - 2 * p r / r ^ 2 +
        2 * u r / r ^ 3) ac2 ?_⟩⟩
  filter_upwards [d1] with r hr hrab
  exact ⟨hr hrab, b2 r (Ioo_subset_Icc_self hrab)⟩

/-! ## B. The wave -/

namespace LongTail

variable (L : LongTail)

/-- The factor `A_l - iB_l` far away, by which the wave is divided so that its incoming part is that
of the plane wave. -/
noncomputable def farFactor (l : ℕ) (k : ℝ) : ℂ := L.farSin l k - Complex.I * L.farCos l k

lemma norm_farFactor (l : ℕ) (k : ℝ) : ‖L.farFactor l k‖ = L.farNorm l k := by
  rw [farNorm, ← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
  congr 1
  simp [farFactor]
  ring

/-- One term of the wave in space, `(2l+1) i^l u_l(r)/((A_l - iB_l) kr) P_l(cos ϑ)`. -/
noncomputable def spaceTerm (k : ℝ) (e : Space3) (l : ℕ) (x : Space3) : ℂ :=
  (2 * l + 1) * Complex.I ^ l / L.farFactor l k *
    (L.radial l k ‖x‖ / (k * ‖x‖) * legendre l (cosAngle e x) : ℝ)

/-- **The wave of the relative motion** at wave number `k` for a beam along `e`: the series of all
partial waves in space. -/
noncomputable def waveInSpace (k : ℝ) (e x : Space3) : ℂ := ∑' l, L.spaceTerm k e l x

/-- At the surface of a hard core the wave is zero. -/
theorem waveInSpace_core (k : ℝ) (e : Space3) (hc : L.core ≠ 0) {x : Space3} (hx : ‖x‖ = L.core) :
    L.waveInSpace k e x = 0 := by
  have h : ∀ l, L.spaceTerm k e l x = 0 := fun l => by
    have h1 := (radial_eq_cut (L := L) (R := L.core) le_rfl l k ⟨le_rfl, le_rfl⟩).1
    have h2 : (L.cut L.core le_rfl).regular (2 * l + 2) k L.core = 0 :=
      (L.cut L.core le_rfl).regular_core _ k hc
    rw [ShortRange.radial, h2, mul_zero] at h1
    rw [spaceTerm, hx, h1]
    simp
  rw [waveInSpace, tsum_congr h, tsum_zero]

variable {L} {D R k : ℝ} (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6) (hk : 0 < k)
include hR hD

/-- One constant for the tail from the core on. -/
lemma exists_tail_const : ∃ D', ∀ r, L.core < r → |L.U r| ≤ D' / r ^ 6 := by
  have hR0 : 0 < R := L.core_nonneg.trans_lt hR
  have hD0 : 0 ≤ D := TailWave.tail_const_nonneg hR0 hD
  have hb := L.boundedBy.nonneg
  refine ⟨D + L.bound * R ^ 6, fun r hr => ?_⟩
  have hr0 := L.core_nonneg.trans_lt hr
  rcases lt_or_ge R r with h | h
  · refine (hD r h).trans ?_
    gcongr
    have : 0 ≤ L.bound * R ^ 6 := by positivity
    linarith
  · rw [le_div_iff₀ (by positivity)]
    calc |L.U r| * r ^ 6 ≤ L.bound * R ^ 6 := by gcongr; exact L.boundedBy.abs_le r
      _ ≤ _ := by linarith

include hk

lemma farNorm_pos (l : ℕ) : 0 < L.farNorm l k := by
  obtain ⟨-, -, h⟩ := tendsto_factors hR hD hk l
  refine Real.sqrt_pos.2 ?_
  rcases h with h | h <;> positivity

lemma farFactor_ne_zero (l : ℕ) : L.farFactor l k ≠ 0 := by
  rw [← norm_pos_iff, norm_farFactor]
  exact farNorm_pos hR hD hk l

/-- **Sizes for every wave near a given distance**, with a convergent sum. -/
lemma exists_sizes {a b : ℝ} (ha : L.core < a) (hab : a ≤ b) : ∃ Q : ℕ → ℝ, (∀ l, 0 ≤ Q l) ∧
    (∀ l, ∀ r ∈ Icc a b, |L.radial l k r| ≤ Q l * L.farNorm l k ∧
      |L.radialSlope l k r| ≤ Q l * L.farNorm l k) ∧
    Summable fun l : ℕ => ((l : ℝ) + 1) ^ 7 * Q l := by
  obtain ⟨D', hD'⟩ := exists_tail_const hR hD
  obtain ⟨K, hK0, hK⟩ := exists_value_bound hD' hk ha hab
  obtain ⟨N, hN⟩ := eventually_atTop.1 hK
  have ha0 := L.core_nonneg.trans_lt ha
  -- any single wave
  have h1 : ∀ l, ∃ q, 0 ≤ q ∧ ∀ r ∈ Icc a b, |L.radial l k r| ≤ q * L.farNorm l k ∧
      |L.radialSlope l k r| ≤ q * L.farNorm l k := fun l => by
    have hT := L.tailWave l k ha
    have cu : ContinuousOn (L.radial l k) (Icc a b) := fun r hr =>
      (hT.hasDerivAt r hr.1).continuousAt.continuousWithinAt
    have cp : ContinuousOn (L.radialSlope l k) (Icc a b) := by
      have := (hT.ac b hab).continuousOn
      rwa [uIcc_of_le hab] at this
    obtain ⟨C₁, h₁⟩ := isCompact_Icc.exists_bound_of_continuousOn cu
    obtain ⟨C₂, h₂⟩ := isCompact_Icc.exists_bound_of_continuousOn cp
    have hn := farNorm_pos hR hD hk l
    refine ⟨max 0 (max C₁ C₂) / L.farNorm l k, by positivity, fun r hr => ?_⟩
    rw [div_mul_cancel₀ _ hn.ne']
    exact ⟨(h₁ r hr).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (h₂ r hr).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  choose q hq0 hq using h1
  refine ⟨fun l => if N ≤ l then K * (((l : ℝ) + 1) ^ 9)⁻¹ else q l, fun l => ?_, fun l r hr => ?_, ?_⟩
  · dsimp only; split_ifs
    · positivity
    · exact hq0 l
  · dsimp only; split_ifs with h
    · exact hN l h r hr
    · exact hq l r hr
  · have h2 : Summable fun l : ℕ => K * (((l : ℝ) + 1) ^ 2)⁻¹ := by
      have h3 := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (one_lt_two))
      refine (h3.mul_left K).congr fun l => ?_
      push_cast
      rw [one_div]
    refine h2.congr_atTop ?_
    filter_upwards [eventually_ge_atTop N] with l hl
    rw [ite_eq_left hl]
    field_simp

variable {e : Space3} (he : ‖e‖ = 1)
include he

/-- **The sum of all partial waves solves the equation of the relative motion**, `Δψ = (U - k²)ψ`,
at every point outside the core, apart from the centre, where the potential is continuous. There is
no condition on the energy or on the depth of the potential. -/
theorem laplacian_waveInSpace {x : Space3} (hx : x ≠ 0) (hcx : L.core < ‖x‖)
    (hc : ContinuousAt L.U ‖x‖) :
    TwiceDiffAt (L.waveInSpace k e) x ∧
      (Δ (L.waveInSpace k e)) x = (L.coeff k ‖x‖ : ℝ) * L.waveInSpace k e x := by
  -- a shell around the point
  obtain ⟨a, ha, hax⟩ := exists_between hcx
  have ha0 := L.core_nonneg.trans_lt ha
  set b := ‖x‖ + 1 with hb
  have hxb : ‖x‖ < b := by linarith
  have hab : a ≤ b := (hax.trans hxb).le
  have hI : Ioo a b ∈ 𝓝 ‖x‖ := Ioo_mem_nhds hax hxb
  obtain ⟨Q, hQ0, hQ, hQs⟩ := exists_sizes hR hD hk ha hab
  obtain ⟨C, hC0, hC⟩ := TailWave.exists_boundedLip (U := L.U) (k := k) ha0 hab
    (W := L.bound + k ^ 2) (fun r => (L.coeff_boundedBy k).abs_le r)
  have hn := fun l => farNorm_pos hR hD hk l
  -- the radial functions, divided by their amplitude
  set w : ℕ → ℝ := fun l => (k * L.farNorm l k)⁻¹ with hw
  have hw0 : ∀ l, 0 < w l := fun l => inv_pos.2 (mul_pos hk (hn l))
  have hbl := fun l => hC l (L.radial l k) (L.radialSlope l k) (Q l * L.farNorm l k)
    (L.tailWave l k ha) (mul_nonneg (hQ0 l) (hn l).le) (hQ l)
  have scale : ∀ (l : ℕ) {f : ℝ → ℝ}, BoundedLip (Ioo a b) f (C * (l + 1) ^ 2 * (Q l * L.farNorm l k)) →
      BoundedLip (Ioo a b) (fun r => w l * f r) (C / k * ((l + 1) ^ 2 * Q l)) := fun l f hf => by
    have h1 := hf.clm (w l • ContinuousLinearMap.id ℝ ℝ) (C := w l) (fun v => by
      simp [abs_of_pos (hw0 l)]) (hw0 l).le
    have e1 : w l * (C * (l + 1) ^ 2 * (Q l * L.farNorm l k)) = C / k * ((l + 1) ^ 2 * Q l) := by
      simp only [hw]
      have := (hn l).ne'
      field_simp
    rw [e1] at h1
    exact h1
  have hT := fun l => L.tailWave l k ha
  have key := laplacian_series_eq he (G := fun l r => w l * (L.radial l k r / r))
    (G' := fun l r => w l * (L.radialSlope l k r / r - L.radial l k r / r ^ 2))
    (M := fun l => C / k * ((l + 1) ^ 2 * Q l))
    (c := fun l => (2 * l + 1) * Complex.I ^ l / L.farFactor l k * L.farNorm l k)
    (q := L.coeff k ‖x‖) hx hI (fun l r hr => by
      have hr0 := (ha0.trans hr.1).ne'
      refine ((((hT l).hasDerivAt r hr.1.le).div (hasDerivAt_id' r) hr0).const_mul (w l)).congr_deriv ?_
      field_simp) (fun l => by
      have hr0 := (ha0.trans hax).ne'
      have hd : HasDerivAt (L.radialSlope l k)
          ((l * (l + 1) / ‖x‖ ^ 2 + L.coeff k ‖x‖) * L.radial l k ‖x‖) ‖x‖ := by
        -- up to a cut beyond the point this is known
        have hbc : L.core ≤ b := (hcx.trans hxb).le
        have hcU : ContinuousAt (L.cut b hbc).U ‖x‖ := by
          refine hc.congr ?_
          filter_upwards [gt_mem_nhds hxb] with r hr
          simp [cut, hr.le]
        have h1 := (L.cut b hbc).hasDerivAt_radialSlope l k hr0 hcx.le hcU
        have e1 : (L.cut b hbc).coeff k ‖x‖ = L.coeff k ‖x‖ := by
          simp [ShortRange.coeff, coeff, cut, hxb.le]
        rw [e1, ← (radial_eq_cut hbc l k ⟨hcx.le, hxb.le⟩).1] at h1
        refine h1.congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hcx hxb] with r hr
          using (radial_eq_cut hbc l k ⟨hr.1.le, hr.2.le⟩).2
      refine (((hd.div (hasDerivAt_id' ‖x‖) hr0).sub (((hT l).hasDerivAt ‖x‖ hax.le).div
        (hasDerivAt_pow 2 ‖x‖) (pow_ne_zero 2 hr0))).const_mul (w l)).congr_deriv ?_
      push_cast
      field_simp
      ring) (fun l => scale l (hbl l).1) (fun l => scale l (hbl l).2) (fun l => by
      have h2 : ‖(2 * (l : ℂ) + 1)‖ = 2 * l + 1 := by
        rw [show (2 * (l : ℂ) + 1) = ((2 * l + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      rw [norm_mul, norm_div, norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one, norm_farFactor, h2,
        Complex.norm_real, Real.norm_of_nonneg (hn l).le, div_mul_cancel₀ _ (hn l).ne']
      linarith) (by
      refine (hQs.mul_left (C / k)).congr fun l => ?_
      ring)
  have hψ : (L.waveInSpace k e) = fun y => ∑' l, ((2 * l + 1) * Complex.I ^ l / L.farFactor l k *
      L.farNorm l k : ℂ) * (w l * (L.radial l k ‖y‖ / ‖y‖) * legendre l (cosAngle e y) : ℝ) := by
    funext y
    refine tsum_congr fun l => ?_
    have h1 : (L.farNorm l k : ℂ) ≠ 0 := by exact_mod_cast (hn l).ne'
    have h2 : L.radial l k ‖y‖ / (k * ‖y‖) * legendre l (cosAngle e y) =
        L.farNorm l k * (w l * (L.radial l k ‖y‖ / ‖y‖) * legendre l (cosAngle e y)) := by
      simp only [hw]
      have := (hn l).ne'
      field_simp
    rw [spaceTerm, h2]
    push_cast
    ring
  rw [hψ]
  exact key

end LongTail

end PhyslibColdAtoms.Scattering
