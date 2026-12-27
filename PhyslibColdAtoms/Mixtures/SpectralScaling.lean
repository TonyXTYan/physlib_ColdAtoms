/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Mixtures.CoherentScaling

/-!
# Coupling and cut-off scales for the spectral estimate

## Overview

The weak condition is ε(Q + log t) → 0, where t is the observation
time and Q the cut-off. For the global spectral cost bound one can
impose the additional condition ε²tQ³/L² → 0, where L is the box side.

Suppose side, time and cut-off grow as powers of n with exponents
α, β and γ respectively. With coupling scale c/nᵏ the weak condition
is equivalent to k > γ, and the additional condition amounts to
β + 3γ < 2(α + k). For example, if the side is proportional to n³
and both time and cut-off to n, every k > 1 meets both conditions.

When the time and coupling are prescribed, one can choose a diverging
cut-off satisfying the two conditions exactly when ε log t tends to
zero. Taking Q = log t then suffices. The coupling may change sign.

## Key results

* `spectral_scale_iff` separates the cut-off and logarithmic terms.
* `spectral_of_coherent_scales` compares the earlier sufficient conditions.
* `spectral_power_weak_iff` gives the threshold for weak coupling.
* `spectral_power_scales` gives both conditions for the global cost bound.
* `spectral_log_scales` checks a logarithmically growing cut-off.
* `exists_spectral_weak_iff` and `exists_spectral_scales_iff` eliminate Q.

## Hypotheses

The weak criterion needs only t → ∞ for the choice of Q. To include the
global cost condition take L → ∞ with t²/L tending to zero. For the power
laws assume positive scale factors, α > 2β > 0, γ > 0 and c nonzero.
The equivalences are for the sufficient scalar conditions alone.
They give no necessary conditions on the exact dynamics.
-/

namespace PhyslibColdAtoms.Mixtures.Contact

open Filter Real
open scoped Topology

variable {L t Q ε : ℕ → ℝ}

/-- Since Q and log t are eventually positive, multiplying their sum by
a possibly signed scale ε tends to zero precisely when multiplying each
term by ε gives a limit of zero. -/
theorem spectral_scale_iff (ht : Tendsto t atTop atTop) (hQ : Tendsto Q atTop atTop) :
    Tendsto (fun n => ε n * (Q n + log (t n))) atTop (𝓝 0) ↔
      Tendsto (fun n => ε n * Q n) atTop (𝓝 0) ∧
      Tendsto (fun n => ε n * log (t n)) atTop (𝓝 0) := by
  constructor
  · intro h
    have bound {u : ℕ → ℝ} (hu : ∀ᶠ n in atTop, 0 ≤ u n ∧ u n ≤ Q n + log (t n)) :
        Tendsto (fun n => ε n * u n) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_
        ((tendsto_zero_iff_abs_tendsto_zero _).mp h)
      filter_upwards [hu] with n ⟨h₀, h₁⟩
      simp only [Function.comp_apply, abs_mul, abs_of_nonneg h₀,
        abs_of_nonneg (h₀.trans h₁)]
      exact mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)
    have hp := (ht.eventually (eventually_ge_atTop 1)).and (hQ.eventually (eventually_ge_atTop 0))
    exact ⟨bound (hp.mono fun _ h => ⟨h.2, le_add_of_nonneg_right (log_nonneg h.1)⟩),
      bound (hp.mono fun _ h => ⟨log_nonneg h.1, le_add_of_nonneg_left h.2⟩)⟩
  · rintro ⟨hq, hl⟩
    simpa only [mul_add, add_zero] using hq.add hl

/-- **Comparison with the coherent estimate.** If the earlier near
and far scales vanish, the weak condition and the additional condition
for the global spectral cost both hold. This compares sufficient
conditions. It does not compare the sizes of the finite bounds. -/
theorem spectral_of_coherent_scales
    (hL : Tendsto L atTop atTop) (ht : Tendsto t atTop atTop) (hQ : Tendsto Q atTop atTop)
    (hnear : Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 3 * log (t n) ^ 2) atTop (𝓝 0))
    (hfar : Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 5) atTop (𝓝 0)) :
    Tendsto (fun n => ε n * (Q n + log (t n))) atTop (𝓝 0) ∧
      Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 3 / L n ^ 2) atTop (𝓝 0) := by
  have hu : Tendsto (fun n => t n * Q n ^ 3) atTop atTop :=
    ht.atTop_mul_atTop₀ ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp hQ)
  have hv : Tendsto (fun n => (Q n * L n) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (hQ.atTop_mul_atTop₀ hL)
  have hp := (ht.eventually (eventually_gt_atTop 0)).and (hQ.eventually (eventually_gt_atTop 0))
  have root {u : ℕ → ℝ} (hs : Tendsto (fun n => u n ^ 2) atTop (𝓝 0)) :
      Tendsto u atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    simpa only [Function.comp_def, sqrt_sq_eq_abs, sqrt_zero] using hs.sqrt
  refine ⟨(spectral_scale_iff ht hQ).mpr ⟨root ?_, root ?_⟩, (hfar.div_atTop hv).congr' ?_⟩
  · refine (hfar.div_atTop hu).congr' ?_
    filter_upwards [hp] with n ⟨htn, hqn⟩
    field_simp
  · refine (hnear.div_atTop hu).congr' ?_
    filter_upwards [hp] with n ⟨htn, hqn⟩
    field_simp
  filter_upwards [hp, hL.eventually (eventually_gt_atTop 0)] with n ⟨htn, hqn⟩ hln
  field_simp

/-- A diverging cut-off satisfying the weak condition exists precisely
when ε log t tends to zero. This equivalence does not involve the box. -/
theorem exists_spectral_weak_iff (ht : Tendsto t atTop atTop) :
    (∃ Q : ℕ → ℝ, Tendsto Q atTop atTop ∧
      Tendsto (fun n => ε n * (Q n + log (t n))) atTop (𝓝 0)) ↔
    Tendsto (fun n => ε n * log (t n)) atTop (𝓝 0) := by
  have hq : Tendsto (fun n => log (t n)) atTop atTop := Real.tendsto_log_atTop.comp ht
  exact ⟨fun ⟨_, hQ, hs⟩ => ((spectral_scale_iff ht hQ).mp hs).2,
    fun hs => ⟨_, hq, (spectral_scale_iff ht hq).mpr ⟨hs, hs⟩⟩⟩

/-- **Power-law threshold for the weak condition.** The combined scale
ε(Q + log t) tends to zero exactly when k exceeds the exponent γ
of the cut-off. No further relation between γ and the box exponent
α is needed for this condition. -/
theorem spectral_power_weak_iff {α β γ L₀ t₀ Q₀ c : ℝ} (k : ℝ)
    (hα : 2 * β < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hL : 0 < L₀) (ht : 0 < t₀) (hQ : 0 < Q₀) (hc : c ≠ 0) :
    let L := fun n : ℕ => (n : ℝ) ^ α * L₀
    let t := fun n : ℕ => (n : ℝ) ^ β * t₀
    let Q := fun n : ℕ => (n : ℝ) ^ γ * Q₀
    let ε := fun n : ℕ => c / (n : ℝ) ^ k
    Tendsto L atTop atTop ∧ Tendsto t atTop atTop ∧ Tendsto Q atTop atTop ∧
      Tendsto (fun n => t n ^ 2 / L n) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, ε n ≠ 0) ∧
      (Tendsto (fun n => ε n * (Q n + log (t n))) atTop (𝓝 0) ↔ γ < k) := by
  intro L t Q ε
  obtain ⟨hl, hn, hq, hm, hlog, he, _⟩ := coherent_power_scales k hα hβ hγ hL ht hQ hc
  have hp := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop 0)
  refine ⟨hl, hn, hq, hm, he, ?_⟩
  have aux : Tendsto (fun n => ε n * Q n) atTop (𝓝 0) ↔ γ < k := by
    rw [tendsto_zero_iff_abs_tendsto_zero,
      ← const_div_rpow_zero_iff (show 0 < |c| * Q₀ from mul_pos (abs_pos.mpr hc) hQ)]
    refine tendsto_congr' ?_
    filter_upwards [hp] with n h
    simp only [Function.comp_apply, ε, Q, abs_mul, abs_div, Real.rpow_sub h,
      abs_of_pos (rpow_pos_of_pos h k), abs_of_pos (rpow_pos_of_pos h γ), abs_of_pos hQ]
    field_simp
  rw [spectral_scale_iff hn hq, ← aux]
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  have hh := h.mul hlog
  rw [zero_mul] at hh
  refine hh.congr' ?_
  filter_upwards [hq.eventually (eventually_gt_atTop 0)] with n h
  change ε n * Q n * (log (t n) / Q n) = ε n * log (t n)
  rw [mul_assoc, mul_div_cancel₀ _ h.ne']

/-- **Power laws for the global cost bound.** The two strict inequalities
are necessary as well as sufficient for decay of the two scalar
quantities. The exponent k may be real and the prefactor c may have
either sign. -/
theorem spectral_power_scales {α β γ L₀ t₀ Q₀ c : ℝ} (k : ℝ)
    (hα : 2 * β < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hL : 0 < L₀) (ht : 0 < t₀) (hQ : 0 < Q₀) (hc : c ≠ 0) :
    let L := fun n : ℕ => (n : ℝ) ^ α * L₀
    let t := fun n : ℕ => (n : ℝ) ^ β * t₀
    let Q := fun n : ℕ => (n : ℝ) ^ γ * Q₀
    let ε := fun n : ℕ => c / (n : ℝ) ^ k
    Tendsto L atTop atTop ∧ Tendsto t atTop atTop ∧ Tendsto Q atTop atTop ∧
      Tendsto (fun n => t n ^ 2 / L n) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, ε n ≠ 0) ∧
      ((Tendsto (fun n => ε n * (Q n + log (t n))) atTop (𝓝 0) ∧
        Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 3 / L n ^ 2) atTop (𝓝 0)) ↔
        γ < k ∧ β + 3 * γ < 2 * (α + k)) := by
  intro L t Q ε
  obtain ⟨hl, hn, hq, hm, he, hw⟩ := spectral_power_weak_iff k hα hβ hγ hL ht hQ hc
  have hp := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop 0)
  refine ⟨hl, hn, hq, hm, he, and_congr hw ?_⟩
  rw [← const_div_rpow_zero_iff (by positivity : 0 < c ^ 2 * t₀ * Q₀ ^ 3 / L₀ ^ 2)]
  refine tendsto_congr' ?_
  filter_upwards [hp] with n h
  unfold ε t Q L
  rw [Real.rpow_sub h, mul_comm (2 : ℝ) (α + k), Real.rpow_mul h.le (α + k),
    Real.rpow_two, Real.rpow_add h, Real.rpow_add h, mul_comm (3 : ℝ) γ,
    Real.rpow_mul h.le γ, Real.rpow_ofNat]
  field_simp

/-- **Logarithmic cut-off.** Taking Q = log t makes the second
quantity the product of (ε log t)² and t log t / L². The mesh
condition controls this last factor since log t ≤ t. -/
theorem spectral_log_scales (hL : Tendsto L atTop atTop) (ht : Tendsto t atTop atTop)
    (hmesh : Tendsto (fun n => t n ^ 2 / L n) atTop (𝓝 0))
    (hs : Tendsto (fun n => ε n * log (t n)) atTop (𝓝 0)) :
    let Q := fun n => log (t n)
    Tendsto Q atTop atTop ∧
      Tendsto (fun n => ε n * (Q n + log (t n))) atTop (𝓝 0) ∧
      Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 3 / L n ^ 2) atTop (𝓝 0) := by
  intro Q
  have hq : Tendsto Q atTop atTop := Real.tendsto_log_atTop.comp ht
  refine ⟨hq, (spectral_scale_iff ht hq).mpr ⟨hs, hs⟩, ?_⟩
  have hu := (hs.pow 2).mul (hmesh.div_atTop hL)
  rw [mul_zero] at hu
  have hp := ht.eventually (eventually_ge_atTop 1)
  refine squeeze_zero' ?_ ?_ hu
  · filter_upwards [hp] with n hn
    have h := zero_le_one.trans hn
    have hq' : 0 ≤ Q n := log_nonneg hn
    positivity
  filter_upwards [hp] with n hn
  have h := zero_le_one.trans hn
  calc
    _ = (ε n * log (t n)) ^ 2 * (t n * log (t n) / L n / L n) := by
      unfold Q
      ring
    _ ≤ _ := by
      rw [div_div, div_div, ← sq (L n), sq (t n)]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (log_le_self h) h) (sq_nonneg _)) (sq_nonneg _)

/-- There is a diverging cut-off satisfying the two spectral scale
conditions if and only if ε log t tends to zero. -/
theorem exists_spectral_scales_iff (hL : Tendsto L atTop atTop) (ht : Tendsto t atTop atTop)
    (hmesh : Tendsto (fun n => t n ^ 2 / L n) atTop (𝓝 0)) :
    (∃ Q : ℕ → ℝ, Tendsto Q atTop atTop ∧
      Tendsto (fun n => ε n * (Q n + log (t n))) atTop (𝓝 0) ∧
      Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 3 / L n ^ 2) atTop (𝓝 0)) ↔
    Tendsto (fun n => ε n * log (t n)) atTop (𝓝 0) := by
  exact ⟨fun ⟨_, hq, hs, _⟩ => ((spectral_scale_iff ht hq).mp hs).2,
    fun hs => ⟨_, spectral_log_scales hL ht hmesh hs⟩⟩

end PhyslibColdAtoms.Mixtures.Contact
