/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Mixtures.PhaseBudget

/-!
# Scaling of the cost of the coherent sum

## Overview

Let d count the retained transfers, including zero, divided by (LQ)³.
Let W be the time average of the norm of the sum of integrated phases,
divided by the volume L³. The cost of the squared remainder bound
is proportional to ε²tQ³ d W².

A bound on W by a term logarithmic in time and a term linear in the
cut-off Q gives two sufficient conditions for the cost to vanish.
If Q grows faster than log t, the logarithmic term becomes negligible.
A matching lower bound on W then gives an exact criterion for the cost.
For time and cut-off growing as powers nᵝ and nᵞ, this criterion reduces
to comparing twice the coupling exponent with β + 5γ.

## Key results

* `tendsto_coherentCost_of_log` separates the time and cut-off contributions.
* `tendsto_coherentCost_iff_of_log` gives the criterion ε²tQ⁵ → 0 when
  log t / Q → 0 and the two lower bounds hold.
* `coherent_power_scales` checks growth and decay for real powers.

## Hypotheses

These are scalar estimates assuming the stated bounds on d and W.
The observation time and cut-off tend to infinity, and d and W are
eventually nonnegative. The equivalence requires a nonzero reference
coupling, d bounded away from zero and W at least a positive multiple
of Q up to a logarithmic correction. Necessity concerns the cost alone.
The power laws have positive initial side, time and cut-off, nonzero
coupling prefactor and positive growth exponents. The side grows faster
than the square of the observation time.
-/

namespace PhyslibColdAtoms.Mixtures.Contact

open Constants Filter Real
open scoped Topology

variable {t Q ε d W : ℕ → ℝ} {D C E : ℝ}

/-- **Sufficient conditions for a vanishing coherent cost.** Assume a
uniform upper bound on d and an upper bound C log t + E Q on W.
No relation between the growth rates of t and Q is needed. -/
theorem tendsto_coherentCost_of_log (g : ℝ)
    (ht : Tendsto t atTop atTop) (hQ : Tendsto Q atTop atTop)
    (hd : ∀ᶠ n in atTop, 0 ≤ d n ∧ d n ≤ D)
    (hw : ∀ᶠ n in atTop, 0 ≤ W n ∧ W n ≤ C * log (t n) + E * Q n)
    (hnear : Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 3 * log (t n) ^ 2) atTop (𝓝 0))
    (hfar : Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 5) atTop (𝓝 0)) :
    Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 3 * (g ^ 4 / ℏ ^ 2 * d n * W n ^ 2))
      atTop (𝓝 0) := by
  have hu := ((hnear.const_mul (C ^ 2)).add (hfar.const_mul (E ^ 2))).const_mul
    (2 * (g ^ 4 / ℏ ^ 2 * D))
  simp only [mul_zero, add_zero] at hu
  have hp := (ht.eventually (eventually_gt_atTop 0)).and (hQ.eventually (eventually_gt_atTop 0))
  refine squeeze_zero' ?_ ?_ hu
  · filter_upwards [hp, hd] with n ⟨htn, hqn⟩ ⟨hdn, _⟩
    positivity
  filter_upwards [hp, hd, hw] with n ⟨htn, hqn⟩ ⟨hdn, hD⟩ ⟨hwn, hW⟩
  have hsq := (pow_le_pow_left₀ hwn hW 2).trans add_sq_le
  have hD' := hdn.trans hD
  calc
    _ ≤ ε n ^ 2 * t n * Q n ^ 3 *
        (g ^ 4 / ℏ ^ 2 * D * (2 * ((C * log (t n)) ^ 2 + (E * Q n) ^ 2))) := by gcongr
    _ = _ := by ring

/-- If log t divided by Q has a finite limit, the condition on large
transfers implies the condition on bounded transfers. -/
theorem tendsto_coherent_near_of_ratio {r : ℝ} (hQ : Tendsto Q atTop atTop)
    (hlog : Tendsto (fun n => log (t n) / Q n) atTop (𝓝 r))
    (hfar : Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 5) atTop (𝓝 0)) :
    Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 3 * log (t n) ^ 2) atTop (𝓝 0) := by
  have hn := hfar.mul (hlog.pow 2)
  rw [zero_mul] at hn
  refine hn.congr' ?_
  filter_upwards [hQ.eventually (eventually_gt_atTop 0)] with n hqn
  field_simp

/-- **Threshold for a coherent cost with a matching lower bound.**
When log t / Q tends to zero, the lower bound b Q − C log t eventually
exceeds b Q / 2. For nonzero coupling and d bounded away from zero this
makes ε²tQ⁵ → 0 necessary as well as sufficient for the cost to vanish. -/
theorem tendsto_coherentCost_iff_of_log {g c b : ℝ} (hg : g ≠ 0) (hc : 0 < c) (hb : 0 < b)
    (ht : Tendsto t atTop atTop) (hQ : Tendsto Q atTop atTop)
    (hd : ∀ᶠ n in atTop, 0 ≤ d n ∧ d n ≤ D)
    (hw : ∀ᶠ n in atTop, 0 ≤ W n ∧ W n ≤ C * log (t n) + E * Q n)
    (hdl : ∀ᶠ n in atTop, c ≤ d n)
    (hwl : ∀ᶠ n in atTop, b * Q n - C * log (t n) ≤ W n)
    (hlog : Tendsto (fun n => log (t n) / Q n) atTop (𝓝 0)) :
    Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 3 * (g ^ 4 / ℏ ^ 2 * d n * W n ^ 2))
      atTop (𝓝 0) ↔
    Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 5) atTop (𝓝 0) := by
  have hq := hQ.eventually (eventually_gt_atTop 0)
  constructor
  · intro h
    have := ℏ_pos
    have hl := hlog.const_mul C
    rw [mul_zero] at hl
    have hp := (ht.eventually (eventually_gt_atTop 0)).and hq
    have hu := h.div_const (g ^ 4 / ℏ ^ 2 * c * (b / 2) ^ 2)
    rw [zero_div] at hu
    refine squeeze_zero' ?_ ?_ hu
    · filter_upwards [hp] with n ⟨htn, hqn⟩
      positivity
    filter_upwards [hp, hdl, hwl, hl.eventually (gt_mem_nhds (half_pos hb))]
      with n ⟨htn, hqn⟩ hdn hwn hln
    rw [← mul_div_assoc, div_lt_iff₀ hqn] at hln
    have hd' := hc.trans_le hdn
    have hW : b / 2 * Q n ≤ W n := by linarith
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = ε n ^ 2 * t n * Q n ^ 3 * (g ^ 4 / ℏ ^ 2 * c * (b / 2 * Q n) ^ 2) := by ring
      _ ≤ _ := by gcongr
  · intro hfar
    exact tendsto_coherentCost_of_log g ht hQ hd hw
      (tendsto_coherent_near_of_ratio hQ hlog hfar) hfar

/-- For a positive prefactor, a reciprocal power of n tends to zero
exactly when its exponent x − y in the denominator is positive. -/
theorem const_div_rpow_zero_iff {A x y : ℝ} (hA : 0 < A) :
    Tendsto (fun n : ℕ => A / (n : ℝ) ^ (x - y)) atTop (𝓝 0) ↔ y < x := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine ⟨fun h => ?_, fun he => tendsto_const_nhds.div_atTop
    ((tendsto_rpow_atTop (sub_pos.mpr he)).comp hn)⟩
  by_contra! he
  obtain ⟨n, h1, hlt⟩ :=
    ((hn.eventually (eventually_ge_atTop 1)).and (h.eventually (gt_mem_nhds hA))).exists
  have hp : 0 < (n : ℝ) := zero_lt_one.trans_le h1
  exact hlt.not_ge (le_div_self hA.le (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos h1 (sub_nonpos.mpr he)))

/-- **Power laws for the box, time, cut-off and coupling.** The mesh
condition follows from α > 2β. Any positive cut-off exponent γ makes
log t / Q vanish. For a nonzero coupling prefactor c the remaining
scale ε²tQ⁵ vanishes exactly when twice the coupling exponent exceeds
β + 5γ. The exponent k can be any real number. -/
theorem coherent_power_scales {α β γ L₀ t₀ Q₀ c : ℝ} (k : ℝ)
    (hα : 2 * β < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hL : 0 < L₀) (ht : 0 < t₀) (hQ : 0 < Q₀) (hc : c ≠ 0) :
    let L := fun n : ℕ => (n : ℝ) ^ α * L₀
    let t := fun n : ℕ => (n : ℝ) ^ β * t₀
    let Q := fun n : ℕ => (n : ℝ) ^ γ * Q₀
    let ε := fun n : ℕ => c / (n : ℝ) ^ k
    Tendsto L atTop atTop ∧ Tendsto t atTop atTop ∧ Tendsto Q atTop atTop ∧
      Tendsto (fun n => t n ^ 2 / L n) atTop (𝓝 0) ∧
      Tendsto (fun n => log (t n) / Q n) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, ε n ≠ 0) ∧
      (Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 5) atTop (𝓝 0) ↔ β + 5 * γ < 2 * k) := by
  intro L t Q ε
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hp := hn.eventually (eventually_gt_atTop 0)
  have grow {p : ℝ} (h : 0 < p) : Tendsto (fun n : ℕ => (n : ℝ) ^ p) atTop atTop :=
    (tendsto_rpow_atTop h).comp hn
  refine ⟨(grow ((mul_pos two_pos hβ).trans hα)).atTop_mul_const hL,
    (grow hβ).atTop_mul_const ht, (grow hγ).atTop_mul_const hQ, ?_, ?_, ?_, ?_⟩
  · refine ((const_div_rpow_zero_iff (by positivity : 0 < t₀ ^ 2 / L₀)).mpr hα).congr' ?_
    filter_upwards [hp] with n h
    unfold t L
    rw [Real.rpow_sub h, mul_comm (2 : ℝ) β, Real.rpow_mul h.le β, Real.rpow_two]
    field_simp
  · have ha := ((isLittleO_log_rpow_atTop hγ).tendsto_div_nhds_zero.comp hn).const_mul β
    have hb := (tendsto_const_nhds (x := log t₀)).div_atTop (grow hγ)
    have hl := (ha.add hb).div_const Q₀
    rw [mul_zero, add_zero, zero_div] at hl
    refine hl.congr' ?_
    filter_upwards [hp] with n h
    unfold t Q
    simp only [Function.comp_apply, log_mul (by positivity : (n : ℝ) ^ β ≠ 0) ht.ne',
      log_rpow h, mul_div_assoc, add_div, div_div]
  · filter_upwards [hp] with n h
    exact div_ne_zero hc (by positivity)
  · rw [← const_div_rpow_zero_iff (by positivity : 0 < c ^ 2 * t₀ * Q₀ ^ 5)]
    refine tendsto_congr' ?_
    filter_upwards [hp] with n h
    unfold ε t Q
    rw [Real.rpow_sub h, Real.rpow_add h, mul_comm (2 : ℝ) k, Real.rpow_mul h.le k,
      Real.rpow_two, mul_comm (5 : ℝ) γ, Real.rpow_mul h.le γ, Real.rpow_ofNat]
    field_simp

end PhyslibColdAtoms.Mixtures.Contact
