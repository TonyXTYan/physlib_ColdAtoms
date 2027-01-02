/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Mixtures.CubeRemainder
import PhyslibColdAtoms.Mixtures.RateBudget

/-!
# A joint limit for the collision coefficient

## Overview

A sequence of finite Hamiltonians can approach the golden-rule coefficient
4πa²v while the observation time, box side and transfer cut-off grow together.
The incident labels may vary. Only their relative speed has to tend to v.

Two scale conditions control different errors. First, t²/L tends to zero.
The oscillations of the leading probability then vary slowly enough within
one reciprocal cell after division by time. A fixed integration radius
eventually contains the incident wave numbers with room to spare. Outside
it, the inverse fourth power bound is independent of time.

Second, ε²L³t³Q¹² tends to zero. For a cube of transfer indices this makes
the perturbation cost vanish. Thus the rate from exact unitary evolution
at coupling εg, multiplied by L³ and divided by ε², has the same limit as
the leading coefficient at the reference coupling g.

## Key results

* `tendsto_rateErrors` makes the cut-off, lattice and time errors vanish.
* `tendsto_finiteRate_joint` takes the joint limit of the leading sum.
* `tendsto_exactRate_joint` obtains the coefficient from exact finite evolutions.

## Hypotheses

Use one atom of each species with positive masses, free plane waves in a
periodic cube and a real contact coupling g = 2πℏ²a/μ. The side L, time t
and transfer cut-off Q tend to infinity. For the leading sum any finite set
containing every nonzero transfer through Q suffices. The exact result uses
the full cube and eventually nonzero ε of either sign. The scale conditions
are sufficient. This gives no long-time limit at fixed nonzero coupling.
-/

namespace PhyslibColdAtoms.Mixtures.Contact

open BoxSum Constants Filter Real Scattering Scattering.RelativeStates
open scoped Topology

/-- **Simultaneous box, cut-off and time limits.** For a fixed integration
radius and a converging incident wave number, the three leading error terms
vanish if t, L and Q tend to infinity with t²/L tending to zero. The use of
these expressions as error bounds also requires the geometric hypotheses
on the cut-off and integration radius. -/
theorem tendsto_rateErrors {L Q t : ℕ → ℝ} {K : ℕ → Space3} {k : ℝ} (μ g R : ℝ)
    (hL : Tendsto L atTop atTop) (ht : Tendsto t atTop atTop) (hQ : Tendsto Q atTop atTop)
    (hmesh : Tendsto (fun n => t n ^ 2 / L n) atTop (𝓝 0))
    (hk : Tendsto (fun n => ‖K n‖) atTop (𝓝 k)) :
    Tendsto (fun n => cutoffError μ g (t n) (Q n) +
      latticeError μ (K n) g (t n) (2 * π / L n) R + timeError μ g (t n)) atTop (𝓝 0) := by
  have hc : Tendsto (fun n => cutoffError μ g (t n) (Q n)) atTop (𝓝 0) :=
    ((tendsto_const_nhds.div_atTop (hQ.const_mul_atTop two_pos)).const_mul _).div_atTop ht
  have hh := (tendsto_const_nhds (x := 2 * π)).div_atTop hL
  -- For spacing h = 2π/L the cell error contains t²h and the omitted mode contains h²(t²h)/t.
  have hd := hmesh.const_mul (2 * π)
  have hcell := (hd.mul (hk.add (hh.const_add R))).const_mul
    (4 * π / 3 * R ^ 3 * g ^ 2 / (2 * μ * ℏ))
  have hzero := (((hh.pow 2).mul hd).mul_const (g ^ 2 / ℏ ^ 2)).div_atTop ht
  have htail := (tendsto_const_nhds (x := 68 * π * tailConstant μ g / R)).div_atTop ht
  have hlat := ((hcell.add hzero).add htail).const_mul (1 / (2 * π) ^ 3)
  have htime := ((tendsto_const_nhds (x := 2 * (ℏ : ℝ))).div_atTop ht).sqrt.const_mul
    (12 * (density μ 1 1 * g ^ 2) / ℏ)
  have h := (hc.add hlat).add htime
  simp only [mul_zero, zero_mul, add_zero, sqrt_zero] at h
  refine h.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
  unfold timeError latticeError kernelSlope
  field_simp

variable {m₁ m₂ v : ℝ} {L t Q ε : ℕ → ℝ} {p i : ℕ → Fin 3 → ℤ}

/-- **Joint limit of the leading rate.** The incident relative speed may
approach any finite value, including zero. Eventually every nonzero transfer
through Q must be present, with no restriction on additional sites. -/
theorem tendsto_finiteRate_joint (h₁ : 0 < m₁) (h₂ : 0 < m₂) (a : ℝ)
    (hL : Tendsto L atTop atTop) (ht : Tendsto t atTop atTop) (hQ : Tendsto Q atTop atTop)
    (hmesh : Tendsto (fun n => t n ^ 2 / L n) atTop (𝓝 0))
    (hv : Tendsto (fun n => ‖velocity m₁ (L n) (p n) - velocity m₂ (L n) (i n)‖) atTop (𝓝 v))
    {S : ℕ → Finset (Fin 3 → ℤ)} (hS : ∀ᶠ n in atTop, Covers (2 * π / L n) (Q n) (S n)) :
    let g := speciesCoupling m₁ m₂ a
    Tendsto (fun n => L n ^ 3 * finiteRate m₁ m₂ (L n) g (t n) (p n) (i n) (S n))
      atTop (𝓝 (4 * π * a ^ 2 * v)) := by
  intro g
  let μ := reducedMass m₁ m₂
  let K := fun n => relativeVector m₁ m₂ (L n) (p n) (i n)
  let k := μ * v / ℏ
  have hk : Tendsto (fun n => ‖K n‖) atTop (𝓝 k) := by
    simp only [K, norm_relativeVector h₁ h₂, relative, RelativeStates.incoming]
    exact (hv.const_mul μ).div_const _
  let R := 4 * k + 1
  have hh := (tendsto_const_nhds (x := 2 * π)).div_atTop hL
  have hrad : ∀ᶠ n in atTop, 4 * ‖K n‖ + 2 * (2 * π / L n) < R :=
    ((hk.const_mul 4).add (hh.const_mul 2)).eventually (gt_mem_nhds (by unfold R; linarith))
  have he := tendsto_rateErrors μ g R hL ht hQ hmesh hk
  refine (hv.const_mul (4 * π * a ^ 2)).congr_dist
    (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ he)
  filter_upwards [hL.eventually (eventually_gt_atTop 0), ht.eventually (eventually_gt_atTop 0),
    hQ.eventually (eventually_ge_atTop R), hrad, hS] with n hl hn hq hr hs
  have hd := div_pos two_pi_pos hl
  have hR : 2 * (2 * π / L n) ≤ R := by linarith only [hr, norm_nonneg (K n)]
  have hKR : 4 * ‖K n‖ ≤ R - 2 * π / L n := by linarith only [hr, hd]
  have hKQ : 4 * ‖K n‖ ≤ Q n := by linarith only [hr, hd, hq]
  rw [dist_comm, Real.dist_eq]
  exact leadingRate_error_le h₁ h₂ hl a hn (p n) (i n) (hR.trans hq) hKQ hs hR hKR

/-- **Golden rule from one sequence of exact finite systems.** Along the same
sequence let L, t and Q grow, choose eventually nonzero ε and require both
t²/L and ε²L³t³Q¹² to vanish. If the incident relative speed tends to v, the
scaled exact collision coefficient for the cube of modes tends to 4πa²v. -/
theorem tendsto_exactRate_joint (h₁ : 0 < m₁) (h₂ : 0 < m₂) (a : ℝ)
    (hL : Tendsto L atTop atTop) (ht : Tendsto t atTop atTop) (hQ : Tendsto Q atTop atTop)
    (hmesh : Tendsto (fun n => t n ^ 2 / L n) atTop (𝓝 0))
    (hv : Tendsto (fun n => ‖velocity m₁ (L n) (p n) - velocity m₂ (L n) (i n)‖) atTop (𝓝 v))
    (hε : ∀ᶠ n in atTop, ε n ≠ 0)
    (hweak : Tendsto (fun n => ε n ^ 2 * L n ^ 3 * t n ^ 3 * Q n ^ 12) atTop (𝓝 0)) :
    let g := speciesCoupling m₁ m₂ a
    Tendsto (fun n =>
      let S := cutoffCube (2 * π / L n) (Q n)
      L n ^ 3 * (exactRate m₁ m₂ (L n) (ε n * g) (t n) (p n) (i n) S / ε n ^ 2))
      atTop (𝓝 (4 * π * a ^ 2 * v)) := by
  intro g
  let S := fun n => cutoffCube (2 * π / L n) (Q n)
  have hl := hL.eventually (eventually_gt_atTop 0)
  have hn := ht.eventually (eventually_gt_atTop 0)
  have hq := hQ.eventually (eventually_gt_atTop 0)
  refine tendsto_exactRate_of_cost h₁ h₂ g L t ε p i S (hl.and (hn.and hε)) ?_ ?_
  · exact tendsto_finiteRate_joint h₁ h₂ a hL ht hQ hmesh hv
      (hl.mono fun n h => covers_cutoffCube (div_pos two_pi_pos h) (Q n))
  · simpa only [zero_mul] using
      tendsto_cubeCost g p i (hl.and (hn.and hq)) (hL.atTop_mul_atTop₀ hQ) hweak

end PhyslibColdAtoms.Mixtures.Contact
