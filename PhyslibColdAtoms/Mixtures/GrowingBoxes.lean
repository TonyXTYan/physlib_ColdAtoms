/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Mixtures.IncomingLimit
import PhyslibColdAtoms.Mixtures.PhaseLimit

/-!
# Collision rates along a sequence of growing periodic boxes

## Overview

Start with a cube of side L and an observation time t. Multiply both incoming
mode labels and the side length by n³ to keep the incident velocities fixed.
Observe the pair for time nt and retain the cube of transfer labels covering
the ball of radius nQ. For the finite error estimate the initial spacing and
incident relative wave vector determine Q.

The radius used to estimate variation inside the cells stays at Q. The slope
bound increases by at most n³ and the lattice spacing decreases by the same
factor. Division by the observation time gives a spatial error of order 1/n.
The continuum time error is of order 1/√n.

Keeping the free phases gives the sufficient condition n³ε → 0.
The two bounds that discard the phases use n⁶ε → 0 for the incoming
ket and n¹²ε → 0 for the full operator norm. Taking ε = c/n⁴ with c
nonzero gives an explicit sequence. The cost falls at least as fast as 1/n²,
so the full error bound is of order 1/√n for fixed incident velocities.
One can also prescribe two arbitrary velocities and round to the nearest
available modes in each new box.

## Key results

* `spatialError_grow` bounds the combined cost of the cut-off and lattice spacing.
* `finiteRate_grow_le` compares the finite sum with the collision coefficient.
* `tendsto_growing_finiteRate` takes a single limit of finite sums.
* `exactRate_phase_grow_le` bounds the scaled error at ε = c/n⁴.
* `exactRate_phase_grow_sqrt_le` gives a single constant times 1/√n.
* `tendsto_phaseCostBound_cubic_iff` identifies the threshold for the scalar bound.
* `tendsto_exactRate_phase_cubic` gives the exact coefficient for n³ε → 0.
* `tendsto_phase_velocities_rpow` gives a sequence for any two velocities
  and any real power greater than three.
* `exactRate_incoming_grow_le` bounds the scaled error at ε = c/n⁷.
* `tendsto_exactRate_incoming_cubic` gives the exact coefficient for n⁶ε → 0.
* `tendsto_incoming_velocities` constructs a sequence for any two velocities.
* `exactRate_grow_le`, `tendsto_exactRate_cubic` and `tendsto_collision_velocities`
  also give the estimates and limits with the smaller coupling scales.

## Hypotheses

The two masses, initial side length and initial observation time are positive.
There is one atom of each species with a real scattering length. Each finite
error bound uses Q = 2h + 4‖K‖ with h and K from the original box. For the
asymptotic exact result any positive initial Q suffices. The coupling scale
must eventually be nonzero. All limits concern the coefficient after
multiplication by volume and, for exact rates, division by ε².
-/

namespace PhyslibColdAtoms.Mixtures.Contact

open BoxSum Constants Filter Real Scattering Scattering.RelativeStates
open scoped Topology

noncomputable section

variable {μ m₁ m₂ L t h Q r : ℝ}

/-- At time `rt`, use spacing `h/r³`, transfer cut-off `rQ` and a fixed
integration radius `Q`. For `r ≥ 1` the combined spatial error bound is at
most its initial value divided by `r`. -/
theorem spatialError_grow (hμ : 0 < μ) (K : Space3) (g : ℝ)
    (ht : 0 < t) (hh : 0 < h) (hQ : 0 < Q) (hr : 1 ≤ r) :
    cutoffError μ g (r * t) (r * Q) + latticeError μ K g (r * t) (h / r ^ 3) Q ≤
      (cutoffError μ g t Q + latticeError μ K g t h Q) / r := by
  have hr' := zero_lt_one.trans_le hr
  have hbar := ℏ_pos
  have hs : kernelSlope μ K g (r * t) (Q + h / r ^ 3) * (h / r ^ 3) ≤
      kernelSlope μ K g t (Q + h) * h := by
    calc
      _ ≤ kernelSlope μ K g (r * t) (Q + h) * (h / r ^ 3) := by
        unfold kernelSlope
        gcongr
        exact div_le_self hh.le (one_le_pow₀ hr)
      _ = _ := by unfold kernelSlope; field_simp
  have hz : (h / r ^ 3) ^ 3 * (g ^ 2 * (r * t / ℏ) ^ 2) ≤
      h ^ 3 * (g ^ 2 * (t / ℏ) ^ 2) := by
    have hc : (h / r ^ 3) ^ 3 ≤ h ^ 3 / r ^ 2 := by
      rw [div_pow, ← pow_mul]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ hr (by norm_num))
    grw [hc]
    exact le_of_eq (by field_simp)
  rw [add_div]
  apply add_le_add
  · have htail := tailConstant_nonneg μ g
    unfold cutoffError
    rw [div_mul_eq_div_div_swap _ r t]
    grw [← le_mul_of_one_le_left hQ.le hr]
  · unfold latticeError
    rw [div_mul_eq_div_div_swap _ r t]
    grw [hs, hz]

/-- **Finite collision coefficient with simultaneous growth.** Increase time
and cut-off by n, the side and incoming integer labels by n³. The bound
separates the spatial error from the finite-time continuum error. -/
theorem finiteRate_grow_le (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L) (a : ℝ)
    (ht : 0 < t) (p i : Fin 3 → ℤ) {n : ℕ} (hn : 0 < n) :
    let μ := reducedMass m₁ m₂
    let K := relativeVector m₁ m₂ L p i
    let h := 2 * π / L
    let Q := 2 * h + 4 * ‖K‖
    let g := speciesCoupling m₁ m₂ a
    let N := n ^ 3
    let S := cutoffCube (2 * π / (N * L)) (n * Q)
    |(N * L) ^ 3 * finiteRate m₁ m₂ (N * L) g (n * t) (N • p) (N • i) S -
      4 * π * a ^ 2 * ‖velocity m₁ L p - velocity m₂ L i‖| ≤
      (cutoffError μ g t Q + latticeError μ K g t h Q) / n + timeError μ g t / √(n : ℝ) := by
  intro μ K h Q g N S
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n from hn)
  have hN : 0 < N := pow_pos hn _
  have hL' : 0 < (N : ℝ) * L := by positivity
  have ht' : 0 < (n : ℝ) * t := by positivity
  have hh : 0 < h := div_pos two_pi_pos hL
  have hQ : 0 < Q := by unfold Q; positivity
  have he : 2 * π / (N * L) = h / (n : ℝ) ^ 3 := by
    unfold N h
    rw [Nat.cast_pow]
    field_simp
  have hs : 2 * π / (N * L) ≤ h := he.trans_le (div_le_self hh.le (one_le_pow₀ hn'))
  have hk : relativeVector m₁ m₂ (N * L) (N • p) (N • i) = K := by
    simp only [K, relativeVector, velocity_scale hN]
  have hq : Q ≤ n * Q := le_mul_of_one_le_left hQ.le hn'
  have hR : 2 * (2 * π / (N * L)) ≤ Q := by
    unfold Q
    linarith only [hs, norm_nonneg K]
  have hb := leadingRate_error_le h₁ h₂ hL' a ht' (N • p) (N • i) (hR.trans hq)
    (by rw [hk]; refine le_trans ?_ hq; unfold Q; linarith only [hh])
    (covers_cutoffCube (div_pos two_pi_pos hL') _) hR
    (by rw [hk]; unfold Q; linarith only [hh, hs])
  dsimp only at hb
  rw [hk, velocity_scale hN, velocity_scale hN] at hb
  refine hb.trans (add_le_add ?_ ?_)
  · rw [he]
    exact spatialError_grow (reducedMass_pos h₁ h₂) K g ht hh hQ hn'
  · unfold timeError
    rw [div_mul_eq_div_div_swap _ (n : ℝ) t, Real.sqrt_div' _ (Nat.cast_nonneg n)]
    exact le_of_eq (mul_div_assoc _ _ _).symm

/-- **Single limit of leading rates in finite boxes.** With the incident
velocities fixed and time, cut-off and box size increasing together, the
volume times the leading rate tends to `4πa²` times the relative speed. -/
theorem tendsto_growing_finiteRate (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L) (a : ℝ)
    (ht : 0 < t) (p i : Fin 3 → ℤ) :
    let K := relativeVector m₁ m₂ L p i
    let h := 2 * π / L
    let Q := 2 * h + 4 * ‖K‖
    let g := speciesCoupling m₁ m₂ a
    Tendsto (fun n : ℕ =>
      let N := n ^ 3
      let S := cutoffCube (2 * π / (N * L)) (n * Q)
      (N * L) ^ 3 * finiteRate m₁ m₂ (N * L) g (n * t) (N • p) (N • i) S) atTop
      (𝓝 (4 * π * a ^ 2 * ‖velocity m₁ L p - velocity m₂ L i‖)) := by
  intro K h Q g
  let μ := reducedMass m₁ m₂
  let B := cutoffError μ g t Q + latticeError μ K g t h Q
  have hs : Tendsto (fun n : ℕ => B / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have he : Tendsto (fun n : ℕ => timeError μ g t / √(n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hb := hs.add he
  rw [zero_add] at hb
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Real.norm_eq_abs]
  exact finiteRate_grow_le h₁ h₂ hL a ht p i hn

/-! ## Exact evolution at weak coupling -/

/-- **Finite error with the phases retained.** With time nt, side n³L,
cut-off nQ and coupling scale c/n⁴ the cost bound B falls as 1/n².
The bound D on the normalised count already holds at n = 1. The
initial radius Q is used to separate near and distant transfers. -/
theorem exactRate_phase_grow_le (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L) (a : ℝ)
    (ht : 0 < t) (p i : Fin 3 → ℤ) {c : ℝ} (hc : c ≠ 0) {n : ℕ} (hn : 0 < n) :
    let μ := reducedMass m₁ m₂
    let K := relativeVector m₁ m₂ L p i
    let h := 2 * π / L
    let Q := 2 * h + 4 * ‖K‖
    let g := speciesCoupling m₁ m₂ a
    let N := n ^ 3
    let S := cutoffCube (2 * π / (N * L)) (n * Q)
    let ε := c / (n : ℝ) ^ 4
    let A := 4 * π * a ^ 2 * ‖velocity m₁ L p - velocity m₂ L i‖
    let E := (cutoffError μ g t Q + latticeError μ K g t h Q) / n + timeError μ g t / √(n : ℝ)
    let D := (1 / π + 3 / (L * Q)) ^ 3
    let B := phaseCostBound μ L t Q Q D g c / (n : ℝ) ^ 2
    |(N * L) ^ 3 * (exactRate m₁ m₂ (N * L) (ε * g) (n * t) (N • p) (N • i) S / ε ^ 2) - A| ≤
      2 * √((A + E) * B) + B + E := by
  intro μ K h Q g N S ε A E D B
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n from hn)
  have hh : 0 < h := div_pos two_pi_pos hL
  have hQ : 0 < Q := by unfold Q; positivity
  have hL' : 0 < (N : ℝ) * L := by unfold N; positivity
  have ht' : 0 < (n : ℝ) * t := by positivity
  have hε : ε ≠ 0 := div_ne_zero hc (by positivity)
  have hN : 0 < N := pow_pos hn _
  have hQ' : 0 < (n : ℝ) * Q := by positivity
  have hD : 0 < D := by unfold D; positivity
  have hk : 4 * ‖relativeVector m₁ m₂ (N * L) (N • p) (N • i)‖ ≤ Q := by
    have he : relativeVector m₁ m₂ (N * L) (N • p) (N • i) = K := by
      simp only [K, relativeVector, velocity_scale hN]
    rw [he]
    exact le_add_of_nonneg_left (by positivity)
  have hd : ((insert (0 : Fin 3 → ℤ) S).card : ℝ) / (N * L * (n * Q)) ^ 3 ≤ D := by
    unfold S D
    rw [Finset.card_insert_of_mem (zero_mem_cutoffCube _ _)]
    refine (cutoffCube_density_bounds hL' hQ').2.trans ?_
    have hN' : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N from hN)
    have hlq : L * Q ≤ N * L * (n * Q) :=
      mul_le_mul (le_mul_of_one_le_left hL.le hN') (le_mul_of_one_le_left hQ.le hn')
        hQ.le hL'.le
    gcongr
  refine coefficient_target_of_state h₁ h₂ hL' g hε ht' (N • p) (N • i) S
    (pairStateError_scaled_le_phase h₁ h₂ hL' g ε ht'.le _ _ _)
    (finiteRate_grow_le h₁ h₂ hL a ht p i hn) ?_
  refine (phaseCost_le h₁ h₂ hL' ht' hQ' hQ g ε _ _ S hk hd).trans ?_
  unfold N
  rw [Nat.cast_pow]
  exact phaseCostBound_grow (reducedMass_pos h₁ h₂) hL ht hQ hQ hD g c hn'

private lemma error_envelope {A U T B n : ℝ} (hU : 0 ≤ U) (hT : 0 ≤ T)
    (hB : 0 ≤ B) (hn : 1 ≤ n) :
    let E := U / n + T / √n
    2 * √((A + E) * (B / n ^ 2)) + B / n ^ 2 + E ≤
      (2 * √((A + (U + T)) * B) + B + (U + T)) / √n := by
  intro E
  have hn' : 0 < n := zero_lt_one.trans_le hn
  have hs : 1 ≤ √n := by simpa using Real.sqrt_le_sqrt hn
  have hsn : √n ≤ n := by
    simpa only [Real.sqrt_sq hn'.le] using Real.sqrt_le_sqrt (le_self_pow₀ hn (by decide : 2 ≠ 0))
  have he : E ≤ (U + T) / √n := by
    rw [add_div]
    exact add_le_add (div_le_div_of_nonneg_left hU (by positivity) hsn) le_rfl
  have he' : E ≤ U + T := he.trans (div_le_self (add_nonneg hU hT) hs)
  have hs2 := hsn.trans (le_self_pow₀ hn (by decide : 2 ≠ 0))
  rw [add_div, add_div]
  refine add_le_add (add_le_add ?_ (div_le_div_of_nonneg_left hB (by positivity) hs2)) he
  rw [← mul_div_assoc, Real.sqrt_div' _ (sq_nonneg n), Real.sqrt_sq hn'.le,
    ← mul_div_assoc]
  have hb := mul_le_mul_of_nonneg_right (add_le_add (le_refl A) he') hB
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hb)
    zero_le_two) hn'.le).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hsn)

/-- **A single error constant for all box sizes.** Use the initial
spatial and time bounds E and the initial squared cost bound B. Even
when the limiting relative speed vanishes, the error for ε = c/n⁴
is at most this explicit constant divided by √n. -/
theorem exactRate_phase_grow_sqrt_le (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L) (a : ℝ)
    (ht : 0 < t) (p i : Fin 3 → ℤ) {c : ℝ} (hc : c ≠ 0) {n : ℕ} (hn : 0 < n) :
    let μ := reducedMass m₁ m₂
    let K := relativeVector m₁ m₂ L p i
    let h := 2 * π / L
    let Q := 2 * h + 4 * ‖K‖
    let g := speciesCoupling m₁ m₂ a
    let N := n ^ 3
    let S := cutoffCube (2 * π / (N * L)) (n * Q)
    let ε := c / (n : ℝ) ^ 4
    let A := 4 * π * a ^ 2 * ‖velocity m₁ L p - velocity m₂ L i‖
    let E := cutoffError μ g t Q + latticeError μ K g t h Q + timeError μ g t
    let D := (1 / π + 3 / (L * Q)) ^ 3
    let B := phaseCostBound μ L t Q Q D g c
    |(N * L) ^ 3 * (exactRate m₁ m₂ (N * L) (ε * g) (n * t) (N • p) (N • i) S / ε ^ 2) - A| ≤
      (2 * √((A + E) * B) + B + E) / √(n : ℝ) := by
  intro μ K h Q g N S ε A E D B
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n from hn)
  have hμ : 0 < μ := reducedMass_pos h₁ h₂
  have hh : 0 < h := div_pos two_pi_pos hL
  have hQ : 0 < Q := by unfold Q; positivity
  have := ℏ_pos
  refine (exactRate_phase_grow_le h₁ h₂ hL a ht p i hc hn).trans
    (error_envelope (U := cutoffError μ g t Q + latticeError μ K g t h Q)
      (T := timeError μ g t) (B := B) ?_ ?_ ?_ hn')
  · have htail := tailConstant_nonneg μ g
    unfold cutoffError latticeError kernelSlope
    positivity
  · have hd := density_pos hμ zero_lt_one zero_lt_one
    unfold timeError
    positivity
  · unfold B phaseCostBound D
    positivity

/-- **Finite error with the incoming-state estimate.** Scale the coupling
by c/n⁷ and keep both incident velocities fixed. The explicit bound has
a leading error E and a cost B that falls as 1/n². It requires no finite
sum or operator norm. -/
theorem exactRate_incoming_grow_le (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L) (a : ℝ)
    (ht : 0 < t) (p i : Fin 3 → ℤ) {c : ℝ} (hc : c ≠ 0) {n : ℕ} (hn : 0 < n) :
    let μ := reducedMass m₁ m₂
    let K := relativeVector m₁ m₂ L p i
    let h := 2 * π / L
    let Q := 2 * h + 4 * ‖K‖
    let g := speciesCoupling m₁ m₂ a
    let N := n ^ 3
    let S := cutoffCube (2 * π / (N * L)) (n * Q)
    let ε := c / (n : ℝ) ^ 7
    let A := 4 * π * a ^ 2 * ‖velocity m₁ L p - velocity m₂ L i‖
    let E := (cutoffError μ g t Q + latticeError μ K g t h Q) / n + timeError μ g t / √(n : ℝ)
    let B := incomingCubeBound L t Q g c / (n : ℝ) ^ 2
    |(N * L) ^ 3 * (exactRate m₁ m₂ (N * L) (ε * g) (n * t) (N • p) (N • i) S / ε ^ 2) - A| ≤
      2 * √((A + E) * B) + B + E := by
  intro μ K h Q g N S ε A E B
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n from hn)
  have hh : 0 < h := div_pos two_pi_pos hL
  have hQ : 0 < Q := by unfold Q; positivity
  have hL' : 0 < (N : ℝ) * L := by unfold N; positivity
  have ht' : 0 < (n : ℝ) * t := by positivity
  have hε : ε ≠ 0 := div_ne_zero hc (by positivity)
  refine coefficient_incoming_target_le h₁ h₂ hL' g hε ht' (N • p) (N • i) S
    (finiteRate_grow_le h₁ h₂ hL a ht p i hn) ?_
  refine (incomingCube_le hL' ht' (show 0 < (n : ℝ) * Q by positivity) g ε _ _).trans ?_
  unfold N
  rw [Nat.cast_pow]
  exact incomingCubeBound_grow hL ht hQ g c hn'

/-- **Finite error along the joint limit.** With fixed incident velocities,
use the coupling scale c/n¹³. The leading error bound E has a term
in 1/n and a term in 1/√n. The cost bound B is proportional to 1/n². The bound uses
only the starting parameters and n, without a finite sum or operator norm. -/
theorem exactRate_grow_le (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L) (a : ℝ)
    (ht : 0 < t) (p i : Fin 3 → ℤ) {c : ℝ} (hc : c ≠ 0) {n : ℕ} (hn : 0 < n) :
    let μ := reducedMass m₁ m₂
    let K := relativeVector m₁ m₂ L p i
    let h := 2 * π / L
    let Q := 2 * h + 4 * ‖K‖
    let g := speciesCoupling m₁ m₂ a
    let N := n ^ 3
    let S := cutoffCube (2 * π / (N * L)) (n * Q)
    let ε := c / (n : ℝ) ^ 13
    let A := 4 * π * a ^ 2 * ‖velocity m₁ L p - velocity m₂ L i‖
    let E := (cutoffError μ g t Q + latticeError μ K g t h Q) / n + timeError μ g t / √(n : ℝ)
    let B := cubeCostBound L t Q g c / (n : ℝ) ^ 2
    |(N * L) ^ 3 * (exactRate m₁ m₂ (N * L) (ε * g) (n * t) (N • p) (N • i) S / ε ^ 2) - A| ≤
      2 * √((A + E) * B) + B + E := by
  intro μ K h Q g N S ε A E B
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n from hn)
  have hh : 0 < h := div_pos two_pi_pos hL
  have hQ : 0 < Q := by unfold Q; positivity
  have hL' : 0 < (N : ℝ) * L := by unfold N; positivity
  have ht' : 0 < (n : ℝ) * t := by positivity
  have hε : ε ≠ 0 := div_ne_zero hc (by positivity)
  refine coefficient_target_le h₁ h₂ hL' g hε ht' (N • p) (N • i) S
    (finiteRate_grow_le h₁ h₂ hL a ht p i hn) ?_
  refine (cubeCost_le hL' ht' (show 0 < (n : ℝ) * Q by positivity) g ε _ _).trans ?_
  unfold N
  rw [Nat.cast_pow]
  exact cubeCostBound_grow hL ht hQ g c hn'

private lemma cubic_scales {ε : ℕ → ℝ}
    (hweak : Tendsto (fun n : ℕ => (n : ℝ) ^ 3 * ε n) atTop (𝓝 0)) (t Q : ℝ) :
    Tendsto (fun n : ℕ => ε n ^ 2 * (n * t) ^ 3 * (n * Q) ^ 3) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => ε n ^ 2 * (n * t) * (n * Q) ^ 5) atTop (𝓝 0) := by
  constructor
  · have hb := (hweak.pow 2).mul_const (t ^ 3 * Q ^ 3)
    rw [zero_pow (by decide : 2 ≠ 0), zero_mul] at hb
    exact hb.congr fun n => by ring
  · have hb := (hweak.pow 2).mul_const (t * Q ^ 5)
    rw [zero_pow (by decide : 2 ≠ 0), zero_mul] at hb
    exact hb.congr fun n => by ring

/-- **Threshold for the explicit cost bound in cubic boxes.** For
positive initial parameters and nonzero reference coupling the scalar
estimate tends to zero exactly when n³ε tends to zero. In particular
the estimate does not vanish for ε = c/n³ with c nonzero. This gives
no lower bound on the actual collision error. -/
theorem tendsto_phaseCostBound_cubic_iff {R D g : ℝ} {ε : ℕ → ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (ht : 0 < t) (hQ : 0 < Q)
    (hR : 0 < R) (hD : 0 < D) (hg : g ≠ 0) :
    Tendsto (fun n : ℕ =>
      phaseCostBound μ ((n : ℝ) ^ 3 * L) (n * t) (n * Q) R D g (ε n)) atTop (𝓝 0) ↔
    Tendsto (fun n : ℕ => (n : ℝ) ^ 3 * ε n) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => (n : ℝ) ^ 3 * L) atTop atTop :=
    ((tendsto_pow_atTop (n := 3) (by decide)).comp hn).atTop_mul_const hL
  rw [tendsto_phaseCostBound_zero_iff hμ hR hD hg hl (hn.atTop_mul_const ht)
    (hn.atTop_mul_const hQ)]
  refine ⟨fun h => ?_, fun h => cubic_scales h t Q⟩
  have hs := (h.1.div_const (t ^ 3 * Q ^ 3)).sqrt
  rw [zero_div, Real.sqrt_zero] at hs
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (hs.congr fun n => ?_)
  rw [sub_zero, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  congr 1
  field_simp

/-- **Cubic growth with cancellation.** At side n³L, time nt and
cut-off nQ the mesh condition is proportional to 1/n and both
perturbation scales are proportional to (n³ε)². -/
theorem tendsto_exactRate_phase_cubic (h₁ : 0 < m₁) (h₂ : 0 < m₂) (a : ℝ)
    (hL : 0 < L) (ht : 0 < t) (hQ : 0 < Q)
    {p i : ℕ → Fin 3 → ℤ} {v : ℝ} {ε : ℕ → ℝ}
    (hv : Tendsto (fun n : ℕ => ‖velocity m₁ ((n : ℝ) ^ 3 * L) (p n) -
      velocity m₂ ((n : ℝ) ^ 3 * L) (i n)‖) atTop (𝓝 v))
    (hε : ∀ᶠ n in atTop, ε n ≠ 0)
    (hweak : Tendsto (fun n : ℕ => (n : ℝ) ^ 3 * ε n) atTop (𝓝 0)) :
    let g := speciesCoupling m₁ m₂ a
    Tendsto (fun n : ℕ =>
      let l := (n : ℝ) ^ 3 * L
      let S := cutoffCube (2 * π / l) (n * Q)
      l ^ 3 * (exactRate m₁ m₂ l (ε n * g) (n * t) (p n) (i n) S / ε n ^ 2))
      atTop (𝓝 (4 * π * a ^ 2 * v)) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => (n : ℝ) ^ 3 * L) atTop atTop :=
    ((tendsto_pow_atTop (n := 3) (by decide)).comp hn).atTop_mul_const hL
  refine tendsto_exactRate_phase h₁ h₂ a hl (hn.atTop_mul_const ht)
    (hn.atTop_mul_const hQ) ?_ hv hε (cubic_scales hweak t Q).1 (cubic_scales hweak t Q).2
  refine ((tendsto_const_nhds (x := t ^ 2 / L)).div_atTop hn).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn'
  field_simp

/-- **Simultaneous scaling for one incoming plane wave.** With side
n³L, time nt and cut-off nQ, the two scale conditions reduce to the
decay of 1/n and (n⁶ε)². The relative speed may approach any limit. -/
theorem tendsto_exactRate_incoming_cubic (h₁ : 0 < m₁) (h₂ : 0 < m₂) (a : ℝ)
    (hL : 0 < L) (ht : 0 < t) (hQ : 0 < Q)
    {p i : ℕ → Fin 3 → ℤ} {v : ℝ} {ε : ℕ → ℝ}
    (hv : Tendsto (fun n : ℕ => ‖velocity m₁ ((n : ℝ) ^ 3 * L) (p n) -
      velocity m₂ ((n : ℝ) ^ 3 * L) (i n)‖) atTop (𝓝 v))
    (hε : ∀ᶠ n in atTop, ε n ≠ 0)
    (hweak : Tendsto (fun n : ℕ => (n : ℝ) ^ 6 * ε n) atTop (𝓝 0)) :
    let g := speciesCoupling m₁ m₂ a
    Tendsto (fun n : ℕ =>
      let l := (n : ℝ) ^ 3 * L
      let S := cutoffCube (2 * π / l) (n * Q)
      l ^ 3 * (exactRate m₁ m₂ l (ε n * g) (n * t) (p n) (i n) S / ε n ^ 2))
      atTop (𝓝 (4 * π * a ^ 2 * v)) := by
  refine tendsto_exactRate_phase_cubic h₁ h₂ a hL ht hQ hv hε ?_
  have hn : Tendsto (fun n : ℕ => (n : ℝ) ^ 3) atTop atTop :=
    (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp tendsto_natCast_atTop_atTop
  refine (hweak.div_atTop hn).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn'
  field_simp

/-- **Simultaneous scaling.** Use side n³L, time nt and transfer cut-off nQ.
The mesh condition is then proportional to 1/n and the perturbation scale
is proportional to (n¹²ε)². Any incident labels with a limiting relative
speed are allowed. -/
theorem tendsto_exactRate_cubic (h₁ : 0 < m₁) (h₂ : 0 < m₂) (a : ℝ)
    (hL : 0 < L) (ht : 0 < t) (hQ : 0 < Q)
    {p i : ℕ → Fin 3 → ℤ} {v : ℝ} {ε : ℕ → ℝ}
    (hv : Tendsto (fun n : ℕ => ‖velocity m₁ ((n : ℝ) ^ 3 * L) (p n) -
      velocity m₂ ((n : ℝ) ^ 3 * L) (i n)‖) atTop (𝓝 v))
    (hε : ∀ᶠ n in atTop, ε n ≠ 0)
    (hweak : Tendsto (fun n : ℕ => (n : ℝ) ^ 12 * ε n) atTop (𝓝 0)) :
    let g := speciesCoupling m₁ m₂ a
    Tendsto (fun n : ℕ =>
      let l := (n : ℝ) ^ 3 * L
      let S := cutoffCube (2 * π / l) (n * Q)
      l ^ 3 * (exactRate m₁ m₂ l (ε n * g) (n * t) (p n) (i n) S / ε n ^ 2))
      atTop (𝓝 (4 * π * a ^ 2 * v)) := by
  refine tendsto_exactRate_incoming_cubic h₁ h₂ a hL ht hQ hv hε ?_
  have hn : Tendsto (fun n : ℕ => (n : ℝ) ^ 6) atTop atTop :=
    (tendsto_pow_atTop (by decide : 6 ≠ 0)).comp tendsto_natCast_atTop_atTop
  refine (hweak.div_atTop hn).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn'
  field_simp

/-! ## Prescribed velocities -/

/-- The plane-wave label obtained by rounding a prescribed velocity to the
nearest point of the allowed velocity lattice. -/
def velocityLabel (m L : ℝ) (v : Space3) : Fin 3 → ℤ :=
  nearest (2 * π * ℏ / L / m) v

/-- Rounding changes the incident velocity by at most one lattice spacing. -/
theorem velocityLabel_error_le {m L : ℝ} (hm : 0 < m) (hL : 0 < L) (v : Space3) :
    ‖velocity m L (velocityLabel m L v) - v‖ ≤ 2 * π * ℏ / L / m := by
  have hh : 0 < 2 * π * ℏ / L / m := div_pos (div_pos (mul_pos two_pi_pos ℏ_pos) hL) hm
  rw [norm_sub_rev]
  simpa only [velocity, velocityLabel, point, div_mul_eq_mul_div] using norm_sub_nearest_le hh v

/-- Any prescribed incident velocity is attainable in the large-box limit. -/
theorem tendsto_velocityLabel {m : ℝ} (hm : 0 < m) {L : ℕ → ℝ}
    (hL : Tendsto L atTop atTop) (v : Space3) :
    Tendsto (fun n => velocity m (L n) (velocityLabel m (L n) v)) atTop (𝓝 v) := by
  have hs : Tendsto (fun n => 2 * π * ℏ / L n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hL
  have he := hs.div_const m
  rw [zero_div] at he
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ he)
  filter_upwards [hL.eventually (eventually_gt_atTop 0)] with n hn
  exact velocityLabel_error_le hm hn v

/-- Rounding each atom's velocity independently recovers the prescribed
relative speed as the common box side tends to infinity. -/
theorem tendsto_relativeSpeed {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) {L : ℕ → ℝ}
    (hL : Tendsto L atTop atTop) (v₁ v₂ : Space3) :
    Tendsto (fun n => ‖velocity m₁ (L n) (velocityLabel m₁ (L n) v₁) -
      velocity m₂ (L n) (velocityLabel m₂ (L n) v₂)‖) atTop (𝓝 ‖v₁ - v₂‖) :=
  ((tendsto_velocityLabel h₁ hL v₁).sub (tendsto_velocityLabel h₂ hL v₂)).norm

/-- **Real power-law coupling for prescribed velocities.** Rounding
each incident velocity to its nearest mode gives the golden-rule limit
for any real exponent greater than three. The signs of the scattering
length and the constant c are unrestricted, with c nonzero. -/
theorem tendsto_phase_velocities_rpow (h₁ : 0 < m₁) (h₂ : 0 < m₂) (a : ℝ)
    (hL : 0 < L) (ht : 0 < t) (hQ : 0 < Q) (v₁ v₂ : Space3) {c : ℝ} (hc : c ≠ 0)
    {k : ℝ} (hk : 3 < k) :
    let g := speciesCoupling m₁ m₂ a
    Tendsto (fun n : ℕ =>
      let l := (n : ℝ) ^ 3 * L
      let S := cutoffCube (2 * π / l) (n * Q)
      let ε := c / (n : ℝ) ^ k
      l ^ 3 * (exactRate m₁ m₂ l (ε * g) (n * t)
        (velocityLabel m₁ l v₁) (velocityLabel m₂ l v₂) S / ε ^ 2))
      atTop (𝓝 (4 * π * a ^ 2 * ‖v₁ - v₂‖)) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => (n : ℝ) ^ 3 * L) atTop atTop :=
    ((tendsto_pow_atTop (n := 3) (by decide)).comp hn).atTop_mul_const hL
  refine tendsto_exactRate_phase_cubic h₁ h₂ a hL ht hQ
    (ε := fun n => c / (n : ℝ) ^ k) (tendsto_relativeSpeed h₁ h₂ hl v₁ v₂) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn'
    exact div_ne_zero hc (by positivity)
  · have hh : Tendsto (fun n : ℕ => (n : ℝ) ^ (k - 3)) atTop atTop :=
      (tendsto_rpow_atTop (sub_pos.mpr hk)).comp hn
    refine ((tendsto_const_nhds (x := c)).div_atTop hh).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn'
    rw [Real.rpow_sub (by positivity : (0 : ℝ) < n),
      show (n : ℝ) ^ (3 : ℝ) = (n : ℝ) ^ 3 from Real.rpow_natCast _ 3]
    field_simp

/-- For natural powers k ≥ 4 the scale c/nᵏ works for any prescribed
velocities, including coincident velocities. -/
theorem tendsto_phase_velocities_pow (h₁ : 0 < m₁) (h₂ : 0 < m₂) (a : ℝ)
    (hL : 0 < L) (ht : 0 < t) (hQ : 0 < Q) (v₁ v₂ : Space3) {c : ℝ} (hc : c ≠ 0)
    {k : ℕ} (hk : 3 < k) :
    let g := speciesCoupling m₁ m₂ a
    Tendsto (fun n : ℕ =>
      let l := (n : ℝ) ^ 3 * L
      let S := cutoffCube (2 * π / l) (n * Q)
      let ε := c / (n : ℝ) ^ k
      l ^ 3 * (exactRate m₁ m₂ l (ε * g) (n * t)
        (velocityLabel m₁ l v₁) (velocityLabel m₂ l v₂) S / ε ^ 2))
      atTop (𝓝 (4 * π * a ^ 2 * ‖v₁ - v₂‖)) := by
  simpa only [Real.rpow_natCast] using
    tendsto_phase_velocities_rpow h₁ h₂ a hL ht hQ v₁ v₂ hc
      (show (3 : ℝ) < k by exact_mod_cast hk)

/-- **Prescribed velocities and power-law coupling.** Round both
velocities to available plane waves. For any natural exponent k > 6
the scale c/nᵏ gives the distinguishable cross section times the
prescribed relative speed, including for equal velocities. -/
theorem tendsto_incoming_velocities_pow (h₁ : 0 < m₁) (h₂ : 0 < m₂) (a : ℝ)
    (hL : 0 < L) (ht : 0 < t) (hQ : 0 < Q) (v₁ v₂ : Space3) {c : ℝ} (hc : c ≠ 0)
    {k : ℕ} (hk : 6 < k) :
    let g := speciesCoupling m₁ m₂ a
    Tendsto (fun n : ℕ =>
      let l := (n : ℝ) ^ 3 * L
      let S := cutoffCube (2 * π / l) (n * Q)
      let ε := c / (n : ℝ) ^ k
      l ^ 3 * (exactRate m₁ m₂ l (ε * g) (n * t)
        (velocityLabel m₁ l v₁) (velocityLabel m₂ l v₂) S / ε ^ 2))
      atTop (𝓝 (4 * π * a ^ 2 * ‖v₁ - v₂‖)) :=
  tendsto_phase_velocities_pow h₁ h₂ a hL ht hQ v₁ v₂ hc (by omega : 3 < k)

/-- With rounded velocities, the explicit choice ε = c/n⁷ allows
either sign of c and arbitrary positive initial scales. -/
theorem tendsto_incoming_velocities (h₁ : 0 < m₁) (h₂ : 0 < m₂) (a : ℝ)
    (hL : 0 < L) (ht : 0 < t) (hQ : 0 < Q) (v₁ v₂ : Space3) {c : ℝ} (hc : c ≠ 0) :
    let g := speciesCoupling m₁ m₂ a
    Tendsto (fun n : ℕ =>
      let l := (n : ℝ) ^ 3 * L
      let S := cutoffCube (2 * π / l) (n * Q)
      let ε := c / (n : ℝ) ^ 7
      l ^ 3 * (exactRate m₁ m₂ l (ε * g) (n * t)
        (velocityLabel m₁ l v₁) (velocityLabel m₂ l v₂) S / ε ^ 2))
      atTop (𝓝 (4 * π * a ^ 2 * ‖v₁ - v₂‖)) :=
  tendsto_incoming_velocities_pow h₁ h₂ a hL ht hQ v₁ v₂ hc (by decide : 6 < 7)

/-- **An explicit sequence for arbitrary incident velocities.** Round each
velocity to an available plane wave in a box of side n³L. For time nt,
cut-off nQ and coupling (c/n¹³)g with c nonzero, the scaled exact rate
tends to the distinguishable cross section times the prescribed relative
speed. This includes equal velocities and either sign of c. -/
theorem tendsto_collision_velocities (h₁ : 0 < m₁) (h₂ : 0 < m₂) (a : ℝ)
    (hL : 0 < L) (ht : 0 < t) (hQ : 0 < Q) (v₁ v₂ : Space3) {c : ℝ} (hc : c ≠ 0) :
    let g := speciesCoupling m₁ m₂ a
    Tendsto (fun n : ℕ =>
      let l := (n : ℝ) ^ 3 * L
      let S := cutoffCube (2 * π / l) (n * Q)
      let ε := c / (n : ℝ) ^ 13
      l ^ 3 * (exactRate m₁ m₂ l (ε * g) (n * t)
        (velocityLabel m₁ l v₁) (velocityLabel m₂ l v₂) S / ε ^ 2))
      atTop (𝓝 (4 * π * a ^ 2 * ‖v₁ - v₂‖)) :=
  tendsto_incoming_velocities_pow h₁ h₂ a hL ht hQ v₁ v₂ hc (by decide : 6 < 13)

end

end PhyslibColdAtoms.Mixtures.Contact
