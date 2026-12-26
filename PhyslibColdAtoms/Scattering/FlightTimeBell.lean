/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.FlightTime
import PhyslibColdAtoms.Scattering.MotionBell
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import PhyslibColdAtoms.Scattering.TotalMoments

/-!
# How long the flights must be

## Overview

The value of `S` after a flight of the time `t` differs from the one of the model by an error that falls like `1/t`, if two bounds on the wave fall like `1/t`: `lam ≤ Lam/t` for how much it changes over a momentum `1/t` (`Steady`), and
`e ≤ E/t` for the pairs that close to the edge of the selection (`Edge`), with fixed `Lam` and `E`. So a flight that is long enough for a given loss `ε` has an explicit length, `flightCost/(P ε)`, with the number `P` of selected pairs per
trial. What the wave lacks of its final momenta when the pulses begin comes on top of `ε`. `flightCost` is a formula in the strengths and durations of the pulses, the widths of the beams, the kick of the lasers, the velocities of the atoms, and the size of the place in which the
pairs start.

A wave that is cut off at the edge of a selection is steady only up to `√e` (`Steady.cut`). If `e` falls like `1/t`, the errors fall like `1/√t`, and the same formula holds with `√t` in place of `t`. That `e` falls like this is a hypothesis on the
edge. It isn't true of every measurable selection. `SelectionEdge` proves it for edges of finite area, and `SmoothPairs` derives both bounds after a collision from the beam.

## Key results

* `abs_countCHSH_sub_le_of_counts` : `S` from counts that are off by at most `x` is off by at most `32 x/P`.
* `flight_time_chsh` : **the flight time that keeps `S` within `ε` of the model.**
* `steady_of_place` : a wave that starts within the distance `X` from the origin has `lam = X/T`.
* `Steady.cut` : the same for a wave that is cut off at the edge of the selection.
* `waveSum_gaussian`, `waveSum_gaussian_profile` : **a Gaussian beam is a sum of plane waves**, with `m = 1 + √6/β` and `n = 6/β²` for the width `β`.
* `LongTail.start_le`, `LongTail.flight_time_chsh` : **the same after a collision** of two atoms with a core and a `1/r⁶` tail.

## Hypotheses

Those of `FlightTime` and `MotionBell`, with one pair per trial and two momentum states for each atom. The distance `g` of the wave of the collision from its final momenta at the time `t` stays in the result. It tends to zero
(`LongTail.tendsto_waveGap`), and `SettledBell` shows how fast. The numbers are far from the best: they are products of worst cases.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate ENNReal

/-! ## A. `S` from four counts that are nearly right -/

/-- A correlation from counts that are off by at most `x`. -/
lemma abs_corr_div_sub_le {N N₀ : Fin 2 → Fin 2 → ℝ} {x P : ℝ} (h : ∀ i j, |N i j - N₀ i j| ≤ x) (hN : ∀ i j, 0 ≤ N i j) (hP : 0 < P) (tot : N₀ 0 0 + N₀ 0 1 + N₀ 1 0 + N₀ 1 1 = P) :
    |corr N / (N 0 0 + N 0 1 + N 1 0 + N 1 1) - corr N₀ / (N₀ 0 0 + N₀ 0 1 + N₀ 1 0 + N₀ 1 1)| ≤ 8 * x / P := by
  rw [tot]
  obtain ⟨T, hT⟩ : ∃ T, T = N 0 0 + N 0 1 + N 1 0 + N 1 1 := ⟨_, rfl⟩
  rw [← hT]
  have a := fun i j => abs_le.1 (h i j)
  have x0 : 0 ≤ x := (abs_nonneg _).trans (h 0 0)
  have h1 : |corr N - corr N₀| ≤ 4 * x := by
    simp only [corr]
    rw [abs_le]; constructor <;> linarith [(a 0 0).1, (a 0 0).2, (a 0 1).1, (a 0 1).2, (a 1 0).1, (a 1 0).2, (a 1 1).1, (a 1 1).2]
  have h2 : |T - P| ≤ 4 * x := by
    rw [hT, ← tot, abs_le]; constructor <;> linarith [(a 0 0).1, (a 0 0).2, (a 0 1).1, (a 0 1).2, (a 1 0).1, (a 1 0).2, (a 1 1).1, (a 1 1).2]
  have h3 : |corr N| ≤ T := by
    rw [hT]; simp only [corr]
    rw [abs_le]; constructor <;> linarith [hN 0 0, hN 0 1, hN 1 0, hN 1 1]
  have h4 : |corr N / T - corr N / P| ≤ 4 * x / P := by
    rcases ((abs_nonneg _).trans h3).eq_or_lt with t0 | t0
    · have : corr N = 0 := abs_nonpos_iff.1 (h3.trans t0.symm.le)
      rw [this]; simpa using by positivity
    · have e : corr N / T - corr N / P = corr N / T * ((P - T) / P) := by field_simp
      rw [e, abs_mul, abs_div (P - T), abs_of_pos hP, abs_sub_comm]
      have : |corr N / T| ≤ 1 := by rw [abs_div, abs_of_pos t0]; exact (div_le_one t0).2 h3
      calc _ ≤ 1 * (|T - P| / P) := mul_le_mul_of_nonneg_right this (by positivity)
        _ ≤ _ := by rw [one_mul]; gcongr
  have h5 : |corr N / P - corr N₀ / P| ≤ 4 * x / P := by rw [← sub_div, abs_div, abs_of_pos hP]; gcongr
  calc _ ≤ 4 * x / P + 4 * x / P := (abs_sub_le _ _ _).trans (add_le_add h4 h5)
    _ = _ := by ring

/-- **`S` from counts that are off by at most `x`**, for `P` selected pairs per trial. -/
theorem abs_countCHSH_sub_le_of_counts {N N₀ : ℝ → ℝ → Fin 2 → Fin 2 → ℝ} {x P : ℝ} (h : ∀ φ₁ φ₂ i j, |N φ₁ φ₂ i j - N₀ φ₁ φ₂ i j| ≤ x) (hN : ∀ φ₁ φ₂ i j, 0 ≤ N φ₁ φ₂ i j) (hP : 0 < P)
    (tot : ∀ φ₁ φ₂, N₀ φ₁ φ₂ 0 0 + N₀ φ₁ φ₂ 0 1 + N₀ φ₁ φ₂ 1 0 + N₀ φ₁ φ₂ 1 1 = P) (a₀ a₁ b₀ b₁ : ℝ) :
    |countCHSH N a₀ a₁ b₀ b₁ - countCHSH N₀ a₀ a₁ b₀ b₁| ≤ 32 * x / P := by
  have k := fun φ₁ φ₂ => abs_le.1 (abs_corr_div_sub_le (h φ₁ φ₂) (hN φ₁ φ₂) hP (tot φ₁ φ₂))
  have e : 32 * x / P = 8 * x / P + 8 * x / P + 8 * x / P + 8 * x / P := by ring
  simp only [countCHSH, bellS]
  rw [e, abs_le]
  constructor <;> linarith [(k a₀ b₀).1, (k a₀ b₀).2, (k a₀ b₁).1, (k a₀ b₁).2, (k a₁ b₀).1, (k a₁ b₀).2, (k a₁ b₁).1, (k a₁ b₁).2]

/-! ## B. The flight time -/

/-- The pairs per trial with momenta in `D`. -/
noncomputable def pairsIn (D : Set (Both Space3 Space3)) (f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) : ℝ :=
  ∫ κ in D, ((‖f (0, 0) κ‖ ^ 2 + ‖f (1, 1) κ‖ ^ 2) + (‖f (0, 1) κ‖ ^ 2 + ‖f (1, 0) κ‖ ^ 2))

namespace FlightNumbers

variable (F : FlightNumbers)

/-- The error of the paths, times the flight time. `Lam` is how much the wave changes with the momentum. -/
noncomputable def pathCost (Lam : ℝ) : ℝ := 16 * F.a * (F.σ + 4 * (F.ρ₁ - F.ρ₀)) * placeRate F.m F.n F.r F.N F.V F.τ F.slope 1 Lam

/-- **What a finite flight costs**: `S` loses at most this number over the flight time, for each selected pair per trial. `E` is how many pairs there are near the edge of the selection. -/
noncomputable def flightCost (Lam E : ℝ) : ℝ := 32 * (8 * F.N * F.pathCost Lam + F.overlap 1 Lam E)

end FlightNumbers

section Flight

variable {A₁ A₂ : FlyingAtom} {F : FlightNumbers} (b₁ : F.Bound A₁) (b₂ : F.Bound A₂) (o : F.Ordered)
include b₁ o

/-- The error of the counts falls with the time of flight. `s` is the time `t`, or `√t` for a wave that is cut off at sharp edges. -/
lemma countError_le {t s lam e d Lam E : ℝ} (hs : 0 < s) (hst : s ≤ t) (N0 : 0 ≤ F.N) (V0 : 0 ≤ F.V) (l0 : 0 ≤ lam) (d0 : 0 ≤ d) (hl : lam ≤ Lam / s) (he : e ≤ E / s) (hd : 3 * d ≤ F.N)
    (long : F.pathCost Lam ≤ F.N * s) : F.countError t lam e d ≤ 8 * F.N * d + F.flightCost Lam E / 32 / s := by
  obtain ⟨a0, m0, n0, r0, σ0, st, sl⟩ := FlightNumbers.Bound.signs b₁ o
  have τ0 : 0 ≤ F.τ := σ0.trans o.σ_le
  have ρ0 : 0 ≤ F.ρ₁ - F.ρ₀ := sub_nonneg.2 o.ρ_le
  have w0 := o.w_pos
  have pi0 := Real.pi_pos
  have ht : 0 < t := hs.trans_le hst
  have q1 : placeRate F.m F.n F.r F.N F.V F.τ F.slope t lam ≤ placeRate F.m F.n F.r F.N F.V F.τ F.slope 1 Lam / s := by
    simp only [placeRate, div_one]
    have h1 : (F.slope * F.N + F.τ * F.V) / t ≤ (F.slope * F.N + F.τ * F.V) / s := by gcongr
    have h2 : 2 * F.r * F.N / t ≤ 2 * F.r * F.N / s := by gcongr
    calc _ ≤ F.m * (Lam / s + (F.slope * F.N + F.τ * F.V) / s) + F.n * (2 * F.r * F.N / s) := by gcongr
      _ = _ := by ring
  have q2 : F.offPath t lam d ≤ d + F.pathCost Lam / s := by
    rw [FlightNumbers.offPath, FlightNumbers.pathCost, mul_div_assoc]; gcongr
  have q3 : F.overlap t lam e ≤ F.overlap 1 Lam E / s := by
    simp only [FlightNumbers.overlap, div_one]
    have h1 : F.slope * F.N / t ≤ F.slope * F.N / s := by gcongr
    calc _ ≤ (256 * (Lam / s + F.slope * F.N / s) * F.N + 162 * (E / s)) * (1 + Real.pi / F.w) := by gcongr
      _ = _ := by ring
  have δ0 : 0 ≤ F.offPath t lam d := by rw [FlightNumbers.offPath, placeRate]; positivity
  have K : F.pathCost Lam / s ≤ F.N := (div_le_iff₀ hs).2 long
  rw [FlightNumbers.countError]
  have h3 : F.offPath t lam d * (4 * F.N + 3 * F.offPath t lam d) ≤ F.offPath t lam d * (8 * F.N) := mul_le_mul_of_nonneg_left (by linarith) δ0
  have h4 : F.offPath t lam d * (8 * F.N) ≤ (d + F.pathCost Lam / s) * (8 * F.N) := mul_le_mul_of_nonneg_right q2 (by positivity)
  have e1 : F.flightCost Lam E / 32 / s = 8 * F.N * (F.pathCost Lam / s) + F.overlap 1 Lam E / s := by rw [FlightNumbers.flightCost]; ring
  rw [e1]
  linarith

include b₂

/-- **How far `S` is from the one of the model** after a flight of the time `t`. -/
theorem abs_flight_chsh_sub_le {t lam e d : ℝ} (ht : 0 < t) (hτ : F.τ ≤ t) {D : Set (Both Space3 Space3)} (mD : MeasurableSet D)
    {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (hf : F.Wave A₁ A₂ D t lam e f) (hP : 0 < pairsIn D f) {y z : ℝ → ℝ → ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)}
    (h : ∀ φ₁ φ₂, PairFlight A₁ A₂ t F.σ F.ρ₀ F.ρ₁ φ₁ φ₂ (y φ₁ φ₂) (z φ₁ φ₂))
    (start : ∀ φ₁ φ₂, sizeOf₂ (y φ₁ φ₂ 0 - fun i => mult (fun κ => ph (-(t * (pairMirror A₁ A₂).energy i κ))) (f i)) ≤ d) (a₀ a₁ b₀ b₁' : ℝ) :
    |countCHSH (fun φ₁ φ₂ i j => countIn D (z φ₁ φ₂ F.ρ₁ (i, j))) a₀ a₁ b₀ b₁' -
      countCHSH (fun φ₁ φ₂ i j => ∫ κ in D, modelCount A₁ A₂ φ₁ φ₂ (fun n => f n) 0 i j κ) a₀ a₁ b₀ b₁'| ≤ 32 * F.countError t lam e d / pairsIn D f :=
  abs_countCHSH_sub_le_of_counts (fun φ₁ φ₂ i j => (h φ₁ φ₂).abs_count_sub_le b₁ b₂ o ht hτ mD hf (start φ₁ φ₂) i j 0) (fun _ _ _ _ => integral_nonneg fun _ => sq_nonneg _) hP
    (fun φ₁ φ₂ => sum_modelCount A₁ A₂ φ₁ φ₂ D f) a₀ a₁ b₀ b₁'

/-- **The flight time that keeps `S`.** Any flight of at least `flightCost/(P ε)`, with `P` selected pairs per trial, has an `S` within `ε` of the one of the model, up to the part `d` by which the
collision hasn't settled yet when the mirror pulses begin. The bounds `lam ≤ Lam/s` and `e ≤ E/s` are hypotheses. `s` is the flight time `t` for a wave that satisfies them with `t`, and `√t` for
one that is cut off at an edge near which there are at most `O(1/t)` of the pairs. -/
theorem flight_time_chsh {t s lam e d Lam E ε : ℝ} (hs : 0 < s) (hst : s ≤ t) (hτ : F.τ ≤ t) {D : Set (Both Space3 Space3)} (mD : MeasurableSet D)
    {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (hf : F.Wave A₁ A₂ D t lam e f) (hl : lam ≤ Lam / s) (he : e ≤ E / s) (hP : 0 < pairsIn D f) (hε : 0 < ε) (hd : 3 * d ≤ F.N)
    (long : F.pathCost Lam ≤ F.N * s) (time : F.flightCost Lam E / (pairsIn D f * ε) ≤ s) {y z : ℝ → ℝ → ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)}
    (h : ∀ φ₁ φ₂, PairFlight A₁ A₂ t F.σ F.ρ₀ F.ρ₁ φ₁ φ₂ (y φ₁ φ₂) (z φ₁ φ₂))
    (start : ∀ φ₁ φ₂, sizeOf₂ (y φ₁ φ₂ 0 - fun i => mult (fun κ => ph (-(t * (pairMirror A₁ A₂).energy i κ))) (f i)) ≤ d) (a₀ a₁ b₀ b₁' : ℝ) :
    |countCHSH (fun φ₁ φ₂ i j => countIn D (z φ₁ φ₂ F.ρ₁ (i, j))) a₀ a₁ b₀ b₁' -
      countCHSH (fun φ₁ φ₂ i j => ∫ κ in D, modelCount A₁ A₂ φ₁ φ₂ (fun n => f n) 0 i j κ) a₀ a₁ b₀ b₁'| ≤ ε + 256 * F.N * d / pairsIn D f := by
  refine (abs_flight_chsh_sub_le b₁ b₂ o (hs.trans_le hst) hτ mD hf hP h start a₀ a₁ b₀ b₁').trans ?_
  have N0 : 0 ≤ F.N := (norm_nonneg _).trans (hf.size 0)
  have k := countError_le b₁ o hs hst N0 (hf.spread 0 0).nonneg (hf.steady 0).nonneg ((sizeOf₂_nonneg _).trans (start 0 0)) hl he hd long
  have c : F.flightCost Lam E / s ≤ pairsIn D f * ε := (div_le_iff₀ hs).2 (by rw [mul_comm]; exact (div_le_iff₀ (by positivity)).1 time)
  rw [div_le_iff₀ hP, add_mul, div_mul_cancel₀ _ hP.ne']
  have e1 : F.flightCost Lam E / 32 / s = F.flightCost Lam E / s / 32 := by ring
  rw [e1] at k
  linarith

end Flight

/-! ## C. When a wave is steady -/

section Steady

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [MeasurableSpace S] [BorelSpace S]

/-- **A wave that starts near the origin is steady.** Without the free flight the atoms would be at the places `x = 2πy`, with `X²` their mean square distance from the origin, times the number of pairs.
Then `lam = X/T`: the place at the time `T` is `vT` up to where the atom came from. -/
theorem steady_of_place {T X : ℝ} (hT : 0 < T) {f : Packet S} (h : Spread (fun y : S => (2 * Real.pi) • y) X (inSpace f)) : Steady T (X / T) f := fun η => by
  have X0 := h.nonneg
  have t : Tame fun y : S => ph (2 * Real.pi * ⟪T⁻¹ • η, y⟫_ℝ) := tame_ph (by fun_prop)
  rw [← inSpace.norm_map, map_sub, inSpace_shift]
  have e : mult (fun y : S => ph (2 * Real.pi * ⟪T⁻¹ • η, y⟫_ℝ)) (inSpace f) - inSpace f = mult (fun y : S => ph (2 * Real.pi * ⟪T⁻¹ • η, y⟫_ℝ) - 1) (inSpace f) := by
    rw [← mult_sub_mult t (tame_const 1), mult_one]
  rw [e]
  refine (norm_mult_le_spread h (t.sub (tame_const 1)) (a := 0) (b := T⁻¹ * ‖η‖) le_rfl (by positivity) fun y => ?_).trans ?_
  · have k := norm_ph_sub_le (2 * Real.pi * ⟪T⁻¹ • η, y⟫_ℝ) 0
    rw [ph_zero, sub_zero] at k
    refine k.trans ?_
    rw [zero_add, ← inner_smul_right]
    refine (abs_real_inner_le_norm _ _).trans_eq ?_
    rw [norm_smul T⁻¹, Real.norm_of_nonneg (by positivity)]
  · rw [zero_mul, zero_add, div_mul_eq_mul_div, inv_mul_eq_div, div_mul_eq_mul_div]
    exact (div_le_div_iff_of_pos_right hT).2 (by nlinarith [norm_nonneg η])

/-- **A wave that is cut off at the edge of the selection** is still steady, but only as the root of the number of pairs near the edge. -/
theorem Steady.cut {T lam e : ℝ} {D : Set S} (mD : MeasurableSet D) {f : Packet S} (h : Steady T lam f) (he : Edge D T e f) :
    Steady T (lam + Real.sqrt e) (Scattering.mult (chosen D) f) := fun η => by
  classical
  have tD := tame_chosen mD
  have tD' : Tame fun κ => chosen D (κ - T⁻¹ • η) := tD.comp (by fun_prop)
  have e0 : 0 ≤ e := by simpa using (integral_nonneg fun κ => by positivity).trans (he 0)
  have e1 : shift (T⁻¹ • η) (Scattering.mult (chosen D) f) - Scattering.mult (chosen D) f = Scattering.mult (fun κ => chosen D (κ - T⁻¹ • η)) (shift (T⁻¹ • η) f - f) +
      Scattering.mult (fun κ => chosen D (κ - T⁻¹ • η) - chosen D κ) f := by
    rw [shift_mult tD, map_sub, ← mult_sub_mult tD' tD]; abel
  rw [e1]
  have k1 : ‖Scattering.mult (fun κ => chosen D (κ - T⁻¹ • η)) (shift (T⁻¹ • η) f - f)‖ ≤ lam * (1 + ‖η‖) :=
    ((norm_mult_le tD'.meas (fun κ => norm_chosen_le D _) _).trans_eq (one_mul _)).trans (h η)
  have k2 : ‖Scattering.mult (fun κ => chosen D (κ - T⁻¹ • η) - chosen D κ) f‖ ≤ Real.sqrt e * (1 + ‖η‖) := by
    have k3 : ‖Scattering.mult (fun κ => chosen D (κ - T⁻¹ • η) - chosen D κ) f‖ ^ 2 ≤ e * (1 + ‖η‖) := by
      rw [norm_mult_sq (tD'.sub tD)]
      have k4 := he (-η)
      rw [norm_neg] at k4
      refine (le_of_eq (integral_congr_ae (ae_of_all _ fun κ => ?_))).trans k4
      have : ‖chosen D (κ - T⁻¹ • η) - chosen D κ‖ ^ 2 = ‖chosen D (κ - T⁻¹ • η) - chosen D κ‖ := by
        by_cases h1 : κ - T⁻¹ • η ∈ D <;> by_cases h2 : κ ∈ D <;> simp [chosen, h1, h2]
      simp only [smul_neg, ← sub_eq_add_neg, this]
    refine (Real.le_sqrt_of_sq_le k3).trans ?_
    rw [Real.sqrt_mul e0]
    gcongr
    exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [norm_nonneg η]⟩
  refine (norm_add_le _ _).trans ?_
  rw [add_mul]
  exact add_le_add k1 k2

/-- Without a selection there is no edge. -/
lemma edge_univ (T : ℝ) (f : Packet S) : Edge univ T 0 f := fun η => by simp [chosen]

omit [FiniteDimensional ℝ S] [BorelSpace S] in
lemma WaveSum.mono {g : S → ℂ} {m n m' n' : ℝ} (h : WaveSum g m n) (hm : m ≤ m') (hn : n ≤ n') : WaveSum g m' n' := by
  obtain ⟨μ, G, sf, iG, i1, i2, h1, h2, rep⟩ := h
  exact ⟨μ, G, sf, iG, i1, i2, h1.trans hm, h2.trans hn, rep⟩

end Steady

/-! ## D. A Gaussian beam -/

/-- The mean square of a Gaussian in three dimensions. -/
lemma integral_sq_gaussian {b : ℝ} (hb : 0 < b) : (Integrable fun Q : Space3 => ‖Q‖ ^ 2 * Real.exp (-(b * ‖Q‖ ^ 2))) ∧
    ∫ Q : Space3, ‖Q‖ ^ 2 * Real.exp (-(b * ‖Q‖ ^ 2)) = 3 / (2 * b) * ∫ Q : Space3, Real.exp (-(b * ‖Q‖ ^ 2)) := by
  have e : ∀ Q : Space3, ‖Q‖ ^ 2 * Real.exp (-(b * ‖Q‖ ^ 2)) = ∑ i : Fin 3, ⟪(EuclideanSpace.basisFun (Fin 3) ℝ) i, Q⟫_ℝ ^ 2 * Real.exp (-(b * ‖Q‖ ^ 2)) := fun Q => by
    rw [← Finset.sum_mul, ← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_sq_norm_inner_right Q]
    simp only [Real.norm_eq_abs, sq_abs]
  have one : ∀ i : Fin 3, ∫ Q : Space3, ⟪(EuclideanSpace.basisFun (Fin 3) ℝ) i, Q⟫_ℝ ^ 2 * Real.exp (-(b * ‖Q‖ ^ 2)) = 1 / (2 * b) * ∫ Q : Space3, Real.exp (-(b * ‖Q‖ ^ 2)) := fun i => by
    obtain ⟨N, σ, hN, hσ, -, h2, -⟩ := gaussian_moments hb ((EuclideanSpace.basisFun (Fin 3) ℝ) i)
    rw [h2, hσ, hN, (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one, one_pow]
  have ii : ∀ i : Fin 3, Integrable fun Q : Space3 => ⟪(EuclideanSpace.basisFun (Fin 3) ℝ) i, Q⟫_ℝ ^ 2 * Real.exp (-(b * ‖Q‖ ^ 2)) := fun i => integrable_pow_mul_exp hb _ 2
  simp only [e]
  refine ⟨integrable_finsetSum _ fun i _ => ii i, ?_⟩
  rw [integral_finsetSum _ fun i _ => ii i, Finset.sum_congr rfl fun i _ => one i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

/-- **A Gaussian beam as a sum of plane waves.** The wider it is, the smaller are the numbers. -/
theorem waveSum_gaussian (v₀ : Space3) {β : ℝ} (hβ : 0 < β) : WaveSum (fun v : Space3 => ((Real.exp (-(‖v - v₀‖ ^ 2 / β ^ 2)) : ℝ) : ℂ)) (1 + Real.sqrt 6 / β) (6 / β ^ 2) := by
  obtain ⟨b, hb⟩ : ∃ b, b = β ^ 2 / 4 := ⟨_, rfl⟩
  have b0 : 0 < b := by rw [hb]; positivity
  obtain ⟨g, hg⟩ : ∃ g : Space3 → ℝ, g = fun Q => Real.exp (-(b * ‖Q‖ ^ 2)) := ⟨_, rfl⟩
  have ig : Integrable g := by rw [hg]; simpa using integrable_pow_mul_exp b0 (0 : Space3) 0
  have g0 : ∀ Q, 0 < g Q := fun Q => by rw [hg]; exact Real.exp_pos _
  obtain ⟨i2, m2⟩ := integral_sq_gaussian b0
  obtain ⟨N, hN⟩ : ∃ N, N = ∫ Q, g Q := ⟨_, rfl⟩
  have N0 : 0 < N := by rw [hN, hg]; rw [hg] at ig; exact integral_exp_pos ig
  have m2' : ∫ Q, ‖Q‖ ^ 2 * g Q = 6 / β ^ 2 * N := by
    rw [hN, hg, m2, hb]; congr 1; field_simp; ring
  have i2' : Integrable fun Q => ‖Q‖ ^ 2 * g Q := by rw [hg]; exact i2
  obtain ⟨G, hG⟩ : ∃ G : Space3 → ℂ, G = fun η => ((N⁻¹ * g η : ℝ) : ℂ) * ph (-⟪η, v₀⟫_ℝ) := ⟨_, rfl⟩
  have nG : ∀ η, ‖G η‖ = N⁻¹ * g η := fun η => by rw [hG, norm_mul, norm_ph, mul_one, Complex.norm_real, Real.norm_of_nonneg (by have := g0 η; positivity)]
  have cg : Continuous g := by rw [hg]; fun_prop
  have cG : Continuous G := by rw [hG]; unfold ph; fun_prop
  have s6 : 0 < Real.sqrt 6 := by positivity
  have sq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  -- the mean of `|η|` from the one of `|η|²`
  have pt : ∀ η : Space3, ‖G η‖ * (1 + ‖η‖) ≤ N⁻¹ * ((1 + Real.sqrt 6 / β / 2) * g η + β / Real.sqrt 6 / 2 * (‖η‖ ^ 2 * g η)) := fun η => by
    rw [nG, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have k : ‖η‖ ≤ Real.sqrt 6 / β / 2 + β / Real.sqrt 6 / 2 * ‖η‖ ^ 2 := by
      have := sq_nonneg (Real.sqrt 6 / β - ‖η‖)
      have e : β / Real.sqrt 6 * (Real.sqrt 6 / β - ‖η‖) ^ 2 = Real.sqrt 6 / β - 2 * ‖η‖ + β / Real.sqrt 6 * ‖η‖ ^ 2 := by field_simp; ring
      have : 0 ≤ β / Real.sqrt 6 * (Real.sqrt 6 / β - ‖η‖) ^ 2 := by positivity
      linarith
    calc g η * (1 + ‖η‖) ≤ g η * (1 + (Real.sqrt 6 / β / 2 + β / Real.sqrt 6 / 2 * ‖η‖ ^ 2)) := mul_le_mul_of_nonneg_left (by linarith) (g0 η).le
      _ = _ := by ring
  have ib : Integrable fun η : Space3 => N⁻¹ * ((1 + Real.sqrt 6 / β / 2) * g η + β / Real.sqrt 6 / 2 * (‖η‖ ^ 2 * g η)) := ((ig.const_mul _).add (i2'.const_mul _)).const_mul _
  refine ⟨volume, G, inferInstance, ?_, ib.mono' (by fun_prop) (ae_of_all _ fun η => ?_), ?_, ?_, ?_, fun x => ?_⟩
  · exact (ig.const_mul N⁻¹).mono' cG.aestronglyMeasurable (ae_of_all _ fun η => (nG η).le)
  · rw [Real.norm_of_nonneg (by positivity)]; exact pt η
  · refine (i2'.const_mul N⁻¹).congr (ae_of_all _ fun η => ?_)
    simp only [nG]; ring
  · refine (integral_mono_of_nonneg (ae_of_all _ fun η => by positivity) ib (ae_of_all _ pt)).trans (le_of_eq ?_)
    rw [integral_const_mul, integral_add (ig.const_mul _) (i2'.const_mul _), integral_const_mul, integral_const_mul, m2', ← hN]
    field_simp
    nlinarith [sq6]
  · refine le_of_eq ?_
    have e : ∀ η : Space3, ‖G η‖ * ‖η‖ ^ 2 = N⁻¹ * (‖η‖ ^ 2 * g η) := fun η => by rw [nG]; ring
    simp only [e]
    rw [integral_const_mul, m2']; field_simp
  · have F := fun w : Space3 => GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := Space3) (b := (b : ℂ)) (by simpa using b0) Complex.I w
    have e1 : ∀ w : Space3, ∫ η : Space3, ((g η : ℝ) : ℂ) * ph ⟪η, w⟫_ℝ = (Real.pi / b : ℂ) ^ (Module.finrank ℝ Space3 / 2 : ℂ) * Complex.exp (Complex.I ^ 2 * ‖w‖ ^ 2 / (4 * b)) := fun w => by
      rw [← F w]
      refine integral_congr_ae (ae_of_all _ fun η => ?_)
      simp only [hg, ph]
      rw [Complex.ofReal_exp, ← Complex.exp_add, real_inner_comm]
      congr 1; push_cast; ring
    have e2 : ((N : ℝ) : ℂ) = (Real.pi / b : ℂ) ^ (Module.finrank ℝ Space3 / 2 : ℂ) := by
      have := e1 0
      simp only [inner_zero_right, ph_zero, mul_one, norm_zero] at this
      rw [hN, ← integral_complex_ofReal, this]; simp
    have e3 : ∫ η, G η * ph ⟪η, x⟫_ℝ = ((N⁻¹ : ℝ) : ℂ) * ∫ η : Space3, ((g η : ℝ) : ℂ) * ph ⟪η, x - v₀⟫_ℝ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun η => ?_)
      simp only [hG]
      rw [inner_sub_right, sub_eq_neg_add, ph_add]; push_cast; ring
    have n0 : ((N : ℝ) : ℂ) ≠ 0 := by exact_mod_cast N0.ne'
    rw [e3, e1, ← e2, Complex.ofReal_inv, ← mul_assoc, inv_mul_cancel₀ n0, one_mul]
    beta_reduce
    rw [Complex.ofReal_exp]
    congr 1
    rw [Complex.I_sq, hb]; push_cast; field_simp

/-- The profile of a Gaussian beam of the width `b` in the momentum, for an atom with `ħ/2m = c`. -/
theorem waveSum_gaussian_profile (κ₀ : Space3) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    WaveSum (fun v : Space3 => (((BeamProfile.gaussian κ₀ b).strength ((2 * c)⁻¹ • v) : ℝ) : ℂ)) (1 + Real.sqrt 6 / (2 * c * b)) (6 / (2 * c * b) ^ 2) := by
  have h := waveSum_gaussian ((2 * c) • κ₀) (β := 2 * c * b) (by positivity)
  have e : (fun v : Space3 => (((BeamProfile.gaussian κ₀ b).strength ((2 * c)⁻¹ • v) : ℝ) : ℂ)) = fun v => ((Real.exp (-(‖v - (2 * c) • κ₀‖ ^ 2 / (2 * c * b) ^ 2)) : ℝ) : ℂ) := funext fun v => by
    have e1 : (2 * c)⁻¹ • v - κ₀ = (2 * c)⁻¹ • (v - (2 * c) • κ₀) := by rw [smul_sub, inv_smul_smul₀ (by positivity : 2 * c ≠ 0)]
    simp only [BeamProfile.gaussian]
    rw [e1, norm_smul, Real.norm_of_nonneg (by positivity)]
    congr 3; field_simp
  rw [e]; exact h

/-! ## E. After a collision -/

namespace LongTail

variable {L : LongTail} {D R : ℝ} (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6) (M : TwoMasses)
  {F : Space3 → SquareIntegrable} (hF2 : Integrable fun P => ‖F P‖ ^ 2) {G : Space3 → Space3 → ℂ} (hG : IsFinal hR hD M F G)
include hF2 hG

/-- **How far a pair is from its final momenta when the pulses begin**: twice what is left of the settling of the whole wave. -/
theorem start_le (B : BraggBeams) (P₀ p p' : Space3) (T₁ T₂ : ℝ) {E : Fin 2 × Fin 2 → Set (Space3 × Space3)} (mE : ∀ i, MeasurableSet (E i)) {t g : ℝ} (g0 : 0 ≤ g)
    {Φ : Space3 → Space3 → ℂ} (hΦ : IsWaveOfPair M t (fun P => flight hR hD M.c_pos t (F P)) Φ)
    (gap : ∫⁻ y : Space3 × Space3, ‖waveGap M t Φ G (M.split y).1 (M.split y).2‖ₑ ^ 2 ≤ ENNReal.ofReal (g ^ 2)) {y₀ : Fin 2 × Fin 2 → Packet (Both Space3 Space3)}
    (start : ∀ i, y₀ i =ᵐ[volume] fun κ => ph (t * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) * nearSelected p p' (E i) Φ i κ) :
    sizeOf₂ (y₀ - fun i => mult (fun κ => ph (-(t * (pairMirror (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂)).energy i κ))) ((memLp_near_final hR hD M hF2 hG p p' (mE i) i).toLp _)) ≤ 2 * g := by
  refine (sizeOf₂_le_of_forall g0 fun i => ?_).trans_eq (by rw [show ((Fintype.card (Fin 2 × Fin 2) : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
  have k := fun i => unphase (norm_ph _) (start i)
  have h := (ofReal_norm_near_sub_le hR hD M hF2 hG B P₀ p p' T₁ T₂ mE hΦ (fun i => (k i).2) i).trans gap
  have h2 := (ENNReal.ofReal_le_ofReal_iff (sq_nonneg g)).1 h
  refine le_trans (le_of_eq ?_) (abs_le_of_sq_le_sq' h2 g0).2
  rw [Pi.sub_apply, mult_energy]
  conv_lhs => rw [(k i).1]
  rw [← smul_sub, norm_smul, norm_ph, one_mul]
  rfl

/-- **How long the flights must be after a collision.** The pair collides, flies for the time `t`, and then goes through its laser beams. `S` from the numbers of pairs is within
`ε + 512 N g/P` of the `S` of the model for the final momenta of the collision, for every flight with `s ≥ flightCost/(P ε)`. Here `g` is how far the wave of the collision still is from its
final momenta at the time `t`, `P` is the number of selected pairs per trial, and `s` is `t` or `√t`, for which `lam ≤ Lam/s` and `e ≤ C/s` have to hold. -/
theorem flight_time_chsh {K : FlightNumbers} (o : K.Ordered) (B : BraggBeams) (P₀ p p' : Space3) (T₁ T₂ : ℝ) (b₁ : K.Bound (B.flying₁ M P₀ p p' T₁)) (b₂ : K.Bound (B.flying₂ M P₀ p p' T₂))
    {E : Fin 2 × Fin 2 → Set (Space3 × Space3)} (mE : ∀ i, MeasurableSet (E i)) {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)}
    (hf : f = fun i => (memLp_near_final hR hD M hF2 hG p p' (mE i) i).toLp _) {t s lam e Lam C ε g : ℝ} (hs : 0 < s) (hst : s ≤ t) (hτ : K.τ ≤ t) {Q : Set (Both Space3 Space3)}
    (mQ : MeasurableSet Q) (wave : K.Wave (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) Q t lam e f) (hl : lam ≤ Lam / s) (he : e ≤ C / s) (hP : 0 < pairsIn Q f) (hε : 0 < ε)
    (long : K.pathCost Lam ≤ K.N * s) (time : K.flightCost Lam C / (pairsIn Q f * ε) ≤ s) (g0 : 0 ≤ g) (hg : 6 * g ≤ K.N)
    {Φ : Space3 → Space3 → ℂ} (hΦ : IsWaveOfPair M t (fun P => flight hR hD M.c_pos t (F P)) Φ)
    (gap : ∫⁻ y : Space3 × Space3, ‖waveGap M t Φ G (M.split y).1 (M.split y).2‖ₑ ^ 2 ≤ ENNReal.ofReal (g ^ 2))
    {y z : ℝ → ℝ → ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)}
    (fly : ∀ φ₁ φ₂, PairFlight (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) t K.σ K.ρ₀ K.ρ₁ φ₁ φ₂ (y φ₁ φ₂) (z φ₁ φ₂))
    (start : ∀ φ₁ φ₂ i, y φ₁ φ₂ 0 i =ᵐ[volume] fun κ => ph (t * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) * nearSelected p p' (E i) Φ i κ)
    (a₀ a₁ b₀ b₁' : ℝ) :
    |countCHSH (fun φ₁ φ₂ i j => countIn Q (z φ₁ φ₂ K.ρ₁ (i, j))) a₀ a₁ b₀ b₁' -
      countCHSH (fun φ₁ φ₂ i j => ∫ κ in Q, modelCount (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) φ₁ φ₂ (fun n => f n) 0 i j κ) a₀ a₁ b₀ b₁'| ≤ ε + 512 * K.N * g / pairsIn Q f := by
  have k := Scattering.flight_time_chsh b₁ b₂ o hs hst hτ mQ wave hl he hP hε (d := 2 * g) (by linarith) long time fly (fun φ₁ φ₂ => by
    rw [hf]; exact start_le hR hD M hF2 hG B P₀ p p' T₁ T₂ mE g0 hΦ gap (start φ₁ φ₂)) a₀ a₁ b₀ b₁'
  exact k.trans_eq (by ring)

end LongTail

end PhyslibColdAtoms.Scattering
