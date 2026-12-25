/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.HighWaveSizes
import PhyslibColdAtoms.Scattering.PlaneWave

/-!
# Summable bounds for all partial waves

## Overview

The results of `HighWaveSizes` for the partial waves of a potential with `|U| ≤ D/r⁶`, in a form
that can be summed over `l`. From some `l` on, every wave is a `HighWave`: no condition on the energy
or on the lower waves is needed. Relative to the amplitude far away, near any distance the waves
fall at least as `1/(l+1)⁹`, and at all distances from `r₁` on they differ from the free waves by at
most a constant times `1/(l+1)³`.

## Key results

* `LongTail.eventually_highWave` : every wave from some `l` on is a high wave.
* `LongTail.exists_value_bound` : the size of the waves near a given distance.
* `LongTail.exists_free_dist` : the distance to the free waves, at all distances.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open scoped Topology Interval

/-! ## A. The start of the wave -/

/-- Close to the core, or to the centre, a wave with `l ≥ 10` has `r u' ≥ 10 u`. -/
lemma ShortRange.radial_start (S : ShortRange) {l : ℕ} (hl : 10 ≤ l) (k : ℝ) :
    ∀ᶠ r in 𝓝[>] S.core, 0 < S.radial l k r ∧ 10 * S.radial l k r ≤ r * S.radialSlope l k r := by
  have h0 := S.core_nonneg
  have hpos := (S.radialFrom_radial l k).pos
  have hl' : (10 : ℝ) ≤ l := by exact_mod_cast hl
  refine hpos.and ?_
  set d := 2 * l + 2 with hd
  have cv := S.continuous_regular d k
  by_cases h : S.core = 0
  · have cg := continuous_gainSlope (d := d) (S.coeff_boundedBy k) cv h0
    have c1 : Continuous fun r => ((l : ℝ) - 9) * S.regular d k r +
        r * gainSlope d (S.coeff k) (S.regular d k) S.core r := by fun_prop
    have h1 : 0 < ((l : ℝ) - 9) * S.regular d k S.core +
        S.core * gainSlope d (S.coeff k) (S.regular d k) S.core S.core := by
      rw [h, S.regular_zero d k h]
      linarith
    filter_upwards [((c1.tendsto S.core).mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds h1),
      self_mem_nhdsWithin] with r hr hr'
    have hr0 : 0 < r := h0.trans_lt hr'
    have e1 : S.flux d k r = gained d (S.coeff k) (S.regular d k) S.core r := by
      rw [flux, slopeStart, ite_eq_left h, zero_add]
    rw [gainSlope_of_ge _ _ (le_of_lt hr')] at hr
    have e2 : r * S.radialSlope l k r - 10 * S.radial l k r = r ^ (l + 1) *
        (((l : ℝ) - 9) * S.regular d k r + r * (gained d (S.coeff k) (S.regular d k) S.core r / r ^ d)) := by
      rw [radialSlope, radial, ← hd, e1, hd, show 2 * l + 2 = (l + 1) + (l + 1) by ring,
        pow_add r (l + 1) (l + 1)]
      field_simp
      ring
    have := mul_pos (pow_pos hr0 (l + 1)) hr
    linarith
  · have hc0 : 0 < S.core := h0.lt_of_ne' h
    have c1 : ContinuousAt (fun r => r * S.radialSlope l k r - 10 * S.radial l k r) S.core :=
      (continuousAt_id.mul (S.continuousAt_radialSlope l k h)).sub
        (continuousAt_const.mul (S.continuous_radial l k).continuousAt)
    have h1 : 0 < S.core * S.radialSlope l k S.core - 10 * S.radial l k S.core := by
      rw [radialSlope, radial, S.regular_core _ k h, S.flux_core _ k h]
      simp only [mul_zero, zero_add, sub_zero]
      positivity
    filter_upwards [(c1.tendsto.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds h1)] with r hr
    linarith

namespace LongTail

variable (L : LongTail)

lemma radial_start {l : ℕ} (hl : 10 ≤ l) (k : ℝ) :
    ∀ᶠ r in 𝓝[>] L.core, 0 < L.radial l k r ∧ 10 * L.radial l k r ≤ r * L.radialSlope l k r := by
  have hb : L.core ≤ L.core + 1 := by linarith
  filter_upwards [(L.cut (L.core + 1) hb).radial_start hl k,
    Ioo_mem_nhdsGT (show L.core < L.core + 1 by linarith)] with r hr hr'
  obtain ⟨h1, h2⟩ := radial_eq_cut hb l k ⟨hr'.1.le, hr'.2.le⟩
  rwa [h1, h2]

/-! ## B. Every large enough `l` -/

/-- `√√(l(l+1))`. -/
noncomputable def rootL (l : ℕ) : ℝ := Real.sqrt (Real.sqrt (l * (l + 1)))

lemma rootL_facts {l : ℕ} (hl : 1 ≤ l) : 0 < rootL l ∧ (rootL l ^ 2) ^ 2 = l * (l + 1) ∧
    (l : ℝ) ≤ rootL l ^ 2 ∧ 1 ≤ rootL l ∧ rootL l ≤ l + 1 := by
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have h1 : 0 < Real.sqrt (l * (l + 1)) := Real.sqrt_pos.2 (by positivity)
  have h2 : rootL l ^ 2 = Real.sqrt (l * (l + 1)) := Real.sq_sqrt h1.le
  have h3 : (rootL l ^ 2) ^ 2 = l * (l + 1) := by rw [h2]; exact Real.sq_sqrt (by positivity)
  have h4 : 0 < rootL l := Real.sqrt_pos.2 h1
  have h5 : (l : ℝ) ≤ rootL l ^ 2 := le_of_sq_le_sq (by rw [h3]; nlinarith) (by positivity)
  have h6 : 1 ≤ rootL l := le_of_sq_le_sq (by linarith) h4.le
  refine ⟨h4, h3, h5, h6, ?_⟩
  have h7 : rootL l ^ 2 ≤ l + 1 := le_of_sq_le_sq (by rw [h3]; nlinarith) (by positivity)
  nlinarith

section High

variable {L} {D k : ℝ} (hD : ∀ r, L.core < r → |L.U r| ≤ D / r ^ 6) (hk : 0 < k)
include hD hk

/-- A wave with a large enough `l` is a high wave. -/
theorem highWave_of_large {l : ℕ} (hl : 10 + 2 * (90 + (L.bound + D)) + 64 * D * k ^ 4 + 2 * k * L.core ≤ l) :
    HighWave L.U l k L.core D (L.bound + D) (rootL l) (L.radial l k) (L.radialSlope l k) := by
  have h0 := L.core_nonneg
  have hD0 : 0 ≤ D := by
    have h1 := (abs_nonneg _).trans (hD (L.core + 1) (by linarith))
    have h2 : 0 < (L.core + 1) ^ 6 := by positivity
    exact (div_nonneg_iff.1 h1).elim (·.1) fun h => absurd h.2 (not_le.2 h2)
  have hb := L.boundedBy.nonneg
  have h3 : 0 ≤ 64 * D * k ^ 4 := by positivity
  have h4 : 0 ≤ 2 * k * L.core := by positivity
  have h10 : (10 : ℝ) ≤ l := by linarith
  have hl1 : 1 ≤ l := by have : (1 : ℝ) ≤ l := by linarith
                         exact_mod_cast this
  obtain ⟨g1, g2, g3, g4, g5⟩ := rootL_facts hl1
  refine ⟨fun ρ hρ => L.tailWave l k hρ, L.radial_start (by exact_mod_cast h10) k, h0, hk, g1, hl1, g2, hD,
    fun r hr => ?_, ?_, ?_, ?_⟩
  · have hr0 := h0.trans_lt hr
    rcases le_total r 1 with h1 | h1
    · have h5 : r ^ 2 ≤ 1 := pow_le_one₀ hr0.le h1
      have := L.boundedBy.abs_le r
      calc r ^ 2 * |L.U r| ≤ 1 * L.bound := by gcongr
        _ ≤ _ := by linarith
    · have h5 : 1 ≤ r ^ 4 := one_le_pow₀ h1
      calc r ^ 2 * |L.U r| ≤ r ^ 2 * (D / r ^ 6) := by gcongr; exact hD r hr
        _ = D / r ^ 4 := by field_simp
        _ ≤ D := div_le_self hD0 h5
        _ ≤ _ := by linarith
  · nlinarith
  · have h5 : (l : ℝ) ≤ (rootL l ^ 2) ^ 4 := by
      calc (l : ℝ) ≤ rootL l ^ 2 := g3
        _ ≤ _ := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  · rw [lt_div_iff₀ (by positivity)]
    linarith

omit hk in
/-- **From some `l` on every wave is a high wave**, for any potential of this kind and all wave
numbers up to `K` at once. -/
theorem eventually_highWave_le (K : ℝ) : ∀ᶠ l : ℕ in atTop, ∀ k, 0 < k → k ≤ K →
    HighWave L.U l k L.core D (L.bound + D) (rootL l) (L.radial l k) (L.radialSlope l k) := by
  have h0 := L.core_nonneg
  have hD0 : 0 ≤ D := by
    have h1 := (abs_nonneg _).trans (hD (L.core + 1) (by linarith))
    have h2 : 0 < (L.core + 1) ^ 6 := by positivity
    exact (div_nonneg_iff.1 h1).elim (·.1) fun h => absurd h.2 (not_le.2 h2)
  obtain ⟨N, hN⟩ := exists_nat_gt (10 + 2 * (90 + (L.bound + D)) + 64 * D * K ^ 4 + 2 * K * L.core)
  filter_upwards [eventually_ge_atTop N] with l hl k hk hkK
  have hl' : (N : ℝ) ≤ l := by exact_mod_cast hl
  have h3 : 64 * D * k ^ 4 ≤ 64 * D * K ^ 4 := by gcongr
  have h4 : 2 * k * L.core ≤ 2 * K * L.core := by gcongr
  exact highWave_of_large hD hk (by linarith)

/-- **From some `l` on every wave is a high wave**, for any potential of this kind and any energy. -/
theorem eventually_highWave : ∀ᶠ l : ℕ in atTop,
    HighWave L.U l k L.core D (L.bound + D) (rootL l) (L.radial l k) (L.radialSlope l k) :=
  (eventually_highWave_le hD k).mono fun _ h => h k hk le_rfl

/-- The amplitude far away, `√(A² + B²)`. -/
noncomputable def farNorm (L : LongTail) (l : ℕ) (k : ℝ) : ℝ :=
  Real.sqrt (L.farSin l k ^ 2 + L.farCos l k ^ 2)

omit hD hk in
lemma farNorm_nonneg (l : ℕ) : 0 ≤ L.farNorm l k := Real.sqrt_nonneg _

omit hD hk in
lemma farNorm_sq (l : ℕ) : L.farNorm l k ^ 2 = L.farSin l k ^ 2 + L.farCos l k ^ 2 :=
  Real.sq_sqrt (by positivity)

omit hD hk in
/-- `(l+1)⁻ᵖ` with `l` in place of `l + 1`. -/
private lemma inv_pow_le {l : ℕ} (hl : 1 ≤ l) (p : ℕ) :
    ((l : ℝ) ^ p)⁻¹ ≤ 2 ^ p * (((l : ℝ) + 1) ^ p)⁻¹ := by
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith) p

omit hk in
/-- **The size of the high waves from the core on**, for all wave numbers up to `K` at once: up to any
distance they fall faster than `1/(l+1)⁹`. -/
theorem exists_value_bound_start_le (K : ℝ) {b : ℝ} (hb0 : 0 < b) :
    ∀ᶠ l : ℕ in atTop, ∀ k, 0 < k → k ≤ K → ∀ x, L.core < x → x ≤ 2 * b → |L.radial l k x| ≤
      3 * (8 * K * b) ^ 10 * (((l : ℝ) + 1) ^ 9)⁻¹ * L.farNorm l k := by
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * K * b)
  filter_upwards [eventually_highWave_le hD K, eventually_ge_atTop N, eventually_ge_atTop 1]
    with l hh hlN hl1 k hk hkK x hx hxb
  have h := hh k hk hkK
  have hkb : 4 * k * b ≤ 4 * K * b := by gcongr
  obtain ⟨g1, g2, g3, g4, g5⟩ := rootL_facts hl1
  obtain ⟨tA, tB, -⟩ := tendsto_factors (R := L.core + 1) (lt_add_one _)
    (fun r hr => hD r ((lt_add_one _).trans hr)) hk l
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl1
  have hNl : (N : ℝ) ≤ l := by exact_mod_cast hlN
  have hn := L.farNorm_nonneg (k := k) l
  have hb2 : 2 * b ≤ rootL l ^ 2 / (2 * k) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  obtain ⟨h1, h2⟩ := h.value_le_pow tA tB hn (L.farNorm_sq l) ⟨hx, hxb.trans hb2⟩
  have hx0 := L.core_nonneg.trans_lt hx
  rw [abs_of_pos h1]
  refine h2.trans ?_
  have h3 : x / (rootL l ^ 2 / (2 * k)) ≤ 4 * k * b * (l : ℝ)⁻¹ := by
    calc x / (rootL l ^ 2 / (2 * k)) ≤ 2 * b / (l / (2 * k)) := by gcongr
      _ = _ := by field_simp; ring
  have h4 := inv_pow_le hl1 10
  calc (x / (rootL l ^ 2 / (2 * k))) ^ 10 * (3 * rootL l * L.farNorm l k)
      ≤ (4 * k * b * (l : ℝ)⁻¹) ^ 10 * (3 * (l + 1) * L.farNorm l k) := by
        have : 0 ≤ x / (rootL l ^ 2 / (2 * k)) := by positivity
        gcongr
    _ = 3 * (4 * k * b) ^ 10 * ((l : ℝ) ^ 10)⁻¹ * (l + 1) * L.farNorm l k := by
        rw [mul_pow, inv_pow]; ring
    _ ≤ 3 * (4 * k * b) ^ 10 * (2 ^ 10 * (((l : ℝ) + 1) ^ 10)⁻¹) * (l + 1) * L.farNorm l k := by
        gcongr
    _ = 3 * (8 * k * b) ^ 10 * (((l : ℝ) + 1) ^ 9)⁻¹ * L.farNorm l k := by
        rw [show (8 * k * b) = 4 * k * b * 2 by ring, mul_pow (4 * k * b)]
        field_simp
    _ ≤ _ := by gcongr

/-- **The size of the high waves from the core on**: up to any distance they fall faster than
`1/(l+1)⁹`. -/
theorem exists_value_bound_start {b : ℝ} (hb0 : 0 < b) :
    ∀ᶠ l : ℕ in atTop, ∀ x, L.core < x → x ≤ 2 * b → |L.radial l k x| ≤
      3 * (8 * k * b) ^ 10 * (((l : ℝ) + 1) ^ 9)⁻¹ * L.farNorm l k :=
  (exists_value_bound_start_le hD k hb0).mono fun _ h => h k hk le_rfl

/-- **The size of the high waves near a given distance**: they fall faster than `1/(l+1)⁹`. -/
theorem exists_value_bound {a b : ℝ} (ha : L.core < a) (hab : a ≤ b) : ∃ K, 0 ≤ K ∧
    ∀ᶠ l : ℕ in atTop, ∀ r ∈ Icc a b,
      |L.radial l k r| ≤ K * (((l : ℝ) + 1) ^ 9)⁻¹ * L.farNorm l k ∧
        |L.radialSlope l k r| ≤ K * (((l : ℝ) + 1) ^ 9)⁻¹ * L.farNorm l k := by
  have ha0 := L.core_nonneg.trans_lt ha
  have hb0 := ha0.trans_le hab
  set K := 3 * (8 * k * b) ^ 10 with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨K * (1 + 1 / a), by positivity, ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * k * b)
  filter_upwards [eventually_highWave hD hk, eventually_ge_atTop N, eventually_ge_atTop 1,
    exists_value_bound_start hD hk hb0] with l h hlN hl1 hstart r hr
  obtain ⟨g1, g2, g3, g4, g5⟩ := rootL_facts hl1
  obtain ⟨tA, tB, -⟩ := tendsto_factors ha (fun r hr => hD r (ha.trans hr)) hk l
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl1
  have hNl : (N : ℝ) ≤ l := by exact_mod_cast hlN
  have hn := L.farNorm_nonneg (k := k) l
  have hb2 : 2 * b ≤ rootL l ^ 2 / (2 * k) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hr0 := ha0.trans_le hr.1
  -- the bound for any radius up to `2b`
  have key : ∀ x, L.core < x → x ≤ 2 * b → |L.radial l k x| ≤
      K * (((l : ℝ) + 1) ^ 9)⁻¹ * L.farNorm l k := hstart
  have hX : 0 ≤ K * (((l : ℝ) + 1) ^ 9)⁻¹ * L.farNorm l k := by positivity
  have e : K * (1 + 1 / a) * (((l : ℝ) + 1) ^ 9)⁻¹ * L.farNorm l k =
      K * (((l : ℝ) + 1) ^ 9)⁻¹ * L.farNorm l k * (1 + 1 / a) := by ring
  rw [e]
  have ha' : 0 < 1 / a := by positivity
  constructor
  · refine (key r (ha.trans_le hr.1) (by linarith [hr.2])).trans (le_mul_of_one_le_right hX (by linarith))
  · obtain ⟨h1, h2⟩ := h.slope_le (ha.trans_le hr.1) (by linarith [hr.2])
    have h3 := (le_abs_self _).trans (key (2 * r) (by linarith [hr.1]) (by linarith [hr.2]))
    rw [abs_of_pos h1]
    calc L.radialSlope l k r ≤ L.radial l k (2 * r) / r := h2
      _ ≤ K * (((l : ℝ) + 1) ^ 9)⁻¹ * L.farNorm l k / a := by
          gcongr
          exact hr.1
      _ ≤ _ := by rw [mul_add, mul_one, mul_one_div]; linarith

omit hD hk in
/-- The free waves up to the distance `X`, from a bound for one series. -/
lemma freeS_bound_of {X C : ℝ} (hX : 0 < X) (hCX : ∀ l : ℕ, X ^ l / ((2 * l + 1).doubleFactorial : ℕ) ≤ C * (((l : ℝ) + 1) ^ 10)⁻¹) :
    0 ≤ (1 + X + X ^ 2) * C ∧ ∀ x, 0 < x → x ≤ X → ∀ l : ℕ,
    |freeS l x| ≤ (1 + X + X ^ 2) * C * (((l : ℝ) + 1) ^ 9)⁻¹ ∧ |freeS' l x| ≤ (1 + X + X ^ 2) * C * (((l : ℝ) + 1) ^ 9)⁻¹ := by
  have hC0 : 0 ≤ C := by
    have h1 := hCX 0
    simp only [pow_zero, zero_add, Nat.doubleFactorial, Nat.cast_one, Nat.cast_zero] at h1
    norm_num at h1
    linarith
  refine ⟨by positivity, fun x hx hxX => ?_⟩
  have hC' : ∀ l : ℕ, x ^ l / ((2 * l + 1).doubleFactorial : ℕ) ≤ C * (((l : ℝ) + 1) ^ 10)⁻¹ := fun l =>
    le_trans (by gcongr) (hCX l)
  have hXX : (1 + x + x ^ 2) * C ≤ (1 + X + X ^ 2) * C := by gcongr
  have hfin : ∀ l : ℕ, (1 + x + x ^ 2) * C * (((l : ℝ) + 1) ^ 9)⁻¹ ≤
      (1 + X + X ^ 2) * C * (((l : ℝ) + 1) ^ 9)⁻¹ := fun l =>
    mul_le_mul_of_nonneg_right hXX (by positivity)
  -- one wave
  have h1 : ∀ l : ℕ, |freeS l x| ≤ x * (x ^ l / ((2 * l + 1).doubleFactorial : ℕ)) := fun l => by
    have h := abs_sphBessel_le l hx
    rw [sphBessel, abs_div, abs_of_pos hx, div_le_iff₀ hx] at h
    linarith
  have h2 : ∀ l : ℕ, |freeS (l + 1) x| ≤ x ^ 2 * (x ^ l / ((2 * l + 1).doubleFactorial : ℕ)) := fun l => by
    refine (h1 (l + 1)).trans ?_
    have hd := doubleFactorial_odd_pos l
    rw [doubleFactorial_odd_succ, show x * (x ^ (l + 1) / ((2 * (l : ℝ) + 3) * ((2 * l + 1).doubleFactorial : ℕ))) =
      x ^ 2 * (x ^ l / ((2 * (l : ℝ) + 3) * ((2 * l + 1).doubleFactorial : ℕ))) by ring]
    gcongr
    have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    nlinarith
  have h3 : ∀ l : ℕ, (((l : ℝ) + 1) ^ 10)⁻¹ * ((l : ℝ) + 1) = (((l : ℝ) + 1) ^ 9)⁻¹ := fun l => by field_simp
  have h4 : ∀ l : ℕ, (((l : ℝ) + 1) ^ 10)⁻¹ ≤ (((l : ℝ) + 1) ^ 9)⁻¹ := fun l => by
    have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
  refine fun l => ⟨?_, ?_⟩
  · refine le_trans ?_ (hfin l)
    calc |freeS l x| ≤ x * (C * (((l : ℝ) + 1) ^ 10)⁻¹) := (h1 l).trans (by gcongr; exact hC' l)
      _ ≤ x * (C * (((l : ℝ) + 1) ^ 9)⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h4 l) hC0) hx.le
      _ ≤ (1 + x + x ^ 2) * C * (((l : ℝ) + 1) ^ 9)⁻¹ := by
          rw [← mul_assoc]; gcongr; nlinarith
  · refine le_trans ?_ (hfin l)
    rw [freeS'_eq l hx.ne']
    have hq := hC' l
    set q := x ^ l / ((2 * l + 1).doubleFactorial : ℕ)
    have hq0 : 0 ≤ q := by positivity
    calc |(l + 1) / x * freeS l x - freeS (l + 1) x|
        ≤ (l + 1) / x * |freeS l x| + |freeS (l + 1) x| := by
          refine (abs_sub _ _).trans (le_of_eq ?_)
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (l + 1) / x)]
      _ ≤ (l + 1) / x * (x * q) + x ^ 2 * q := by gcongr; exacts [h1 l, h2 l]
      _ = (l + 1) * q + x ^ 2 * q := by field_simp
      _ ≤ (l + 1) * (C * (((l : ℝ) + 1) ^ 10)⁻¹) + x ^ 2 * (C * (((l : ℝ) + 1) ^ 10)⁻¹) := by gcongr
      _ ≤ C * (((l : ℝ) + 1) ^ 9)⁻¹ + x ^ 2 * (C * (((l : ℝ) + 1) ^ 9)⁻¹) := by
          refine add_le_add (le_of_eq ?_)
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h4 l) hC0) (sq_nonneg x))
          rw [← h3 l]; ring
      _ ≤ _ := by
          have : 0 ≤ x * (C * (((l : ℝ) + 1) ^ 9)⁻¹) := by positivity
          linarith

omit hD hk in
/-- The free waves up to a given distance fall faster than `1/(l+1)⁹`, and so do their slopes. -/
lemma exists_freeS_bound {X : ℝ} (hX : 0 < X) : ∃ E, 0 ≤ E ∧ ∀ x, 0 < x → x ≤ X → ∀ l : ℕ,
    |freeS l x| ≤ E * (((l : ℝ) + 1) ^ 9)⁻¹ ∧ |freeS' l x| ≤ E * (((l : ℝ) + 1) ^ 9)⁻¹ := by
  obtain ⟨C, hC⟩ := (summable_pow_div_doubleFactorial 10 X).tendsto_atTop_zero.bddAbove_range
  exact ⟨_, freeS_bound_of (C := C) hX fun l => by
    have := hC ⟨l, rfl⟩
    simp only at this
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    linarith⟩

omit hk in
/-- **The distance of the high waves to the free ones**, at every radius from `r₁` on and for a range
of wave numbers at once: it falls as `1/σ⁷` with `σ² ≈ l`. -/
theorem exists_free_dist_range {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : k₁ ≤ k₂) {r₁ : ℝ} (hr₁ : L.core < r₁) :
    ∃ K, 0 ≤ K ∧ ∀ᶠ l : ℕ in atTop, ∀ k ∈ Icc k₁ k₂, ∀ r, r₁ ≤ r →
      |L.radial l k r - L.farSin l k * freeS l (k * r)| ≤ K * (rootL l ^ 7)⁻¹ * L.farNorm l k ∧
        |L.farCos l k * freeS l (k * r)| ≤ K * (rootL l ^ 7)⁻¹ * L.farNorm l k := by
  have hr0 := L.core_nonneg.trans_lt hr₁
  have hk₂0 : 0 < k₂ := hk₁.trans_le hk₂
  have hkr : 0 < k₂ * r₁ := by positivity
  obtain ⟨E, hE0, hE⟩ := exists_freeS_bound hkr
  set K := 3 * (8 * k₂ * r₁) ^ 10 with hK
  have hK0 : 0 ≤ K := by positivity
  set q := 1 / (k₁ * r₁) + 1 with hq
  have hq0 : 0 ≤ q := by positivity
  have hDk : 0 ≤ |D| * k₂ ^ 4 := by positivity
  refine ⟨K + E + 2 * (K * E * q) + 2304 * (|D| * k₂ ^ 4), by positivity, ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * k₂ * r₁)
  filter_upwards [eventually_highWave_le hD k₂, eventually_ge_atTop N, eventually_ge_atTop 1]
    with l hh hlN hl1 k hkI r hr
  have hk : 0 < k := hk₁.trans_le hkI.1
  have h := hh k hk hkI.2
  have hkr1 : 4 * k * r₁ ≤ 4 * k₂ * r₁ := by have := hkI.2; gcongr
  have hE := hE (k * r₁) (by positivity) (by have := hkI.2; gcongr)
  obtain ⟨g1, g2, g3, g4, g5⟩ := rootL_facts hl1
  obtain ⟨tA, tB, -⟩ := tendsto_factors hr₁ (fun r hr => hD r (hr₁.trans hr)) hk l
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl1
  have hNl : (N : ℝ) ≤ l := by exact_mod_cast hlN
  have hn := L.farNorm_nonneg (k := k) l
  have hb2 : 2 * r₁ ≤ rootL l ^ 2 / (2 * k) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  set y : ℝ := (l : ℝ) + 1 with hy
  have hy1 : 1 ≤ y := by linarith
  obtain ⟨v, hv⟩ : ∃ v, v = (2 * r₁ / (rootL l ^ 2 / (2 * k))) ^ 10 * (3 * rootL l * L.farNorm l k) :=
    ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = E * (y ^ 9)⁻¹ := ⟨_, rfl⟩
  have hε0 : 0 ≤ ε := by rw [hε]; positivity
  have h1 := h.abs_sub_free_le tA tB hn (L.farNorm_sq l) hr₁ hb2 hε0 (by rw [hε]; exact (hE l).1)
    (by rw [hε]; exact (hE l).2) hv rfl hr
  have hqk : 1 / (k * r₁) + 1 ≤ q := by have := hkI.1; rw [hq]; gcongr
  have hv2 : v ≤ K * (y ^ 9)⁻¹ * L.farNorm l k := by
    have h3 : 2 * r₁ / (rootL l ^ 2 / (2 * k)) ≤ 4 * k * r₁ * (l : ℝ)⁻¹ := by
      calc 2 * r₁ / (rootL l ^ 2 / (2 * k)) ≤ 2 * r₁ / (l / (2 * k)) := by gcongr
        _ = _ := by field_simp; ring
    have h4 := inv_pow_le hl1 10
    rw [hv]
    calc (2 * r₁ / (rootL l ^ 2 / (2 * k))) ^ 10 * (3 * rootL l * L.farNorm l k)
        ≤ (4 * k * r₁ * (l : ℝ)⁻¹) ^ 10 * (3 * y * L.farNorm l k) := by
          have : 0 ≤ 2 * r₁ / (rootL l ^ 2 / (2 * k)) := by positivity
          gcongr
      _ = 3 * (4 * k * r₁) ^ 10 * ((l : ℝ) ^ 10)⁻¹ * y * L.farNorm l k := by
          rw [mul_pow, inv_pow]; ring
      _ ≤ 3 * (4 * k * r₁) ^ 10 * (2 ^ 10 * (y ^ 10)⁻¹) * y * L.farNorm l k := by
          gcongr
      _ = 3 * (8 * k * r₁) ^ 10 * (y ^ 9)⁻¹ * L.farNorm l k := by
          rw [show (8 * k * r₁) = 4 * k * r₁ * 2 by ring, mul_pow (4 * k * r₁)]
          field_simp
      _ ≤ _ := by rw [hK]; have := hkI.2; gcongr
  -- everything in powers of `σ`
  have g7 : rootL l ^ 7 ≤ y ^ 7 := pow_le_pow_left₀ g1.le g5 7
  have p9 : (y ^ 9)⁻¹ ≤ (rootL l ^ 7)⁻¹ :=
    inv_anti₀ (by positivity) (g7.trans (pow_le_pow_right₀ hy1 (by norm_num)))
  have p8 : y * (y ^ 9)⁻¹ ≤ (rootL l ^ 7)⁻¹ := by
    have : y * (y ^ 9)⁻¹ = (y ^ 8)⁻¹ := by field_simp
    rw [this]
    exact inv_anti₀ (by positivity) (g7.trans (pow_le_pow_right₀ hy1 (by norm_num)))
  have p1 : (y ^ 9)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hy1)
  have pσ : rootL l / rootL l ^ 8 = (rootL l ^ 7)⁻¹ := by field_simp
  have hv0 : 0 ≤ v := by rw [hv]; positivity
  have hD1 := le_abs_self D
  set n := L.farNorm l k
  have total : v + n * ε + 2 * rootL l * (3 * (384 * D * k ^ 4 * n / rootL l ^ 8) +
      v * ε * (1 / (k * r₁) + 1)) ≤
      (K + E + 2 * (K * E * q) + 2304 * (|D| * k₂ ^ 4)) * (rootL l ^ 7)⁻¹ * n := by
    have t1 : v ≤ K * (rootL l ^ 7)⁻¹ * n := hv2.trans (by gcongr)
    have t2 : n * ε ≤ E * (rootL l ^ 7)⁻¹ * n := by rw [hε, mul_comm]; gcongr
    have t3 : 2 * rootL l * (3 * (384 * D * k ^ 4 * n / rootL l ^ 8)) ≤
        2304 * (|D| * k₂ ^ 4) * (rootL l ^ 7)⁻¹ * n := by
      calc 2 * rootL l * (3 * (384 * D * k ^ 4 * n / rootL l ^ 8))
          = 2304 * (D * k ^ 4) * n * (rootL l / rootL l ^ 8) := by ring
        _ ≤ 2304 * (|D| * k₂ ^ 4) * n * (rootL l / rootL l ^ 8) := by
            have := hkI.2
            gcongr
        _ = _ := by rw [pσ]; ring
    have t4 : 2 * rootL l * (v * ε * (1 / (k * r₁) + 1)) ≤ 2 * (K * E * q) * (rootL l ^ 7)⁻¹ * n := by
      calc 2 * rootL l * (v * ε * (1 / (k * r₁) + 1)) ≤ 2 * y * ((K * (y ^ 9)⁻¹ * n) * (E * 1) * q) := by
            rw [hε]
            gcongr
        _ = 2 * (K * E * q) * (y * (y ^ 9)⁻¹) * n := by ring
        _ ≤ _ := by gcongr
    linarith
  exact ⟨h1.1.trans total, h1.2.trans total⟩

/-- **The distance of the high waves to the free ones**, at every radius from `r₁` on: it falls as
`1/(l+1)³`, which leaves a convergent series after the weight `2l + 1`. -/
theorem exists_free_dist {r₁ : ℝ} (hr₁ : L.core < r₁) : ∃ K, 0 ≤ K ∧
    ∀ᶠ l : ℕ in atTop, ∀ r, r₁ ≤ r →
      |L.radial l k r - L.farSin l k * freeS l (k * r)| ≤ K * (((l : ℝ) + 1) ^ 3)⁻¹ * L.farNorm l k ∧
        |L.farCos l k * freeS l (k * r)| ≤ K * (((l : ℝ) + 1) ^ 3)⁻¹ * L.farNorm l k := by
  obtain ⟨K, hK0, hK⟩ := exists_free_dist_range hD hk le_rfl hr₁
  refine ⟨K * 8, by positivity, ?_⟩
  filter_upwards [hK, eventually_ge_atTop 1] with l hl hl1 r hr
  obtain ⟨g1, -, g3, g4, -⟩ := rootL_facts hl1
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl1
  have hn := L.farNorm_nonneg (k := k) l
  have h5 : (l : ℝ) ^ 3 ≤ rootL l ^ 7 := by
    calc (l : ℝ) ^ 3 ≤ (rootL l ^ 2) ^ 3 := pow_le_pow_left₀ hl0.le g3 3
      _ = rootL l ^ 6 := by ring
      _ ≤ _ := pow_le_pow_right₀ g4 (by norm_num)
  have h6 : K * (rootL l ^ 7)⁻¹ * L.farNorm l k ≤ K * 8 * (((l : ℝ) + 1) ^ 3)⁻¹ * L.farNorm l k := by
    have h7 : (rootL l ^ 7)⁻¹ ≤ 2 ^ 3 * (((l : ℝ) + 1) ^ 3)⁻¹ :=
      (inv_anti₀ (by positivity) h5).trans (inv_pow_le hl1 3)
    calc _ ≤ K * (2 ^ 3 * (((l : ℝ) + 1) ^ 3)⁻¹) * L.farNorm l k := by gcongr
      _ = _ := by rw [show (2 : ℝ) ^ 3 = 8 by norm_num]; ring
  obtain ⟨h1, h2⟩ := hl k ⟨le_rfl, le_rfl⟩ r hr
  exact ⟨h1.trans h6, h2.trans h6⟩

end High

end LongTail

end PhyslibColdAtoms.Scattering
