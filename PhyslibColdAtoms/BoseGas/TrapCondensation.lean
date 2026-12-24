/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.BoseGas.Occupation
import PhyslibColdAtoms.BoseGas.ZetaSum
import PhyslibColdAtoms.Trap.Counting
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Bose-Einstein condensation of an ideal gas in a harmonic trap

## Overview

`N` bosons without interactions share the levels of a harmonic trap in `d ≥ 2` dimensions. With
`xᵢ = ħωᵢ/kT` the level `n : Fin d → ℕ` lies `∑ xᵢ nᵢ` above the lowest one, in units of `kT`, and
holds `z e^{-∑ xᵢ nᵢ} / (1 - z e^{-∑ xᵢ nᵢ})` atoms on average. The fugacity `z = e^{(μ - E₀)/kT}`
is measured from the lowest level and is fixed by the number of atoms.

The usual treatment replaces the sum over levels by an integral over a smooth density of states.
That step is **not** assumed here: the sum itself is shown to have the textbook limit.

## Key results

* `hasSum_excited` : the atoms outside the lowest level number
  `∑ₖ zᵏ (∏ᵢ 1/(1 - e^{-k xᵢ}) - 1)`, a finite number even at `z = 1`.
* `excited_le_saturated` : the excited levels saturate.
* `existsUnique_fugacity` : each `N > 0` fixes one fugacity `0 < z < 1`.
* `tendsto_excited` : `(∏ᵢ xᵢ) · (atoms in excited levels) → ζ(d)` as the level spacing becomes small
  compared with `kT` and `z → 1`.
* `tendsto_condensed` : with `N ∏ᵢ xᵢ → ν`, the lowest level holds `max 0 (ν - ζ(d))` in the same
  units.
-/

namespace PhyslibColdAtoms

open Filter Topology Finset
open Real (exp)
open scoped Nat

variable {d : ℕ}

/-! ## A. Boltzmann sums over the trap levels -/

/-- The sum of `e^{-∑ xᵢ nᵢ}` over all levels is a product of geometric series. -/
theorem hasSum_boltzmann {x : Fin d → ℝ} (hx : ∀ i, 0 < x i) :
    HasSum (fun n : Fin d → ℕ => exp (-excitation x n)) (∏ i, (1 - exp (-x i))⁻¹) := by
  induction d with
  | zero =>
    simp [excitation]
  | succ d ih =>
    have ht := ih (x := Fin.tail x) fun i => hx _
    have h0 : HasSum (fun a : ℕ => exp (-(x 0 * a))) (1 - exp (-x 0))⁻¹ := by
      have h := hasSum_geometric_of_lt_one (Real.exp_pos (-x 0)).le
        (Real.exp_lt_one_iff.2 (by linarith [hx 0]))
      refine hasSum_of_eq h ?_
      intro a; rw [← Real.exp_nat_mul]; ring_nf
    have hm := h0.mul ht (h0.summable.mul_of_nonneg ht.summable
      (fun _ => (Real.exp_pos _).le) fun _ => (Real.exp_pos _).le)
    rw [Fin.prod_univ_succ]
    rw [← (Fin.consEquiv fun _ => ℕ).hasSum_iff]
    refine hasSum_of_eq hm ?_
    rintro ⟨a, n⟩
    simp only [Function.comp, Fin.consEquiv, Equiv.coe_fn_mk]
    rw [← Real.exp_add, excitation_cons, Fin.cons_zero, Fin.tail_cons]
    ring_nf

/-- `∏ᵢ 1/(1 - e^{-k xᵢ})`, the sum of `e^{-k ∑ xᵢ nᵢ}` over all levels. -/
noncomputable def boltz (x : Fin d → ℝ) (k : ℝ) : ℝ := ∏ i, (1 - exp (-(k * x i)))⁻¹

theorem hasSum_boltz {x : Fin d → ℝ} (hx : ∀ i, 0 < x i) {k : ℝ} (hk : 0 < k) :
    HasSum (fun n : Fin d → ℕ => exp (-(k * excitation x n))) (boltz x k) := by
  have h := hasSum_boltzmann (x := fun i => k * x i) fun i => mul_pos hk (hx i)
  refine hasSum_of_eq h ?_
  intro n; simp only [excitation, mul_sum]; congr 2; exact sum_congr rfl fun i _ => by ring

theorem hasSum_boltz_excited {x : Fin d → ℝ} (hx : ∀ i, 0 < x i) {k : ℝ} (hk : 0 < k) :
    HasSum (fun n : Fin d → ℕ => if n = 0 then 0 else exp (-(k * excitation x n)))
      (boltz x k - 1) := by
  have h := (hasSum_boltz hx hk).sub (hasSum_ite_eq (0 : Fin d → ℕ) (1 : ℝ))
  refine hasSum_of_eq h ?_
  intro n
  by_cases hn : n = 0
  · simp [hn]
  · simp [hn]

theorem one_le_boltz {x : Fin d → ℝ} (hx : ∀ i, 0 < x i) {k : ℝ} (hk : 0 < k) :
    0 ≤ boltz x k - 1 :=
  (hasSum_boltz_excited hx hk).nonneg fun n => by split_ifs <;> positivity

/-- The constant `d · d! · e` in the bound below. -/
noncomputable def boundConst (d : ℕ) : ℝ := d * (d ! * exp 1)

/-- **The excited levels are summable in `k`**: the sum over them is at most `d · d! · e / (kc)ᵈ`,
where `c` is a lower bound on the `xᵢ`. -/
theorem boltz_sub_one_le {x : Fin d → ℝ} {c k : ℝ} (hc : 0 < c) (hcx : ∀ i, c ≤ x i) (hk : 0 < k) :
    boltz x k - 1 ≤ boundConst d / (k * c) ^ d := by
  set y := k * c with hy
  have hy0 : 0 < y := mul_pos hk hc
  have hq : exp (-y) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hq0 := Real.exp_pos (-y)
  have h1q : 0 < 1 - exp (-y) := sub_pos.2 hq
  have hee : exp y * exp (-y) = 1 := by rw [← Real.exp_add]; simp
  have hprod : boltz x k ≤ ((1 - exp (-y))⁻¹) ^ d := by
    have h : boltz x k ≤ ∏ _i : Fin d, (1 - exp (-y))⁻¹ := by
      refine Finset.prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_
      · have : 0 < k * x i := mul_pos hk (hc.trans_le (hcx i))
        exact inv_nonneg.2 (sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith)))
      · have : y ≤ k * x i := mul_le_mul_of_nonneg_left (hcx i) hk.le
        exact inv_anti₀ h1q (sub_le_sub_left (Real.exp_le_exp.2 (by linarith)) 1)
    simpa using h
  have hbern : 1 - d * exp (-y) ≤ (1 - exp (-y)) ^ d := by
    have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -exp (-y) by linarith) d
    calc 1 - d * exp (-y) = 1 + d * -exp (-y) := by ring
      _ ≤ (1 + -exp (-y)) ^ d := h
      _ = _ := by ring
  have hinv : (1 - exp (-y))⁻¹ ≤ (1 + y) / y := by
    rw [inv_le_comm₀ h1q (by positivity), inv_div, div_le_iff₀ (by positivity)]
    nlinarith [Real.add_one_le_exp y]
  have hfac : exp (-y) * (1 + y) ^ d ≤ d ! * exp 1 := by
    have h := Real.pow_div_factorial_le_exp (1 + y) (by positivity) d
    rw [div_le_iff₀ (Nat.cast_pos.2 d.factorial_pos : (0 : ℝ) < d !), Real.exp_add] at h
    calc exp (-y) * (1 + y) ^ d ≤ exp (-y) * (exp 1 * exp y * d !) :=
          mul_le_mul_of_nonneg_left h hq0.le
      _ = (exp y * exp (-y)) * (d ! * exp 1) := by ring
      _ = _ := by rw [hee, one_mul]
  calc boltz x k - 1 ≤ ((1 - exp (-y))⁻¹) ^ d - 1 := sub_le_sub_right hprod 1
    _ = (1 - (1 - exp (-y)) ^ d) * ((1 - exp (-y))⁻¹) ^ d := by
        rw [sub_mul, ← mul_pow, mul_inv_cancel₀ h1q.ne']; simp
    _ ≤ (d * exp (-y)) * ((1 + y) / y) ^ d := by
        refine mul_le_mul (by linarith) (pow_le_pow_left₀ (inv_nonneg.2 h1q.le) hinv d)
          (pow_nonneg (inv_nonneg.2 h1q.le) d) (by positivity)
    _ = d * (exp (-y) * (1 + y) ^ d) / y ^ d := by rw [div_pow]; ring
    _ ≤ _ := by
        rw [boundConst]
        gcongr

/-! ## B. The atoms outside the lowest level -/

/-- Mean number of atoms in level `n` at fugacity `z`, measured from the lowest level. -/
noncomputable def occupation (x : Fin d → ℝ) (z : ℝ) (n : Fin d → ℕ) : ℝ :=
  z * exp (-excitation x n) / (1 - z * exp (-excitation x n))

/-- This is the Bose occupation with `(E - μ)/kT = ∑ xᵢ nᵢ - log z`. -/
theorem occupation_eq_bose (x : Fin d → ℝ) {z : ℝ} (hz : 0 < z) (n : Fin d → ℕ) :
    occupation x z n = bose (excitation x n - Real.log z) := by
  have h : exp (-(excitation x n - Real.log z)) = z * exp (-excitation x n) := by
    rw [show -(excitation x n - Real.log z) = Real.log z + -excitation x n by ring, Real.exp_add,
      Real.exp_log hz]
  rw [bose_eq, h, occupation]

@[simp] theorem occupation_zero (x : Fin d → ℝ) (z : ℝ) : occupation x z 0 = z / (1 - z) := by
  simp [occupation]

/-- Mean number of atoms outside the lowest level. -/
noncomputable def excited (x : Fin d → ℝ) (z : ℝ) : ℝ :=
  ∑' n : Fin d → ℕ, if n = 0 then 0 else occupation x z n

/-- The same number as a series in the fugacity. -/
noncomputable def series (x : Fin d → ℝ) (z : ℝ) : ℝ :=
  ∑' k : ℕ, z ^ (k + 1) * (boltz x (k + 1) - 1)

theorem exists_lower_bound {x : Fin d → ℝ} (hx : ∀ i, 0 < x i) : ∃ c, 0 < c ∧ ∀ i, c ≤ x i := by
  rcases isEmpty_or_nonempty (Fin d) with h | h
  · exact ⟨1, one_pos, fun i => (h.false i).elim⟩
  · obtain ⟨j, hj⟩ := Finite.exists_min x
    exact ⟨x j, hx j, hj⟩

private theorem term_le {x : Fin d → ℝ} {c z : ℝ} (hc : 0 < c) (hcx : ∀ i, c ≤ x i) (hz : 0 ≤ z)
    (hz1 : z ≤ 1) (k : ℕ) :
    ‖z ^ (k + 1) * (boltz x (k + 1) - 1)‖ ≤ boundConst d / c ^ d * (1 / ((k : ℝ) + 1) ^ d) := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  have h0 := one_le_boltz (fun i => hc.trans_le (hcx i)) hk
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hz _) h0)]
  calc z ^ (k + 1) * (boltz x (k + 1) - 1) ≤ 1 * (boltz x (k + 1) - 1) :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ hz hz1) h0
    _ ≤ boundConst d / ((k + 1) * c) ^ d := by
        rw [one_mul]; exact boltz_sub_one_le hc hcx hk
    _ = _ := by rw [mul_pow]; field_simp

theorem summable_series (hd : 2 ≤ d) {x : Fin d → ℝ} (hx : ∀ i, 0 < x i) {z : ℝ} (hz : 0 ≤ z)
    (hz1 : z ≤ 1) : Summable fun k : ℕ => z ^ (k + 1) * (boltz x (k + 1) - 1) := by
  obtain ⟨c, hc, hcx⟩ := exists_lower_bound hx
  exact Summable.of_norm_bounded ((summable_zeta hd).mul_left _) (term_le hc hcx hz hz1)

/-- **Atoms outside the lowest level**, for any fugacity up to and including `z = 1`:
`∑ₖ zᵏ (∏ᵢ 1/(1 - e^{-k xᵢ}) - 1)` with `k ≥ 1`. -/
theorem hasSum_excited (hd : 2 ≤ d) {x : Fin d → ℝ} (hx : ∀ i, 0 < x i) {z : ℝ} (hz : 0 ≤ z)
    (hz1 : z ≤ 1) :
    HasSum (fun n : Fin d → ℕ => if n = 0 then 0 else occupation x z n) (series x z) := by
  let f : ℕ × (Fin d → ℕ) → ℝ := fun p =>
    if p.2 = 0 then 0 else (z * exp (-excitation x p.2)) ^ (p.1 + 1)
  have hf0 : 0 ≤ f := fun p => by
    simp only [f, Pi.zero_apply]; split_ifs <;> positivity
  have hrow : ∀ k : ℕ, HasSum (fun n => f (k, n)) (z ^ (k + 1) * (boltz x (k + 1) - 1)) := by
    intro k
    have h := (hasSum_boltz_excited hx (show (0 : ℝ) < (k : ℝ) + 1 by positivity)).mul_left
      (z ^ (k + 1))
    refine hasSum_of_eq h ?_
    intro n
    simp only [f]
    split_ifs
    · simp
    · rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
  have hs : Summable f := (summable_prod_of_nonneg hf0).2
    ⟨fun k => (hrow k).summable, by simpa only [(hrow _).tsum_eq] using summable_series hd hx hz hz1⟩
  have htot : HasSum f (series x z) := by
    have h := hs.hasSum.prod_fiberwise hrow
    rw [series, h.tsum_eq]; exact hs.hasSum
  have hsw : HasSum (fun p : (Fin d → ℕ) × ℕ => f p.swap) (series x z) :=
    (Equiv.prodComm _ _).hasSum_iff.2 htot
  refine hsw.prod_fiberwise fun n => ?_
  simp only [f, Prod.swap]
  split_ifs with hn
  · exact hasSum_zero
  · have h1 : exp (-excitation x n) < 1 := Real.exp_lt_one_iff.2 (by linarith [excitation_pos hx hn])
    have h2 : 0 ≤ z * exp (-excitation x n) := by positivity
    have h3 : z * exp (-excitation x n) < 1 :=
      (mul_le_of_le_one_left (Real.exp_pos _).le hz1).trans_lt h1
    have h := (hasSum_geometric_of_lt_one h2 h3).mul_left (z * exp (-excitation x n))
    refine hasSum_of_eq h fun k => ?_
    ring

theorem excited_eq_series (hd : 2 ≤ d) {x : Fin d → ℝ} (hx : ∀ i, 0 < x i) {z : ℝ} (hz : 0 ≤ z)
    (hz1 : z ≤ 1) : excited x z = series x z := (hasSum_excited hd hx hz hz1).tsum_eq

theorem excited_mono (hd : 2 ≤ d) {x : Fin d → ℝ} (hx : ∀ i, 0 < x i) {z w : ℝ} (hz : 0 ≤ z)
    (hzw : z ≤ w) (hw : w ≤ 1) : excited x z ≤ excited x w := by
  rw [excited_eq_series hd hx hz (hzw.trans hw), excited_eq_series hd hx (hz.trans hzw) hw]
  refine (summable_series hd hx hz (hzw.trans hw)).tsum_le_tsum (fun k => ?_)
    (summable_series hd hx (hz.trans hzw) hw)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz hzw _) (one_le_boltz hx (by positivity))

theorem excited_nonneg (hd : 2 ≤ d) {x : Fin d → ℝ} (hx : ∀ i, 0 < x i) {z : ℝ} (hz : 0 ≤ z)
    (hz1 : z ≤ 1) : 0 ≤ excited x z := by
  rw [excited_eq_series hd hx hz hz1]
  exact tsum_nonneg fun k => mul_nonneg (pow_nonneg hz _) (one_le_boltz hx (by positivity))

/-- **Saturation.** However many atoms there are, the excited levels hold at most `excited x 1`,
which depends on the trap and the temperature only. The rest sit in the lowest level. -/
theorem excited_le_saturated (hd : 2 ≤ d) {x : Fin d → ℝ} (hx : ∀ i, 0 < x i) {z : ℝ} (hz : 0 ≤ z)
    (hz1 : z ≤ 1) : excited x z ≤ excited x 1 := excited_mono hd hx hz hz1 le_rfl

/-! ## C. The number of atoms fixes the fugacity -/

/-- Mean total number of atoms at fugacity `z`. -/
noncomputable def total (x : Fin d → ℝ) (z : ℝ) : ℝ := z / (1 - z) + excited x z

/-- The total is the sum of the Bose occupations of all levels. -/
theorem hasSum_total (hd : 2 ≤ d) {x : Fin d → ℝ} (hx : ∀ i, 0 < x i) {z : ℝ} (hz : 0 ≤ z)
    (hz1 : z < 1) : HasSum (occupation x z) (total x z) := by
  have h := (hasSum_ite_eq (0 : Fin d → ℕ) (z / (1 - z))).add (hasSum_excited hd hx hz hz1.le)
  rw [← excited_eq_series hd hx hz hz1.le] at h
  refine hasSum_of_eq h fun n => ?_
  by_cases hn : n = 0
  · simp [hn]
  · simp [hn]

theorem ground_lt_ground {z w : ℝ} (hzw : z < w) (hw : w < 1) : z / (1 - z) < w / (1 - w) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith

theorem total_strictMonoOn (hd : 2 ≤ d) {x : Fin d → ℝ} (hx : ∀ i, 0 < x i) :
    StrictMonoOn (total x) (Set.Ico 0 1) := fun _ hz _ hw hzw =>
  add_lt_add_of_lt_of_le (ground_lt_ground hzw hw.2) (excited_mono hd hx hz.1 hzw.le hw.2.le)

theorem continuousOn_excited (hd : 2 ≤ d) {x : Fin d → ℝ} (hx : ∀ i, 0 < x i) :
    ContinuousOn (excited x) (Set.Icc 0 1) := by
  obtain ⟨c, hc, hcx⟩ := exists_lower_bound hx
  have h : ContinuousOn (series x) (Set.Icc 0 1) :=
    continuousOn_tsum (fun k => by fun_prop) ((summable_zeta hd).mul_left (boundConst d / c ^ d))
      fun k z hz => term_le hc hcx hz.1 hz.2 k
  exact h.congr fun z hz => excited_eq_series hd hx hz.1 hz.2

/-- **One fugacity for each number of atoms.** -/
theorem existsUnique_fugacity (hd : 2 ≤ d) {x : Fin d → ℝ} (hx : ∀ i, 0 < x i) {N : ℝ}
    (hN : 0 < N) : ∃! z, (0 < z ∧ z < 1) ∧ total x z = N := by
  set a := N / (1 + N) with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a < 1 := by rw [ha, div_lt_one (by positivity)]; linarith
  have hga : a / (1 - a) = N := by rw [ha]; field_simp; ring
  have hc : ContinuousOn (total x) (Set.Icc 0 a) := by
    refine ContinuousOn.add ?_
      ((continuousOn_excited hd hx).mono (Set.Icc_subset_Icc_right ha1.le))
    have h1 : ContinuousOn (fun z : ℝ => 1 - z) (Set.Icc 0 a) := by fun_prop
    exact continuousOn_id.div h1 fun z hz => (show (0 : ℝ) < 1 - z by linarith [hz.2]).ne'
  have h0 : total x 0 = 0 := by
    rw [total, excited_eq_series hd hx le_rfl zero_le_one, series]; simp
  have hN' : N ∈ Set.Icc (total x 0) (total x a) := by
    refine ⟨by rw [h0]; exact hN.le, ?_⟩
    rw [total, hga]; linarith [excited_nonneg hd hx ha0.le ha1.le]
  obtain ⟨z, hz, hzN⟩ := intermediate_value_Icc ha0.le hc hN'
  have hz0 : 0 < z := by
    rcases hz.1.eq_or_lt with h | h
    · rw [← h, h0] at hzN; exact absurd hzN hN.ne
    · exact h
  refine ⟨z, ⟨⟨hz0, hz.2.trans_lt ha1⟩, hzN⟩, ?_⟩
  rintro w ⟨⟨hw0, hw1⟩, hwN⟩
  exact (total_strictMonoOn hd hx).injOn ⟨hw0.le, hw1⟩ ⟨hz0.le, hz.2.trans_lt ha1⟩
    (hwN.trans hzN.symm)

open Classical in
/-- The fugacity of `N` atoms in thermal equilibrium: the solution of `total x z = N` in `(0, 1)`,
and `0` if there is none. -/
noncomputable def fugacity (x : Fin d → ℝ) (N : ℝ) : ℝ :=
  if h : ∃ z, (0 < z ∧ z < 1) ∧ total x z = N then h.choose else 0

theorem fugacity_spec (hd : 2 ≤ d) {x : Fin d → ℝ} (hx : ∀ i, 0 < x i) {N : ℝ} (hN : 0 < N) :
    (0 < fugacity x N ∧ fugacity x N < 1) ∧ total x (fugacity x N) = N := by
  have h := (existsUnique_fugacity hd hx hN).exists
  rw [fugacity, dite_eq_left h]
  exact h.choose_spec

/-! ## D. Many atoms, close levels -/

/-- One term of the series: `s / (1 - e^{-ksw}) → 1/(kw)` as `s → 0`. -/
private theorem tendsto_factor {k w : ℝ} (hk : 0 < k) (hw : 0 < w) :
    Tendsto (fun s : ℝ => s * (1 - exp (-(k * (s * w))))⁻¹) (𝓝[>] 0) (𝓝 (1 / (k * w))) := by
  have hkw : 0 < k * w := mul_pos hk hw
  have hd : HasDerivAt (fun s : ℝ => 1 - exp (-(k * (s * w)))) (k * w) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => -(k * (s * w))) (-(k * w)) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).mul_const w).const_mul k |>.fun_neg
      simpa using this
    have h2 := h1.exp.const_sub 1
    simpa using h2
  have h := hd.tendsto_slope_zero_right
  have h' := h.inv₀ hkw.ne'
  rw [one_div]
  refine h'.congr fun s => ?_
  simp [mul_comm]

theorem tendsto_boltz {w : Fin d → ℝ} (hw : ∀ i, 0 < w i) (hd : d ≠ 0) {k : ℝ} (hk : 0 < k) :
    Tendsto (fun s : ℝ => s ^ d * (boltz (fun i => s * w i) k - 1)) (𝓝[>] 0)
      (𝓝 (1 / (∏ i, w i) * (1 / k ^ d))) := by
  have h1 : Tendsto (fun s : ℝ => ∏ i : Fin d, s * (1 - exp (-(k * (s * w i))))⁻¹) (𝓝[>] 0)
      (𝓝 (∏ i, 1 / (k * w i))) := tendsto_finsetProd _ fun i _ => tendsto_factor hk (hw i)
  have h2 : Tendsto (fun s : ℝ => s ^ d) (𝓝[>] 0) (𝓝 0) := by
    have : ContinuousAt (fun s : ℝ => s ^ d) 0 := by fun_prop
    simpa [hd] using this.tendsto.mono_left nhdsWithin_le_nhds
  have h := h1.sub h2
  have e : ∏ i, 1 / (k * w i) - 0 = 1 / (∏ i, w i) * (1 / k ^ d) := by
    simp only [one_div, mul_inv, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
      prod_inv_distrib, sub_zero, inv_pow]
    ring
  rw [e] at h
  refine h.congr fun s => ?_
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, boltz]
  ring

variable {ι : Type*} {l : Filter ι}

/-- **The excited levels hold `ζ(d) / ∏ᵢ xᵢ` atoms at saturation**, once the level spacings
`xᵢ = s wᵢ` are small compared with `kT`. For `d = 3` this is `N_ex = ζ(3) (kT/ħω̄)³`. The sum over
levels is not replaced by an integral anywhere. -/
theorem tendsto_excited (hd : 2 ≤ d) {w : Fin d → ℝ} (hw : ∀ i, 0 < w i) {s z : ι → ℝ}
    (hs : Tendsto s l (𝓝[>] 0)) (hz : ∀ᶠ i in l, 0 ≤ z i ∧ z i ≤ 1) (hz1 : Tendsto z l (𝓝 1)) :
    Tendsto (fun i => s i ^ d * excited (fun j => s i * w j) (z i)) l
      (𝓝 (zetaSum d / ∏ j, w j)) := by
  obtain ⟨c, hc, hcw⟩ := exists_lower_bound hw
  have hs0 : ∀ᶠ i in l, 0 < s i := hs.eventually self_mem_nhdsWithin
  have key : Tendsto (fun i => ∑' k : ℕ, z i ^ (k + 1) *
      (s i ^ d * (boltz (fun j => s i * w j) (k + 1) - 1))) l
      (𝓝 (∑' k : ℕ, 1 / (∏ j, w j) * (1 / ((k : ℝ) + 1) ^ d))) := by
    refine tendsto_tsum_of_dominated_convergence
      ((summable_zeta hd).mul_left (boundConst d / c ^ d)) (fun k => ?_) ?_
    · have h1 := (tendsto_boltz hw (by omega) (show (0 : ℝ) < (k : ℝ) + 1 by positivity)).comp hs
      have h2 := (hz1.pow (k + 1)).mul h1
      simpa using h2
    · filter_upwards [hs0, hz] with i hi hzi k
      have h := term_le (mul_pos hi hc) (fun j => mul_le_mul_of_nonneg_left (hcw j) hi.le)
        hzi.1 hzi.2 k
      have hsd : 0 < s i ^ d := pow_pos hi d
      calc ‖z i ^ (k + 1) * (s i ^ d * (boltz (fun j => s i * w j) (k + 1) - 1))‖
          = s i ^ d * ‖z i ^ (k + 1) * (boltz (fun j => s i * w j) (k + 1) - 1)‖ := by
            rw [show z i ^ (k + 1) * (s i ^ d * (boltz (fun j => s i * w j) (k + 1) - 1)) =
              s i ^ d * (z i ^ (k + 1) * (boltz (fun j => s i * w j) (k + 1) - 1)) by ring,
              norm_mul, Real.norm_of_nonneg hsd.le]
        _ ≤ s i ^ d * (boundConst d / (s i * c) ^ d * (1 / ((k : ℝ) + 1) ^ d)) :=
            mul_le_mul_of_nonneg_left h hsd.le
        _ = _ := by rw [mul_pow]; field_simp
  rw [tsum_mul_left, ← zetaSum, one_div_mul_eq_div] at key
  refine key.congr' ?_
  filter_upwards [hs0, hz] with i hi hzi
  rw [excited_eq_series hd (fun j => mul_pos hi (hw j)) hzi.1 hzi.2, series, ← tsum_mul_left]
  exact tsum_congr fun k => by ring

/-- **Bose-Einstein condensation.** Let the level spacings `xᵢ = s wᵢ` go to zero while
`N sᵈ → ν`. Then the lowest level holds `max 0 (ν - ζ(d)/∏ wᵢ)` atoms in units of `s⁻ᵈ`: nothing of
order `N` below the critical number, and every atom beyond it. -/
theorem tendsto_condensed (hd : 2 ≤ d) {w : Fin d → ℝ} (hw : ∀ i, 0 < w i) {s z N : ι → ℝ} {ν : ℝ}
    (hs : Tendsto s l (𝓝[>] 0)) (hz : ∀ᶠ i in l, 0 < z i ∧ z i < 1)
    (hN : ∀ᶠ i in l, total (fun j => s i * w j) (z i) = N i)
    (hν : Tendsto (fun i => N i * s i ^ d) l (𝓝 ν)) :
    Tendsto (fun i => s i ^ d * (z i / (1 - z i))) l
      (𝓝 (max 0 (ν - zetaSum d / ∏ j, w j))) := by
  set A := zetaSum d / ∏ j, w j with hA
  have hs0 : ∀ᶠ i in l, 0 < s i := hs.eventually self_mem_nhdsWithin
  have hsd : Tendsto (fun i => s i ^ d) l (𝓝 0) := by
    have h := ((tendsto_nhdsWithin_iff.1 hs).1).pow d
    simpa [show d ≠ 0 by omega] using h
  have hsplit : ∀ᶠ i in l, s i ^ d * (z i / (1 - z i)) =
      N i * s i ^ d - s i ^ d * excited (fun j => s i * w j) (z i) := by
    filter_upwards [hN] with i hi
    rw [← hi, total]; ring
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · rcases lt_max_iff.1 ha with ha | ha
    · filter_upwards [hs0, hz] with i hi hzi
      have h1 : 0 < 1 - z i := by linarith [hzi.2]
      have h2 := hzi.1
      exact ha.trans_le (by positivity)
    · have h1 := tendsto_excited hd hw hs (z := fun _ => 1)
        (Eventually.of_forall fun _ => ⟨zero_le_one, le_rfl⟩) tendsto_const_nhds
      filter_upwards [(hν.sub h1).eventually_const_lt ha, hs0, hz, hsplit] with i h hi hzi he
      rw [he]
      refine h.trans_le (sub_le_sub_left ?_ _)
      exact mul_le_mul_of_nonneg_left
        (excited_le_saturated hd (fun j => mul_pos hi (hw j)) hzi.1.le hzi.2.le) (by positivity)
  · obtain ⟨hb0, hbA⟩ := max_lt_iff.1 hb
    have hy1 : Tendsto (fun i => 1 - s i ^ d * (2 / b)) l (𝓝 1) := by
      simpa using (hsd.mul_const (2 / b)).const_sub 1
    have hy : ∀ᶠ i in l, 0 ≤ 1 - s i ^ d * (2 / b) ∧ 1 - s i ^ d * (2 / b) ≤ 1 := by
      filter_upwards [hy1.eventually_const_lt one_pos, hs0] with i h1 h2
      have : 0 ≤ s i ^ d * (2 / b) := by positivity
      exact ⟨h1.le, by linarith⟩
    have h1 := tendsto_excited hd hw hs hy hy1
    filter_upwards [(hν.sub h1).eventually_lt_const hbA, hs0, hz, hsplit, hy] with i h hi hzi he hyi
    rcases le_or_gt (s i ^ d * (z i / (1 - z i))) (b / 2) with hc | hc
    · linarith
    · rw [he]
      refine lt_of_le_of_lt (sub_le_sub_left ?_ _) h
      refine mul_le_mul_of_nonneg_left
        (excited_mono hd (fun j => mul_pos hi (hw j)) hyi.1 ?_ hzi.2.le) (by positivity)
      have hz' : 0 < 1 - z i := by linarith [hzi.2]
      have hp : 0 < s i ^ d := by positivity
      have h3 : b / 2 * (1 - z i) < s i ^ d * z i := by
        have := mul_lt_mul_of_pos_right hc hz'
        have e : s i ^ d * (z i / (1 - z i)) * (1 - z i) = s i ^ d * z i := by field_simp
        linarith
      have h4 : s i ^ d * z i < s i ^ d := by nlinarith [hzi.2]
      have h5 : 1 - z i < s i ^ d * (2 / b) := by
        rw [← mul_div_assoc, lt_div_iff₀ hb0]; nlinarith
      linarith

/-- The same as a fraction of all atoms: `max 0 (1 - ζ(d) / (ν ∏ wᵢ))`. -/
theorem tendsto_condensed_fraction (hd : 2 ≤ d) {w : Fin d → ℝ} (hw : ∀ i, 0 < w i)
    {s z N : ι → ℝ} {ν : ℝ} (hν0 : 0 < ν) (hs : Tendsto s l (𝓝[>] 0))
    (hz : ∀ᶠ i in l, 0 < z i ∧ z i < 1) (hN : ∀ᶠ i in l, total (fun j => s i * w j) (z i) = N i)
    (hν : Tendsto (fun i => N i * s i ^ d) l (𝓝 ν)) :
    Tendsto (fun i => z i / (1 - z i) / N i) l
      (𝓝 (max 0 (1 - zetaSum d / (ν * ∏ j, w j)))) := by
  have h := (tendsto_condensed hd hw hs hz hN hν).div hν hν0.ne'
  have e : max 0 (ν - zetaSum d / ∏ j, w j) / ν = max 0 (1 - zetaSum d / (ν * ∏ j, w j)) := by
    rw [← max_div_div_right hν0.le, zero_div, sub_div, div_self hν0.ne', div_div,
      mul_comm ν]
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [hs.eventually self_mem_nhdsWithin] with i (hi : 0 < s i)
  have hp : s i ^ d ≠ 0 := (pow_pos hi d).ne'
  simp only [Pi.div_apply]
  rw [mul_comm (N i), mul_div_mul_left _ _ hp]

end PhyslibColdAtoms
