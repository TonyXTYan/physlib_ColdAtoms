/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Simulation.SplitStep

/-!
# A step that loses energy while keeping the atoms

## Overview

A real potential can remove energy from a lattice gas without removing any atoms. The work done
against the potential is its product with the change of density. Feed the density rate back through
a kernel with nonnegative quadratic form and the sign of the total work is fixed.

Here `i ψ̇ = Hψ + (g n + K ṅ)ψ`, with `ħ = 1`, density `n = |ψ|²` at each site and a real
symmetric matrix `H` for hopping and the trap. Take the mean of the two fields in a step and,
in the interaction potential, the mean of the two densities. These averages generally differ. Using the
density of the mean field instead would spoil the exact change of the quartic energy.

## Key results

* `continuity`, `number_eq` give the site currents and conservation of the number of atoms.
* `uniform_offset` proves that a uniform potential does no work on these currents.
* `energy_change`, `energy_account` give the exact loss over one or many steps.
* `energy_defect`, `energy_account_error` bound the drift in the balance for inexact solves.
* `filtered_work` writes the power as a weighted sum of squares for a filter and its transpose.
* `mode_loss`, `mode_stable`, `mode_error` give stability throughout the closed left half-plane
  and a second-order global error bound for the midpoint rule on a scalar linear test equation.

## What is assumed

The conservation laws assume an exact solution of `IsStep`. The defect bounds apply to any two
fields or any finite sequence. Existence and uniqueness of nonlinear solutions and the error
in the trajectory are left open. The scalar test equation is a separate check of the time
integrator. All arithmetic is exact.

## References

* E. Hairer, C. Lubich and G. Wanner, *Geometric Numerical Integration*, second edition,
  Springer (2006), Chapter IV.
* R. I. McLachlan, G. R. W. Quispel and N. Robidoux, *Geometric integration using discrete
  gradients*, Philosophical Transactions of the Royal Society A 357 (1999), 1021–1045.
-/

noncomputable section

namespace PhyslibColdAtoms.Simulation.DissipativeStep

open Finset

variable {ι σ : Type*}

/-- A complex field written as two real arrays. -/
structure SiteField (ι : Type*) where
  u : ι → ℝ
  v : ι → ℝ

/-- Atoms on site `i` in units of one cell. -/
def density (x : SiteField ι) (i : ι) : ℝ := x.u i ^ 2 + x.v i ^ 2

/-- Mean of one component across a step. -/
def mid (u v : ι → ℝ) (i : ι) : ℝ := (u i + v i) / 2

variable [Fintype ι]

/-- Matrix action. The source and target may have different sizes. -/
def act (H : σ → ι → ℝ) (u : ι → ℝ) (i : σ) : ℝ := ∑ j, H i j * u j

/-- Number of atoms. -/
def number (x : SiteField ι) : ℝ := ∑ i, density x i

/-- Energy of the field itself, with no energy assigned to the feedback potential. -/
def energy (H : ι → ι → ℝ) (g : ℝ) (x : SiteField ι) : ℝ :=
  (∑ i, x.u i * act H x.u i) + (∑ i, x.v i * act H x.v i) +
    ∑ i, g / 2 * density x i ^ 2

/-- Net current into a site, computed at the mean field. -/
def rate (H : ι → ι → ℝ) (x y : SiteField ι) (i : ι) : ℝ :=
  2 * (mid x.u y.u i * act H (mid x.v y.v) i - mid x.v y.v i * act H (mid x.u y.u) i)

/-- Interaction and feedback potential on each site. -/
def potential (H : ι → ι → ℝ) (K : (ι → ℝ) → ι → ℝ) (g : ℝ) (x y : SiteField ι) (i : ι) : ℝ :=
  g * mid (density x) (density y) i + K (rate H x y) i

/-- A step of length `h` from `x` to `y`. There is no division by the time or the density. -/
structure IsStep (H : ι → ι → ℝ) (K : (ι → ℝ) → ι → ℝ) (g h : ℝ)
    (x y : SiteField ι) : Prop where
  realPart (i : ι) : y.u i - x.u i =
    h * (act H (mid x.v y.v) i + potential H K g x y i * mid x.v y.v i)
  imagPart (i : ι) : y.v i - x.v i =
    -h * (act H (mid x.u y.u) i + potential H K g x y i * mid x.u y.u i)

/-- Power taken from the field by a real response `K` to a density rate `q`. -/
def work (K : (ι → ℝ) → ι → ℝ) (q : ι → ℝ) : ℝ := ∑ i, q i * K q i

variable {H : ι → ι → ℝ} {K : (ι → ℝ) → ι → ℝ} {g h : ℝ} {x y : SiteField ι}

/-- **Continuity.** The potential drops out of the change of the density at each site. -/
theorem continuity (s : IsStep H K g h x y) (i : ι) :
    density y i - density x i = h * rate H x y i := by
  calc
    _ = 2 * (mid x.u y.u i * (y.u i - x.u i) + mid x.v y.v i * (y.v i - x.v i)) := by
      unfold density mid
      ring
    _ = _ := by rw [s.realPart i, s.imagPart i, rate]; ring

private theorem flip (symm : ∀ i j, H i j = H j i) (u v : ι → ℝ) :
    (∑ i, u i * act H v i) = ∑ i, v i * act H u i := by
  simp only [act, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [symm j i]
  ring

/-- **Net current is zero.** Symmetry cancels the transfers in pairs for any two fields,
even before the equations are solved. -/
theorem sum_rate (symm : ∀ i j, H i j = H j i) (x y : SiteField ι) :
    ∑ i, rate H x y i = 0 := by
  unfold rate
  rw [← mul_sum, sum_sub_distrib, flip symm (mid x.u y.u)]
  ring

/-- A spatially constant offset does no work on these currents. The offset may depend
on the input. This compares powers at fixed fields, without assuming the fields themselves
would stay unchanged under the shift. -/
theorem uniform_offset (symm : ∀ i j, H i j = H j i) (K : (ι → ℝ) → ι → ℝ)
    (c : (ι → ℝ) → ℝ) (x y : SiteField ι) :
    work (fun q i => K q i + c q) (rate H x y) = work K (rate H x y) := by
  simp only [work, mul_add, sum_add_distrib, ← sum_mul, sum_rate symm, zero_mul, add_zero]

/-- **Conservation of atoms.** No sign conditions on the interaction or the response. -/
theorem number_eq (symm : ∀ i j, H i j = H j i) (s : IsStep H K g h x y) :
    number y = number x := by
  rw [← sub_eq_zero, number, number, ← sum_sub_distrib]
  simp_rw [continuity s]
  rw [← mul_sum, sum_rate symm, mul_zero]

private theorem change (symm : ∀ i j, H i j = H j i) (u v : ι → ℝ) :
    (∑ i, v i * act H v i) - (∑ i, u i * act H u i) =
    ∑ i, 2 * (v i - u i) * act H (mid u v) i := by
  have avg (i : ι) : act H (mid u v) i = (act H u i + act H v i) / 2 := by
    simp only [act, mid, div_eq_mul_inv, ← mul_assoc, mul_add, ← sum_mul, sum_add_distrib]
  calc
    _ = ((∑ i, v i * act H v i) - ∑ i, u i * act H u i) +
        ((∑ i, v i * act H u i) - ∑ i, u i * act H v i) := by rw [flip symm v u]; ring
    _ = _ := by
      rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [avg]
      ring

/-- Real and imaginary defects of the implicit equations, in units of the field. -/
def defect (H : ι → ι → ℝ) (K : (ι → ℝ) → ι → ℝ) (g h : ℝ) (x y : SiteField ι) : SiteField ι where
  u i := y.u i - x.u i -
    h * (act H (mid x.v y.v) i + potential H K g x y i * mid x.v y.v i)
  v i := y.v i - x.v i +
    h * (act H (mid x.u y.u) i + potential H K g x y i * mid x.u y.u i)

/-- Half the discrete gradient of the energy, evaluated on one real component. -/
def slope (H : ι → ι → ℝ) (g : ℝ) (x y : SiteField ι) (a : ι → ℝ) (i : ι) : ℝ :=
  act H a i + g * mid (density x) (density y) i * a i

/-- Sum of the absolute values of the discrete energy gradient. -/
def sensitivity (H : ι → ι → ℝ) (g : ℝ) (x y : SiteField ι) : ℝ :=
  2 * ∑ i, (|slope H g x y (mid x.u y.u) i| + |slope H g x y (mid x.v y.v) i|)

private theorem site (H : ι → ι → ℝ) (K : (ι → ℝ) → ι → ℝ) (g h : ℝ)
    (x y : SiteField ι) (i : ι) :
    2 * (y.u i - x.u i) * act H (mid x.u y.u) i +
      2 * (y.v i - x.v i) * act H (mid x.v y.v) i +
      (g / 2 * density y i ^ 2 - g / 2 * density x i ^ 2) + h * (rate H x y i * K (rate H x y) i) =
    2 * ((defect H K g h x y).u i * slope H g x y (mid x.u y.u) i +
      (defect H K g h x y).v i * slope H g x y (mid x.v y.v) i) := by
  have interaction : g / 2 * density y i ^ 2 - g / 2 * density x i ^ 2 =
      2 * (g * mid (density x) (density y) i) *
      (mid x.u y.u i * (y.u i - x.u i) + mid x.v y.v i * (y.v i - x.v i)) := by
    unfold density mid
    ring
  rw [interaction, defect]
  simp only [potential, slope]
  generalize K (rate H x y) i = w
  rw [rate]
  ring

/-- **Defect identity.** For any two fields the mismatch in the energy account is the
discrete gradient dotted with the defects. This uses the current computed from the fields
even when the implicit equations have not been solved accurately. -/
theorem energy_defect (symm : ∀ i j, H i j = H j i) (K : (ι → ℝ) → ι → ℝ)
    (g h : ℝ) (x y : SiteField ι) :
    energy H g y - energy H g x + h * work K (rate H x y) =
    2 * ∑ i, ((defect H K g h x y).u i * slope H g x y (mid x.u y.u) i +
      (defect H K g h x y).v i * slope H g x y (mid x.v y.v) i) := by
  unfold energy work
  rw [add_sub_add_comm, add_sub_add_comm, change symm x.u, change symm x.v,
    ← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib, mul_sum, ← sum_add_distrib, mul_sum]
  exact sum_congr rfl (fun i _ => site H K g h x y i)

/-- An a posteriori bound for an inexact solve. Given a uniform tolerance on the two
components of each defect, a single sum over sites converts it to an energy tolerance. -/
theorem energy_error (symm : ∀ i j, H i j = H j i) {δ : ℝ}
    (hu : ∀ i, |(defect H K g h x y).u i| ≤ δ)
    (hv : ∀ i, |(defect H K g h x y).v i| ≤ δ) :
    |energy H g y - energy H g x + h * work K (rate H x y)| ≤
    δ * sensitivity H g x y := by
  rw [energy_defect symm, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), sensitivity,
    mul_left_comm δ, mul_sum]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) (by norm_num)
  refine sum_le_sum fun i _ => (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (hu i) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (hv i) (abs_nonneg _))

/-- **Exact dissipation.** The decrease in energy equals the step length times the power.
This holds even for a nonlinear response or an attractive interaction. -/
theorem energy_change (symm : ∀ i j, H i j = H j i) (s : IsStep H K g h x y) :
    energy H g y - energy H g x = -h * work K (rate H x y) := by
  have e := energy_defect symm K g h x y
  have r (i : ι) : (defect H K g h x y).u i = 0 := sub_eq_zero.mpr (s.realPart i)
  have t (i : ι) : (defect H K g h x y).v i = 0 := by
    simp only [defect, s.imagPart i, neg_mul, neg_add_cancel]
  simp only [r, t, zero_mul, add_zero, sum_const_zero, mul_zero] at e
  linarith

/-- **No energy growth for a positive response.** There is no upper bound on the step
length in this implication. It presupposes a solution of the step. -/
theorem energy_le (symm : ∀ i j, H i j = H j i) (pos : ∀ q, 0 ≤ work K q) (hh : 0 ≤ h)
    (s : IsStep H K g h x y) : energy H g y ≤ energy H g x := by
  rw [← sub_nonpos, energy_change symm s]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hh) (pos _)

/-- **Account over an arbitrary sequence of step lengths**, including steps where the power
vanishes. -/
theorem energy_account (symm : ∀ i j, H i j = H j i)
    (a : ℕ → SiteField ι) (dt : ℕ → ℝ) (N : ℕ)
    (steps : ∀ j < N, IsStep H K g (dt j) (a j) (a (j + 1))) :
    energy H g (a N) + ∑ j ∈ range N, dt j * work K (rate H (a j) (a (j + 1))) =
    energy H g (a 0) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have last := energy_change symm (steps N (Nat.lt_succ_self _))
    rw [sum_range_succ]
    linarith [ih fun j hj => steps j (Nat.lt_succ_of_lt hj)]

/-- **Cumulative error in the energy account.** Each step may have a different length and
solve tolerance. The sum weights that tolerance by the energy sensitivity of the actual step.
This bounds the error in the balance, not the distance from an exact trajectory. -/
theorem energy_account_error (symm : ∀ i j, H i j = H j i)
    (a : ℕ → SiteField ι) (dt δ : ℕ → ℝ) (N : ℕ)
    (hu : ∀ j < N, ∀ i, |(defect H K g (dt j) (a j) (a (j + 1))).u i| ≤ δ j)
    (hv : ∀ j < N, ∀ i, |(defect H K g (dt j) (a j) (a (j + 1))).v i| ≤ δ j) :
    |energy H g (a N) - energy H g (a 0) +
      ∑ j ∈ range N, dt j * work K (rate H (a j) (a (j + 1)))| ≤
    ∑ j ∈ range N, δ j * sensitivity H g (a j) (a (j + 1)) := by
  have tel := sum_range_sub (fun j => energy H g (a j)) N
  rw [← tel, ← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  exact energy_error symm (hu j (mem_range.mp hj)) (hv j (mem_range.mp hj))

/-- A response with independent nonnegative strengths at each site dissipates energy. -/
theorem local_work (k : ι → ℝ) (hk : ∀ i, 0 ≤ k i) (q : ι → ℝ) :
    0 ≤ work (fun v i => k i * v i) q := by
  apply sum_nonneg
  intro i _
  change 0 ≤ q i * (k i * q i)
  rw [mul_left_comm, ← sq]
  exact mul_nonneg (hk i) (sq_nonneg _)

variable [Fintype σ]

/-- First project onto channels `B`, multiply by strengths `d` and apply the transpose.
The filters need not be square or orthogonal. -/
def filtered (B : σ → ι → ℝ) (d : σ → ℝ) (q : ι → ℝ) (i : ι) : ℝ :=
  ∑ k, B k i * (d k * act B q k)

/-- A nonlocal kernel `Bᵀ diag(d) B` loses power in the measured channels alone. -/
theorem filtered_work (B : σ → ι → ℝ) (d : σ → ℝ) (q : ι → ℝ) :
    work (filtered B d) q = ∑ k, d k * act B q k ^ 2 := by
  simp only [work, filtered, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  calc
    _ = (∑ i, B k i * q i) * (d k * act B q k) := by
      rw [sum_mul]
      exact sum_congr rfl fun i _ => by ring
    _ = _ := by change act B q k * _ = _; ring

/-- Positivity for filtered responses, including filters with mixed signs. -/
theorem filtered_nonneg (B : σ → ι → ℝ) (d : σ → ℝ) (hd : ∀ k, 0 ≤ d k) (q : ι → ℝ) :
    0 ≤ work (filtered B d) q := by
  rw [filtered_work]
  exact sum_nonneg fun k _ => mul_nonneg (hd k) (sq_nonneg _)

/-! ## A two-site example with genuine dissipation -/

/-- A repulsive cubic interaction, a nonconstant trap and a unit step.
One site gains two atoms, the other loses two, and the field loses eight units of energy. -/
theorem two_sites :
    ∃ (H : Bool → Bool → ℝ) (x y : SiteField Bool),
      (∀ i j, H i j = H j i) ∧ IsStep H id 4 1 x y ∧
      density y false - density x false = 2 ∧ density y true - density x true = -2 ∧
      energy H 4 y - energy H 4 x = -8 := by
  let H : Bool → Bool → ℝ := fun i j => if i = j then (if i then -3 else -7) else 1
  let x : SiteField Bool := ⟨fun i => if i then 0 else 1 / 2, fun i => if i then 3 / 2 else 0⟩
  let y : SiteField Bool := ⟨fun i => if i then 0 else 3 / 2, fun i => if i then 1 / 2 else 0⟩
  refine ⟨H, x, y, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i j; cases i <;> cases j <;> rfl
  · intro i; cases i <;> norm_num [potential, rate, act, density, mid, H, x, y, Fintype.sum_bool]
  · intro i; cases i <;> norm_num [potential, rate, act, density, mid, H, x, y, Fintype.sum_bool]
  all_goals norm_num [energy, act, density, H, x, y, Fintype.sum_bool]

/-! ## Accuracy on one damped mode

For `c' = λ c` write `z = h λ` for the change in the exponent in a step. The midpoint
equation is `c₁ - c₀ = z (c₀ + c₁)/2`. A nonpositive real part gives stability even for
very long steps, but the error can be large. -/

/-- Amplification factor of the implicit midpoint rule on a linear mode. -/
def mode (z : ℂ) : ℂ := (2 + z) / (2 - z)

variable {z : ℂ}

private theorem denominator (hz : z.re ≤ 0) : 2 ≤ ‖2 - z‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  simp [hz]

/-- On a damped or oscillating mode the implicit equation has exactly this solution. -/
theorem mode_iff (hz : z.re ≤ 0) (a b : ℂ) :
    b - a = z * (a + b) / 2 ↔ b = mode z * a := by
  have hd : 2 - z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (denominator hz))
  rw [mode, div_mul_eq_mul_div, eq_div_iff hd]
  constructor
  · intro h; linear_combination 2 * h
  · intro h; linear_combination h / 2

/-- Fraction of squared amplitude lost per step. It is zero for a pure oscillation,
and can also be very small when a damping rate is poorly resolved by the step. -/
theorem mode_loss (hz : z.re ≤ 0) :
    1 - ‖mode z‖ ^ 2 = -8 * z.re / ‖2 - z‖ ^ 2 := by
  have hd : 0 < ‖2 - z‖ := lt_of_lt_of_le (by norm_num) (denominator hz)
  rw [mode, norm_div, div_pow]
  field_simp
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_add, Complex.normSq_sub]
  simp [Complex.mul_re]
  ring

/-- **Stability in the closed left half-plane.** -/
theorem mode_stable (hz : z.re ≤ 0) : ‖mode z‖ ≤ 1 := by
  rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← sub_nonneg, mode_loss hz]
  exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos (by norm_num) hz) (sq_nonneg _)

/-- A cubic one-step error bound. The two terms come from the remainders of the
rational step and the exponential after the quadratic term. -/
theorem mode_local_error (hz : z.re ≤ 0) :
    ‖mode z - Complex.exp z‖ ≤ ‖z‖ ^ 3 * (1 / 4 + Real.exp ‖z‖ / 6) := by
  have hd : 2 - z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (denominator hz))
  let P := 1 + z + z ^ 2 / 2
  have rat : mode z - P = z ^ 3 / (2 * (2 - z)) := by
    unfold mode P
    field_simp
    ring
  have h1 : ‖mode z - P‖ ≤ ‖z‖ ^ 3 / 4 := by
    rw [rat, norm_div, norm_pow, norm_mul, Complex.norm_ofNat]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith [denominator hz])
  have h2 : ‖Complex.exp z - P‖ ≤ ‖z‖ ^ 3 / 6 * Real.exp ‖z‖ := by
    have h := (jet_exp z (le_refl _)).rest.trans (exp_rest_le (norm_nonneg _))
    rw [Complex.exp_eq_exp_ℂ]
    rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat, inv_mul_eq_div] at h
    exact h
  calc
    _ ≤ ‖mode z - P‖ + ‖Complex.exp z - P‖ := by
      simpa only [sub_sub_sub_cancel_right] using norm_sub_le (mode z - P) (Complex.exp z - P)
    _ ≤ ‖z‖ ^ 3 / 4 + ‖z‖ ^ 3 / 6 * Real.exp ‖z‖ := add_le_add h1 h2
    _ = _ := by ring

/-- **Global error for fixed total exponent** `z = λ T`. The bound is proportional to
`1/n²` for `n` equal steps and includes undamped oscillations. -/
theorem mode_error (hz : z.re ≤ 0) {n : ℕ} (hn : n ≠ 0) :
    ‖mode (z / n) ^ n - Complex.exp z‖ ≤
      ‖z‖ ^ 3 / (n : ℝ) ^ 2 * (1 / 4 + Real.exp ‖z‖ / 6) := by
  have nr : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hc : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hd : (z / n).re ≤ 0 := by
    rw [Complex.div_re]
    simp
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hz (Nat.cast_nonneg n))
      (by positivity)
  have he : ‖Complex.exp (z / n)‖ ≤ 1 := by
    have e : ‖Complex.exp (z / n)‖ ^ 2 = Real.exp (2 * (z / n).re) := by
      rw [Complex.sq_norm, ← Complex.ofReal_inj, ← Complex.mul_conj, ← Complex.exp_conj,
        ← Complex.exp_add, Complex.add_conj, Complex.ofReal_exp]
    rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, one_pow, e, Real.exp_le_one_iff]
    linarith
  have hb := (norm_pow_sub_pow_le (mode_stable hd) he n).trans
    (mul_le_mul_of_nonneg_left (mode_local_error hd) (Nat.cast_nonneg _))
  rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hc, norm_div, Complex.norm_natCast] at hb
  refine hb.trans ?_
  rw [← mul_assoc, show (n : ℝ) * (‖z‖ / n) ^ 3 = ‖z‖ ^ 3 / n ^ 2 by
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    field_simp]
  gcongr
  exact div_le_self (norm_nonneg _) nr

end PhyslibColdAtoms.Simulation.DissipativeStep

end
