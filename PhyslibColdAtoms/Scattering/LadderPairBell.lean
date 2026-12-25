/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.LadderCounts
import PhyslibColdAtoms.Scattering.DerivedBell

/-!
# The counts of a pair on its ladders, and `S`

## Overview

Counts that change little change `S` little. So the bound for the amplitudes in `LadderCounts` becomes one for `S`.

## Key results

* `abs_countCHSH_sub_le` : `S` changes by at most `32 η` when each count changes by at most the part `η` of all counts.
* `eventually_ladder_counts` : **the counts on the ladders and those of the two states differ by at most the part `x(2 + x)`** of all pairs, for `x = 544 K X`.

## Hypotheses

Those of `LadderCounts`. The detectors count atoms in the two states only.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate

/-! ## A. Close counts have close values of `S` -/

/-- The correlation from counts. -/
lemma abs_corr_div_sub_le {N N' : Fin 2 → Fin 2 → ℝ} (h0 : ∀ i j, 0 ≤ N i j) {η T : ℝ} (hT : 0 < T) (eT : N' 0 0 + N' 0 1 + N' 1 0 + N' 1 1 = T) (h : ∀ i j, |N i j - N' i j| ≤ η * T) :
    |corr N / (N 0 0 + N 0 1 + N 1 0 + N 1 1) - corr N' / (N' 0 0 + N' 0 1 + N' 1 0 + N' 1 1)| ≤ 8 * η := by
  obtain ⟨s, hs⟩ : ∃ s, s = N 0 0 + N 0 1 + N 1 0 + N 1 1 := ⟨_, rfl⟩
  have a := abs_le.1 (h 0 0); have b := abs_le.1 (h 0 1); have c := abs_le.1 (h 1 0); have d := abs_le.1 (h 1 1)
  have p := h0 0 0; have q := h0 0 1; have r := h0 1 0; have t := h0 1 1
  have s0 : 0 ≤ s := by rw [hs]; positivity
  have e1 : |corr N - corr N'| ≤ 4 * η * T := by unfold corr; rw [abs_le]; constructor <;> linarith
  have e2 : |T - s| ≤ 4 * η * T := by rw [abs_le]; constructor <;> linarith
  have e3 : |corr N / s| ≤ 1 := by
    rw [abs_div, abs_of_nonneg s0]
    refine div_le_one_of_le₀ ?_ s0
    unfold corr; rw [abs_le]; constructor <;> linarith
  have e4 : corr N / s * s = corr N := by
    rcases s0.eq_or_lt with h | h
    · have : corr N = 0 := by unfold corr; linarith
      rw [this]; simp
    · exact div_mul_cancel₀ _ h.ne'
  rw [eT, ← hs]
  have e5 : corr N / s - corr N' / T = ((corr N - corr N') + corr N / s * (T - s)) / T := by
    rw [mul_sub, e4]; field_simp; ring
  rw [e5, abs_div, abs_of_pos hT, div_le_iff₀ hT]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have := mul_le_mul e3 e2 (abs_nonneg _) zero_le_one
  linarith

/-- **`S` changes by at most `32 η`** when each count changes by at most the part `η` of all counts. -/
lemma abs_countCHSH_sub_le {N N' : ℝ → ℝ → Fin 2 → Fin 2 → ℝ} (h0 : ∀ φ₁ φ₂ i j, 0 ≤ N φ₁ φ₂ i j) {η a₀ a₁ b₀ b₁ : ℝ}
    (hT : ∀ φ₁ ∈ ({a₀, a₁} : Set ℝ), ∀ φ₂ ∈ ({b₀, b₁} : Set ℝ), 0 < N' φ₁ φ₂ 0 0 + N' φ₁ φ₂ 0 1 + N' φ₁ φ₂ 1 0 + N' φ₁ φ₂ 1 1)
    (h : ∀ φ₁ ∈ ({a₀, a₁} : Set ℝ), ∀ φ₂ ∈ ({b₀, b₁} : Set ℝ), ∀ i j, |N φ₁ φ₂ i j - N' φ₁ φ₂ i j| ≤ η * (N' φ₁ φ₂ 0 0 + N' φ₁ φ₂ 0 1 + N' φ₁ φ₂ 1 0 + N' φ₁ φ₂ 1 1)) :
    |countCHSH N a₀ a₁ b₀ b₁ - countCHSH N' a₀ a₁ b₀ b₁| ≤ 32 * η := by
  have k := fun φ₁ h1 φ₂ h2 => abs_le.1 (abs_corr_div_sub_le (h0 φ₁ φ₂) (hT φ₁ h1 φ₂ h2) rfl (h φ₁ h1 φ₂ h2))
  have m : a₀ ∈ ({a₀, a₁} : Set ℝ) := by simp
  have m' : a₁ ∈ ({a₀, a₁} : Set ℝ) := by simp
  have n : b₀ ∈ ({b₀, b₁} : Set ℝ) := by simp
  have n' : b₁ ∈ ({b₀, b₁} : Set ℝ) := by simp
  have k1 := k _ m _ n; have k2 := k _ m _ n'; have k3 := k _ m' _ n; have k4 := k _ m' _ n'
  unfold countCHSH bellS
  rw [abs_le]
  constructor <;> linarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2, k4.1, k4.2]

/-! ## B. `S` on the ladders -/

section Pair

variable {ρ₁ ρ₂ : Type*} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂] {A₁ A₂ : FlyingAtom} {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {B X K : ℝ}

omit [DecidableEq ρ₁] [DecidableEq ρ₂] in
/-- States without atoms add nothing. -/
lemma sizeOf₂_extend {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] (f : Fin 2 × Fin 2 → Packet S) :
    sizeOf₂ (extend (ρ₁ := ρ₁) (ρ₂ := ρ₂) f) = sizeOf₂ f := by
  rw [sizeOf₂, sizeOf₂]
  congr 1
  simp only [Fintype.sum_prod_type, Fintype.sum_sum_type]
  simp [extend]

/-- **The counts on the ladders and those of the two states** differ by at most the part `x(2 + x)` of all pairs, for `x = 544 K X`, long after the collision. By then
hardly any of the pairs that started are missing from the counts of the two states. -/
theorem eventually_ladder_counts (n₁ : A₁.p ≠ A₁.p') (n₂ : A₂.p ≠ A₂.p') (c₁ : A₁.Careful r₁ B X K) (c₂ : A₂.Careful r₂ B X K) (R₁ : 0 < A₁.recoil) (R₂ : 0 < A₂.recoil) (X0 : 0 ≤ X) (X1 : X ≤ 1)
    {D : Set (Both Space3 Space3)} (mD : MeasurableSet D)
    (hD : ∀ κ ∈ D, |A₁.detuning κ.fst| ≤ A₁.recoil ∧ |A₂.detuning κ.snd| ≤ A₂.recoil) {φ₁ φ₂ σ ρ₀ ρ' : ℝ} (h₁ : A₁.mirror.duration ≤ σ) (h₂ : A₂.mirror.duration ≤ σ)
    (j₁ : ρ₀ ≤ A₁.mirror.duration + A₁.delay) (j₂ : ρ₀ ≤ A₂.mirror.duration + A₂.delay)
    (k₁ : A₁.mirror.duration + A₁.delay + A₁.split.duration ≤ ρ') (k₂ : A₂.mirror.duration + A₂.delay + A₂.split.duration ≤ ρ')
    {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (hf : ∀ i, ∀ᵐ κ, κ ∉ D → f i κ = 0) (f0 : f ≠ 0) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    {a b : ℕ → ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} (h : ∀ n, LadderFlight A₁ A₂ r₁ r₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a n) (b n))
    {a₂ b₂ : ℕ → ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (h' : ∀ n, PairFlight A₁ A₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a₂ n) (b₂ n)) (same : ∀ n, a n 0 = extend (a₂ n 0))
    (start : Tendsto (fun n => ‖a₂ n 0 - fun i => mult (fun κ => ph (-(t n * (pairMirror A₁ A₂).energy i κ))) (f i)‖) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, 0 < countIn D (b₂ n ρ' (0, 0)) + countIn D (b₂ n ρ' (0, 1)) + countIn D (b₂ n ρ' (1, 0)) + countIn D (b₂ n ρ' (1, 1)) ∧
      sizeOf₂ (a n 0) ^ 2 ≤ (1 + ε) * (countIn D (b₂ n ρ' (0, 0)) + countIn D (b₂ n ρ' (0, 1)) + countIn D (b₂ n ρ' (1, 0)) + countIn D (b₂ n ρ' (1, 1))) ∧
      ∀ i j, |countIn D (b n ρ' (rung₂ (i, j))) - countIn D (b₂ n ρ' (i, j))| ≤ (544 * (K * X) * (2 + 544 * (K * X)) + ε) *
        (countIn D (b₂ n ρ' (0, 0)) + countIn D (b₂ n ρ' (0, 1)) + countIn D (b₂ n ρ' (1, 0)) + countIn D (b₂ n ρ' (1, 1))) := by
  have B0 : 0 ≤ B := (A₁.mirrorBeam.nonneg 0).trans (c₁.mirror_le 0)
  obtain ⟨mm₁, mm₁', gm₁, -, em₁⟩ := c₁.mirror
  have K0 : 0 ≤ K := le_trans (mul_nonneg B0 (mul_nonneg gm₁.nonneg A₁.mirror.duration_nonneg)) em₁
  obtain ⟨x, hx⟩ : ∃ x, x = 544 * (K * X) := ⟨_, rfl⟩
  have x0 : 0 ≤ x := by rw [hx]; positivity
  rw [← hx]
  -- all pairs
  obtain ⟨F, hF⟩ : ∃ F : Both Space3 Space3 → ℝ, F = fun κ => (‖f (0, 0) κ‖ ^ 2 + ‖f (1, 1) κ‖ ^ 2) + (‖f (0, 1) κ‖ ^ 2 + ‖f (1, 0) κ‖ ^ 2) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = ∫ κ, F κ := ⟨_, rfl⟩
  have i2 := fun i => integrable_norm_sq_packet (f i)
  have eT : T = (‖f (0, 0)‖ ^ 2 + ‖f (1, 1)‖ ^ 2) + (‖f (0, 1)‖ ^ 2 + ‖f (1, 0)‖ ^ 2) := by
    have i4 : ∀ i j, Integrable fun κ => ‖f i κ‖ ^ 2 + ‖f j κ‖ ^ 2 := fun i j => (i2 i).add (i2 j)
    rw [hT, hF]
    beta_reduce
    rw [integral_add (i4 _ _) (i4 _ _), integral_add (i2 _) (i2 _), integral_add (i2 _) (i2 _)]
    simp only [norm_sq_packet]
  have T2 : ∀ i, ‖f i‖ ^ 2 ≤ T := fun i => by
    have a := sq_nonneg ‖f (0, 0)‖; have b := sq_nonneg ‖f (0, 1)‖; have c := sq_nonneg ‖f (1, 0)‖; have d := sq_nonneg ‖f (1, 1)‖
    rw [eT]
    obtain ⟨i, j⟩ := i
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith
  have T0 : 0 < T := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 f0
    exact (pow_pos (norm_pos_iff.2 hi) 2).trans_le (T2 i)
  have rT := Real.sqrt_pos.2 T0
  have fT : ‖f‖ ≤ Real.sqrt T := (pi_norm_le_iff_of_nonneg rT.le).2 fun i => Real.le_sqrt_of_sq_le (T2 i)
  have TD : ∫ κ in D, F κ = T := by
    rw [hT]
    refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
    filter_upwards [ae_all_iff.2 hf] with κ hκ hn
    simp [hF, hκ _ hn]
  have counts := fun (D : Set (Both Space3 Space3)) (mD : MeasurableSet D) i j => tendsto_pair_counts n₁ n₂ (fun κ => ⟨c₁.mirror_le κ, c₁.split_le κ, c₂.mirror_le κ, c₂.split_le κ⟩)
    h₁ h₂ j₁ j₂ k₁ k₂ f ht h' start mD i j 0
  have total : Tendsto (fun n => countIn D (b₂ n ρ' (0, 0)) + countIn D (b₂ n ρ' (0, 1)) + countIn D (b₂ n ρ' (1, 0)) + countIn D (b₂ n ρ' (1, 1))) atTop (𝓝 T) := by
    have k := (((counts D mD 0 0).add (counts D mD 0 1)).add (counts D mD 1 0)).add (counts D mD 1 1)
    rw [sum_modelCount] at k
    rw [← TD, hF]; exact k
  have small : ∀ θ > 0, ∀ᶠ n in atTop, ∀ i j, ‖b₂ n ρ' (i, j)‖ < Real.sqrt T + θ := fun θ hθ => by
    have k := (((counts univ MeasurableSet.univ 0 0).add (counts univ MeasurableSet.univ 0 1)).add (counts univ MeasurableSet.univ 1 0)).add (counts univ MeasurableSet.univ 1 1)
    rw [sum_modelCount] at k
    have e : ∀ g : Packet (Both Space3 Space3), countIn univ g = ‖g‖ ^ 2 := fun g => by rw [countIn, setIntegral_univ, norm_sq_packet]
    rw [setIntegral_univ, show (∫ κ, _ : ℝ) = T from by rw [hT, hF]] at k
    simp only [e] at k
    have lt : T < (Real.sqrt T + θ) ^ 2 := by
      have := Real.sq_sqrt T0.le
      have := mul_pos rT hθ
      linarith [sq_nonneg θ, add_sq (Real.sqrt T) θ, pow_pos hθ 2]
    filter_upwards [k.eventually (gt_mem_nhds lt)] with n hn i j
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) (lt_of_le_of_lt ?_ hn)
    have a := sq_nonneg ‖b₂ n ρ' (0, 0)‖; have b := sq_nonneg ‖b₂ n ρ' (0, 1)‖; have c := sq_nonneg ‖b₂ n ρ' (1, 0)‖; have d := sq_nonneg ‖b₂ n ρ' (1, 1)‖
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith
  -- the pairs at the start
  have begin : Tendsto (fun n => sizeOf₂ (a n 0) ^ 2) atTop (𝓝 T) := by
    have one : ∀ i, Tendsto (fun n => ‖a₂ n 0 i‖) atTop (𝓝 ‖f i‖) := fun i => by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) start
      have e : (pairMirror A₁ A₂).energy i = (pairLasers (A₁.mirrorLadder r₁) (A₂.mirrorLadder r₂)).energy (rung₂ i) := by
        rw [pairMirror, ← A₁.mirrorLadder_two r₁, ← A₂.mirrorLadder_two r₂]; rfl
      have m : Measurable fun κ => t n * (pairMirror A₁ A₂).energy i κ := by
        obtain ⟨_, _, ⟨P1, -⟩, -⟩ := ladders_regular c₁ c₂ φ₁ φ₂
        rw [e]; exact (P1.energy _).measurable.const_mul _
      have h1 := abs_norm_sub_norm_le (a₂ n 0 i) (mult (fun κ => ph (-(t n * (pairMirror A₁ A₂).energy i κ))) (f i))
      rw [norm_mult_ph (θ := fun κ => -(t n * (pairMirror A₁ A₂).energy i κ)) m.neg] at h1
      rw [Real.norm_eq_abs]
      exact h1.trans (norm_le_pi_norm (a₂ n 0 - fun i => mult (fun κ => ph (-(t n * (pairMirror A₁ A₂).energy i κ))) (f i)) i)
    have k := ((((one (0, 0)).pow 2).add ((one (1, 1)).pow 2)).add (((one (0, 1)).pow 2).add ((one (1, 0)).pow 2)))
    rw [← eT] at k
    refine k.congr fun n => ?_
    rw [same n, sizeOf₂_extend, sizeOf₂, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two]; ring
  have lost : ∀ᶠ n in atTop, sizeOf₂ (a n 0) ^ 2 ≤ (1 + ε) * (countIn D (b₂ n ρ' (0, 0)) + countIn D (b₂ n ρ' (0, 1)) + countIn D (b₂ n ρ' (1, 0)) + countIn D (b₂ n ρ' (1, 1))) :=
    (begin.eventually_lt (total.const_mul (1 + ε)) (by linarith [mul_pos hε T0])).mono fun _ => le_of_lt
  -- a small enough `θ`
  obtain ⟨θ, hθ, num⟩ : ∃ θ > 0, (x * Real.sqrt T + θ) * ((2 + x) * Real.sqrt T + 3 * θ) < (x * (2 + x) + ε) * (T - θ) := by
    have c : Continuous fun θ : ℝ => (x * (2 + x) + ε) * (T - θ) - (x * Real.sqrt T + θ) * ((2 + x) * Real.sqrt T + 3 * θ) := by fun_prop
    have p0 : 0 < (x * (2 + x) + ε) * (T - 0) - (x * Real.sqrt T + 0) * ((2 + x) * Real.sqrt T + 3 * 0) := by
      have : (x * Real.sqrt T + 0) * ((2 + x) * Real.sqrt T + 3 * 0) = x * (2 + x) * T := by
        have := Real.mul_self_sqrt T0.le
        linear_combination (x * (2 + x)) * this
      rw [this]; have := mul_pos hε T0; linarith
    obtain ⟨θ, h1, h2⟩ := ((c.tendsto 0).eventually (lt_mem_nhds p0) |>.filter_mono nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    exact ⟨θ, h2, sub_pos.1 h1⟩
  have c0 : 0 ≤ x * (2 + x) + ε := by positivity
  have pT : 0 < T - θ := by
    have h1 : 0 ≤ (x * Real.sqrt T + θ) * ((2 + x) * Real.sqrt T + 3 * θ) := by positivity
    by_contra hc
    have := mul_nonpos_of_nonneg_of_nonpos c0 (not_lt.1 hc)
    linarith
  filter_upwards [eventually_ladder_close c₁ c₂ R₁ R₂ X0 X1 hD h₁ h₂ j₁ j₂ k₁ k₂ hf ht h h' same start hθ, small θ hθ, total.eventually (lt_mem_nhds (sub_lt_self T hθ)), lost] with n e1 e2 e3 e4
  refine ⟨pT.trans e3, e4, fun i j => ?_⟩
  refine (abs_countIn_sub_le mD _ _).trans ?_
  have g1 : ‖b n ρ' (rung₂ (i, j)) - b₂ n ρ' (i, j)‖ ≤ x * Real.sqrt T + θ := by
    refine (e1 (i, j)).trans ?_
    rw [← hx]; gcongr
  have g2 : ‖b n ρ' (rung₂ (i, j))‖ + ‖b₂ n ρ' (i, j)‖ ≤ (2 + x) * Real.sqrt T + 3 * θ := by
    have := norm_le_norm_add_norm_sub' (b n ρ' (rung₂ (i, j))) (b₂ n ρ' (i, j))
    have := e2 i j
    linarith
  calc _ ≤ (x * Real.sqrt T + θ) * ((2 + x) * Real.sqrt T + 3 * θ) := mul_le_mul g1 g2 (by positivity) (by positivity)
    _ ≤ (x * (2 + x) + ε) * (T - θ) := num.le
    _ ≤ _ := mul_le_mul_of_nonneg_left e3.le c0

end Pair

end PhyslibColdAtoms.Scattering
