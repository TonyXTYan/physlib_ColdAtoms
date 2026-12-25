/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.CloseStates
import PhyslibColdAtoms.Scattering.LadderCounts

/-!
# The counts of a pair on its ladders

## Overview

The bound for the amplitudes in `LadderCounts` is a part of all amplitudes. Long after the collision nearly all pairs that start are counted, so it is the same part of the pairs that are counted. `CloseStates`
turns it into one for `S`.

## Key results

* `eventually_ladder_near` : **the amplitudes on the ladders and those of the two states differ by at most the part `30 K X (1 + 2X)`** of the pairs that are counted.

## Hypotheses

Those of `LadderCounts`. The detectors count atoms in the two states only.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate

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

/-- **The amplitudes on the ladders and those of the two states** differ by at most the part `30 K X (1 + 2X)` of the pairs that are counted, long after the collision. By then hardly any of the pairs that
started are missing from the counts of the two states. -/
theorem eventually_ladder_near (n₁ : A₁.p ≠ A₁.p') (n₂ : A₂.p ≠ A₂.p') (c₁ : A₁.Careful r₁ B X K) (c₂ : A₂.Careful r₂ B X K) (R₁ : 0 < A₁.recoil) (R₂ : 0 < A₂.recoil) (X0 : 0 ≤ X) (X1 : X ≤ 1)
    {D : Set (Both Space3 Space3)} (mD : MeasurableSet D)
    (hD : ∀ κ ∈ D, |A₁.detuning κ.fst| ≤ A₁.recoil ∧ |A₂.detuning κ.snd| ≤ A₂.recoil) {φ₁ φ₂ σ ρ₀ ρ' : ℝ} (h₁ : A₁.mirror.duration ≤ σ) (h₂ : A₂.mirror.duration ≤ σ)
    (j₁ : ρ₀ ≤ A₁.mirror.duration + A₁.delay) (j₂ : ρ₀ ≤ A₂.mirror.duration + A₂.delay)
    (k₁ : A₁.mirror.duration + A₁.delay + A₁.split.duration ≤ ρ') (k₂ : A₂.mirror.duration + A₂.delay + A₂.split.duration ≤ ρ')
    {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (hf : ∀ i, ∀ᵐ κ, κ ∉ D → f i κ = 0) (f0 : f ≠ 0) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    {a b : ℕ → ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} (h : ∀ n, LadderFlight A₁ A₂ r₁ r₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a n) (b n))
    {a₂ b₂ : ℕ → ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (h' : ∀ n, PairFlight A₁ A₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a₂ n) (b₂ n)) (same : ∀ n, a n 0 = extend (a₂ n 0))
    (start : Tendsto (fun n => ‖a₂ n 0 - fun i => mult (fun κ => ph (-(t n * (pairMirror A₁ A₂).energy i κ))) (f i)‖) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, 0 < total (counts D (b₂ n ρ')) ∧ sizeOf₂ (a n 0) ≤ (1 + ε) * Real.sqrt (total (counts D (b₂ n ρ'))) ∧
      sizeOf₂ (fun i => b n ρ' (rung₂ i) - b₂ n ρ' i) ≤ (30 * (K * X) * (1 + 2 * X) + ε) * Real.sqrt (total (counts D (b₂ n ρ'))) := by
  have B0 : 0 ≤ B := (A₁.mirrorBeam.nonneg 0).trans (c₁.mirror_le 0)
  obtain ⟨mm₁, mm₁', gm₁, -, em₁⟩ := c₁.mirror
  have K0 : 0 ≤ K := le_trans (mul_nonneg B0 (mul_nonneg gm₁.nonneg A₁.mirror.duration_nonneg)) em₁
  obtain ⟨x, hx⟩ : ∃ x, x = 30 * (K * X) * (1 + 2 * X) := ⟨_, rfl⟩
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
  have sT : sizeOf₂ f = Real.sqrt T := by
    rw [eT, sizeOf₂, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two]
    congr 1; ring
  have T0 : 0 < T := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 f0
    exact Real.sqrt_pos.1 (sT ▸ (norm_pos_iff.2 hi).trans_le (norm_le_sizeOf₂ f i))
  have rT := Real.sqrt_pos.2 T0
  have TD : ∫ κ in D, F κ = T := by
    rw [hT]
    refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
    filter_upwards [ae_all_iff.2 hf] with κ hκ hn
    simp [hF, hκ _ hn]
  have each := fun (D : Set (Both Space3 Space3)) (mD : MeasurableSet D) i j => tendsto_pair_counts n₁ n₂ (fun κ => ⟨c₁.mirror_le κ, c₁.split_le κ, c₂.mirror_le κ, c₂.split_le κ⟩)
    h₁ h₂ j₁ j₂ k₁ k₂ f ht h' start mD i j 0
  have all : Tendsto (fun n => total (counts D (b₂ n ρ'))) atTop (𝓝 T) := by
    have k := (((each D mD 0 0).add (each D mD 0 1)).add (each D mD 1 0)).add (each D mD 1 1)
    rw [sum_modelCount] at k
    rw [← TD, hF]; exact k
  have root := (Real.continuous_sqrt.tendsto T).comp all
  -- the pairs at the start
  have begin : Tendsto (fun n => sizeOf₂ (a n 0)) atTop (𝓝 (Real.sqrt T)) := by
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
    refine ((Real.continuous_sqrt.tendsto T).comp k).congr fun n => ?_
    rw [same n, sizeOf₂_extend, sizeOf₂]
    simp only [Function.comp, Fintype.sum_prod_type, Fin.sum_univ_two]
    congr 1; ring
  have t1 : ∀ᶠ n in atTop, sizeOf₂ (a n 0) < (1 + ε) * Real.sqrt (total (counts D (b₂ n ρ'))) := begin.eventually_lt (root.const_mul (1 + ε)) (by linarith [mul_pos hε rT])
  have t2 : ∀ᶠ n in atTop, x * Real.sqrt T + ε * Real.sqrt T / 2 < (x + ε) * Real.sqrt (total (counts D (b₂ n ρ'))) :=
    (root.const_mul (x + ε)).eventually (lt_mem_nhds (by linarith [mul_pos hε rT]))
  filter_upwards [eventually_ladder_close c₁ c₂ R₁ R₂ X0 X1 hD h₁ h₂ j₁ j₂ k₁ k₂ hf ht h h' same start (show 0 < ε * Real.sqrt T / 2 by positivity), all.eventually (lt_mem_nhds T0), t1, t2]
    with n e1 e2 e3 e4
  rw [← hx, sT] at e1
  exact ⟨e2, e3.le, e1.trans e4.le⟩

end Pair

end PhyslibColdAtoms.Scattering
