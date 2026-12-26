/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.SquareTrials
import PhyslibColdAtoms.Scattering.SweptBell

/-!
# `S > 2√2 - δ` with pulse errors of the order `√δ`

## Overview

`LadderBell` and `SweptBell` allow pulse errors of the order `δ`, whatever their cause. Real pulses can do better, because the lasers of one atom don't change what the outcome of the other atom says about the pair. So the
other rungs of the momentum ladder and a wander of the laser phases cost `S` only the square of the part `Z` by which they change the amplitudes, and `Z² ≤ δ/50` is enough for `S > 2√2 - δ`.

For pulses with the largest strength times duration `K` that send at most the amplitude `X` astray, in beams of at most the relative strength `C`, and an area `∫ Ω|ϑ| ≤ Y` for each pulse with the wander `ϑ`
of its phase, this part is `Z = (30 K + 20) X (1 + 2X) + 4 C Y` (`offBy`).

## Key results

* `SixTail.swept_two_gaussian_chsh_square` : **two Gaussian atoms reach `S > 2√2 - δ` for `Z² ≤ δ/50`**, for `S` from the mean counts over all wanders.
* `SixTail.ladder_two_gaussian_chsh_square` : the same without a wander.

## Hypotheses

Those of `SweptBell`, for `δ ≤ 1/5`, and that the wander of the lasers of one atom doesn't depend on the laser phase that is chosen for the other atom. The two wanders may have a common cause that differs from trial to trial.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate ENNReal

/-- When the pairs of ideal pulses have almost `S = 2√2` after long flights, so has the model. -/
lemma model_best {A₁ A₂ : FlyingAtom} {B σ ρ₀ ρ' ε : ℝ} (I : InTime A₁ A₂ B σ ρ₀ ρ') {D : Set (Both Space3 Space3)} (mD : MeasurableSet D) {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)}
    (hf : ∀ i, ∀ᵐ κ, κ ∉ D → f i κ = 0) (f0 : 0 < sizeOf₂ f) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) {a b : ℝ → ℝ → ℕ → ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)}
    (fly : ∀ φ₁ φ₂ n, PairFlight A₁ A₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ n) (b φ₁ φ₂ n)) (start : ∀ φ₁ φ₂, Tendsto (fun n => ‖a φ₁ φ₂ n 0 - freeStart A₁ A₂ (t n) f‖) atTop (𝓝 0)) {a₀ a₁ b₀ b₁ : ℝ}
    (near : ∀ᶠ n in atTop, 2 * √2 - ε < countCHSH (fun φ₁ φ₂ i j => countIn D (b φ₁ φ₂ n ρ' (i, j))) a₀ a₁ b₀ b₁) :
    2 * √2 - ε ≤ countCHSH (fun φ₁ φ₂ i j => ∫ κ, modelCount A₁ A₂ φ₁ φ₂ (fun n => f n) 0 i j κ) a₀ a₁ b₀ b₁ := by
  have k := fun φ₁ φ₂ i j => tendsto_pair_counts I.ne₁ I.ne₂ I.beam I.mirror₁ I.mirror₂ I.before₁ I.before₂ I.after₁ I.after₂ f ht (fly φ₁ φ₂) (start φ₁ φ₂) mD i j 0
  have e : ∀ φ₁ φ₂ i j, ∫ κ in D, modelCount A₁ A₂ φ₁ φ₂ (fun n => f n) 0 i j κ = ∫ κ, modelCount A₁ A₂ φ₁ φ₂ (fun n => f n) 0 i j κ := fun φ₁ φ₂ i j => by
    refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
    filter_upwards [ae_all_iff.2 hf] with κ hκ h
    have e : pairAt A₁ A₂ (fun n => f n) 0 κ = 0 := by funext n; simp only [pairAt, hκ n h, mul_zero, Pi.zero_apply]
    rw [modelCount, e]
    simp [branchProb, outProb]
  simp only [e] at k
  have pos : ∀ φ₁ φ₂, (∫ κ, modelCount A₁ A₂ φ₁ φ₂ (fun n => f n) 0 0 0 κ) + (∫ κ, modelCount A₁ A₂ φ₁ φ₂ (fun n => f n) 0 0 1 κ) + (∫ κ, modelCount A₁ A₂ φ₁ φ₂ (fun n => f n) 0 1 0 κ) +
      (∫ κ, modelCount A₁ A₂ φ₁ φ₂ (fun n => f n) 0 1 1 κ) ≠ 0 := fun φ₁ φ₂ => by
    have s := sum_model_size (A₁ := A₁) (A₂ := A₂) φ₁ φ₂ f
    simp only [Fin.sum_univ_two] at s
    have : 0 < sizeOf₂ f ^ 2 := by positivity
    rw [add_assoc _ _ (∫ κ, modelCount A₁ A₂ φ₁ φ₂ (fun n => f n) 0 1 1 κ), s]; exact this.ne'
  exact ge_of_tendsto (tendsto_countCHSH k pos a₀ a₁ b₀ b₁) (near.mono fun _ h => h.le)

/-- The same as `AtomLasers.eventually_square`, from flights of the two states alone that end with almost `S = 2√2`. -/
theorem AtomLasers.eventually_square_of_two {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂] {A₁ A₂ : FlyingAtom} {C₁ C₂ : Type} {B B₁ B₂ z σ ρ₀ ρ' : ℝ} {k₁ : AtomLasers A₁ ρ₁ C₁ B₁} {k₂ : AtomLasers A₂ ρ₂ C₂ B₂}
    {D : Set (Both Space3 Space3)} (N : k₁.Near k₂ D σ ρ₀ ρ' z) (z0 : 0 ≤ z) (I : InTime A₁ A₂ B σ ρ₀ ρ') (mD : MeasurableSet D) {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (hf : ∀ i, ∀ᵐ κ, κ ∉ D → f i κ = 0) (f0 : 0 < sizeOf₂ f)
    {δ : ℝ} (δ0 : 0 < δ) (δ1 : δ ≤ 1 / 5) (off : z ^ 2 ≤ δ / 50) {a₀ a₁ b₀ b₁ : ℝ} {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    {ψ : ℕ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (hψ : Tendsto (fun n => ‖ψ n - freeStart A₁ A₂ (t n) f‖) atTop (𝓝 0))
    (two : ∀ {a b : ℝ → ℝ → ℕ → ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)}, (∀ φ₁ φ₂ m, PairFlight A₁ A₂ (t m) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ m) (b φ₁ φ₂ m)) → (∀ φ₁ φ₂ m, a φ₁ φ₂ m 0 = ψ m) →
      ∀ᶠ m in atTop, 2 * √2 - δ / 5000 < countCHSH (fun φ₁ φ₂ i j => countIn D (b φ₁ φ₂ m ρ' (i, j))) a₀ a₁ b₀ b₁) {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    {d₁ : ℝ → ℕ → Ω → C₁} {d₂ : ℝ → ℕ → Ω → C₂} {a b : ℝ → ℝ → ℕ → Ω → ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)}
    (fly : ∀ φ₁ φ₂ m ω, k₁.Flight k₂ (d₁ φ₁ m ω) (d₂ φ₂ m ω) (t m) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ m ω) (b φ₁ φ₂ m ω)) (begins : ∀ φ₁ φ₂ m ω, a φ₁ φ₂ m ω 0 = extend (ψ m))
    (meas : ∀ φ₁ φ₂ m i j, AEStronglyMeasurable (fun ω => countIn D (b φ₁ φ₂ m ω ρ' (rung₂ (i, j)))) ν) :
    ∀ᶠ m in atTop, 2 * √2 - δ < countCHSH (fun φ₁ φ₂ i j => ∫ ω, countIn D (b φ₁ φ₂ m ω ρ' (rung₂ (i, j))) ∂ν) a₀ a₁ b₀ b₁ := by
  have T0 : 0 ≤ σ := A₁.mirror.duration_nonneg.trans I.mirror₁
  have R0 : ρ₀ ≤ ρ' := by linarith [A₁.split.duration_nonneg, I.before₁, I.after₁]
  choose a₂ b₂ fly₂ first using fun φ₁ φ₂ m => exists_pairFlight A₁ A₂ I.beam (t m) T0 R0 φ₁ φ₂ (ψ m)
  have best := model_best I mD hf f0 ht fly₂ (fun φ₁ φ₂ => by simpa only [first] using hψ) (two fly₂ first)
  filter_upwards [AtomLasers.eventually_square N z0 I mD hf f0 δ0 δ1 off best ht hψ] with m hm
  exact hm ν (fun φ₁ φ₂ ω => fly φ₁ φ₂ m ω) (fun φ₁ φ₂ ω => begins φ₁ φ₂ m ω) fun φ₁ φ₂ i j => meas φ₁ φ₂ m i j

namespace LongTail

variable {L : LongTail} {D R : ℝ} (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6) (M : TwoMasses)
  {F : Space3 → SquareIntegrable} (hF : Continuous F) (hF2 : Integrable fun P => ‖F P‖ ^ 2) {G : Space3 → Space3 → ℂ} (hG : IsFinal hR hD M F G)
  {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂] {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ}
include hF hF2 hG

omit hF in
/-- The part of the wave with the selected momenta, long after the collision. -/
lemma exists_final (P₀ p p' : Space3) {w η : ℝ} (held : 0 < ∫ P in Metric.ball P₀ w, selWeight p p' (Metric.ball 0 η) (scatteringOperator hR hD (F P)))
    (mE : MeasurableSet (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) : ∃ f : Fin 2 × Fin 2 → Packet (Both Space3 Space3), (f = fun i => (memLp_near_final hR hD M hF2 hG p p' mE i).toLp _) ∧
      (∀ i, ∀ᵐ κ, κ ∉ bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) → f i κ = 0) ∧ 0 < sizeOf₂ f := by
  obtain ⟨f, hf⟩ : ∃ f : Fin 2 × Fin 2 → Packet (Both Space3 Space3), f = fun i => (memLp_near_final hR hD M hF2 hG p p' mE i).toLp _ := ⟨_, rfl⟩
  have fG : ∀ i, f i =ᵐ[volume] nearSelected p p' (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) G i := fun i => by rw [hf]; exact MemLp.coeFn_toLp _
  have offD : ∀ i, ∀ᵐ κ, κ ∉ bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) → f i κ = 0 := fun i => by
    filter_upwards [fG i] with κ h hκ
    rw [h]; exact near_of_notMem G i hκ
  refine ⟨f, hf, offD, ?_⟩
  refine (sizeOf₂_nonneg f).lt_of_ne' fun z => ?_
  refine near_final_ne_zero hR hD M hG p p' measurableSet_ball measurableSet_ball held ?_
  refine ae_all_iff.2 fun i => ?_
  have fi : f i = 0 := norm_le_zero_iff.1 ((norm_le_sizeOf₂ f i).trans z.le)
  filter_upwards [fG i, Lp.coeFn_zero ℂ 2 (volume : Measure (Both Space3 Space3))] with κ h1 h2
  rw [← h1, fi]; exact h2

/-- **`S` of a colliding pair with any lasers that are near ideal.** When all flights of the two states alone end with almost `S = 2√2` (`two`), the real lasers give `S > 2√2 - δ`, if they change the amplitudes by at most the part `z` and its
square is at most `δ/50`. -/
theorem lasers_square_chsh (B : BraggBeams) {C B₁ B₂ z : ℝ} (P₀ : Space3) {p p' : Space3} (hp : p ≠ p') {T₁ T₂ σ ρ₀ ρ' : ℝ} {C₁ C₂ : Type} {k₁ : AtomLasers (B.flying₁ M P₀ p p' T₁) ρ₁ C₁ B₁} {k₂ : AtomLasers (B.flying₂ M P₀ p p' T₂) ρ₂ C₂ B₂} (z0 : 0 ≤ z)
    (hC : ∀ κ, (B.flying₁ M P₀ p p' T₁).mirrorBeam.strength κ ≤ C ∧ (B.flying₁ M P₀ p p' T₁).splitBeam.strength κ ≤ C ∧ (B.flying₂ M P₀ p p' T₂).mirrorBeam.strength κ ≤ C ∧
      (B.flying₂ M P₀ p p' T₂).splitBeam.strength κ ≤ C) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 5) (off : z ^ 2 ≤ δ / 50)
    (g₁ : B.lasers.mirror₁.duration ≤ σ) (g₂ : B.lasers.mirror₂.duration ≤ σ)
    (j₁ : ρ₀ ≤ B.lasers.mirror₁.duration + T₁) (j₂ : ρ₀ ≤ B.lasers.mirror₂.duration + T₂) (g₃ : B.lasers.mirror₁.duration + T₁ + B.lasers.split₁.duration ≤ ρ')
    (g₄ : B.lasers.mirror₂.duration + T₂ + B.lasers.split₂.duration ≤ ρ') {w η : ℝ} (N : k₁.Near k₂ (bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) σ ρ₀ ρ' z)
    (held : 0 < ∫ P in Metric.ball P₀ w, selWeight p p' (Metric.ball 0 η) (scatteringOperator hR hD (F P))) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    {Φ : ℕ → Space3 → Space3 → ℂ} (hΦ : ∀ n, IsWaveOfPair M (t n) (fun P => flight hR hD M.c_pos (t n) (F P)) (Φ n)) {a₀ a₁ b₀ b₁ : ℝ}
    (two : ∀ {a b : ℝ → ℝ → ℕ → ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)}, (∀ φ₁ φ₂ m, PairFlight (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) (t m) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ m) (b φ₁ φ₂ m)) →
      (∀ φ₁ φ₂ m i, a φ₁ φ₂ m 0 i =ᵐ[volume] fun κ => ph (t m * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) *
        nearSelected p p' (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) (Φ m) i κ) →
      ∀ᶠ m in atTop, 2 * √2 - δ / 5000 < countCHSH (fun φ₁ φ₂ i j => countIn (bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) (b φ₁ φ₂ m ρ' (i, j))) a₀ a₁ b₀ b₁)
    {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] {d₁ : ℝ → ℕ → Ω → C₁} {d₂ : ℝ → ℕ → Ω → C₂}
    {a b : ℝ → ℝ → ℕ → Ω → ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)}
    (fly : ∀ φ₁ φ₂ m ω, k₁.Flight k₂ (d₁ φ₁ m ω) (d₂ φ₂ m ω) (t m) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ m ω) (b φ₁ φ₂ m ω))
    (start : ∀ φ₁ φ₂ m ω i, a φ₁ φ₂ m ω 0 (rung₂ i) =ᵐ[volume] fun κ => ph (t m * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) *
      nearSelected p p' (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) (Φ m) i κ) (empty : ∀ φ₁ φ₂ m ω j, (∀ i, j ≠ rung₂ i) → a φ₁ φ₂ m ω 0 j = 0)
    (meas : ∀ φ₁ φ₂ m i j, AEStronglyMeasurable (fun ω => countIn (bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) (b φ₁ φ₂ m ω ρ' (rung₂ (i, j)))) ν) :
    ∀ᶠ m in atTop, 2 * √2 - δ < countCHSH (fun φ₁ φ₂ i j => ∫ ω, countIn (bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) (b φ₁ φ₂ m ω ρ' (rung₂ (i, j))) ∂ν) a₀ a₁ b₀ b₁ := by
  have T0 : 0 ≤ σ := B.lasers.mirror₁.duration_nonneg.trans g₁
  have R0 : ρ₀ ≤ ρ' := by linarith [B.lasers.split₁.duration_nonneg]
  have mE := measurableSet_selected M (measurableSet_ball (x := P₀) (ε := w)) (measurableSet_ball (x := (0 : Space3)) (ε := η))
  have mD := measurableSet_bothIn mE
  obtain ⟨ω₀⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure ν
  have I : InTime (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) C σ ρ₀ ρ' := ⟨hp, fun h => hp (neg_injective h), hC, g₁, g₂, j₁, j₂, g₃, g₄⟩
  -- the start
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℕ → Fin 2 × Fin 2 → Packet (Both Space3 Space3), ψ = fun m i => a 0 0 m ω₀ 0 (rung₂ i) := ⟨_, rfl⟩
  have begins : ∀ φ₁ φ₂ m ω, a φ₁ φ₂ m ω 0 = extend (ψ m) := fun φ₁ φ₂ m ω => funext fun j => by
    rcases extend_cases (ψ m) j with ⟨i, rfl, e⟩ | ⟨hj, e⟩
    · rw [e, hψ]; exact Lp.ext ((start φ₁ φ₂ m ω i).trans (start 0 0 m ω₀ i).symm)
    · rw [e]; exact empty φ₁ φ₂ m ω j hj
  obtain ⟨f, hf, offD, f0⟩ := exists_final hR hD M hF2 hG P₀ p p' held mE
  have lim := tendsto_start hR hD M hF hF2 hG B P₀ p p' T₁ T₂ (fun _ => mE) ht hΦ (a₀ := ψ) (fun m i => by rw [hψ]; exact start 0 0 m ω₀ i) hf
  exact AtomLasers.eventually_square_of_two N z0 I mD offD f0 hδ hδ' off ht lim (fun {a b} h h0 => two h fun φ₁ φ₂ m i => by rw [h0, hψ]; exact start 0 0 m ω₀ i) ν fly begins meas

/-- **`S` of a colliding pair with real pulses.** When all flights of the two states alone end with almost `S = 2√2` (`two`), the real pulses give `S > 2√2 - δ`, if they change the amplitudes by at most the part `offBy` and its
square is at most `δ/50`. -/
theorem square_chsh (B : BraggBeams) {C X K Y : ℝ} (P₀ : Space3) {p p' : Space3} (hp : p ≠ p') {T₁ T₂ σ ρ₀ ρ' : ℝ} (c₁ : (B.flying₁ M P₀ p p' T₁).Careful r₁ C X K)
    (c₂ : (B.flying₂ M P₀ p p' T₂).Careful r₂ C X K) (X0 : 0 ≤ X) (X1 : X ≤ 1) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 5) (off : offBy C X K Y ^ 2 ≤ δ / 50)
    (g₁ : B.lasers.mirror₁.duration ≤ σ) (g₂ : B.lasers.mirror₂.duration ≤ σ)
    (j₁ : ρ₀ ≤ B.lasers.mirror₁.duration + T₁) (j₂ : ρ₀ ≤ B.lasers.mirror₂.duration + T₂) (g₃ : B.lasers.mirror₁.duration + T₁ + B.lasers.split₁.duration ≤ ρ')
    (g₄ : B.lasers.mirror₂.duration + T₂ + B.lasers.split₂.duration ≤ ρ') {w η : ℝ} (hη2 : 2 * (w + η) ≤ ‖p' - p‖)
    (held : 0 < ∫ P in Metric.ball P₀ w, selWeight p p' (Metric.ball 0 η) (scatteringOperator hR hD (F P))) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    {Φ : ℕ → Space3 → Space3 → ℂ} (hΦ : ∀ n, IsWaveOfPair M (t n) (fun P => flight hR hD M.c_pos (t n) (F P)) (Φ n)) {a₀ a₁ b₀ b₁ : ℝ}
    (two : ∀ {a b : ℝ → ℝ → ℕ → ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)}, (∀ φ₁ φ₂ m, PairFlight (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) (t m) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ m) (b φ₁ φ₂ m)) →
      (∀ φ₁ φ₂ m i, a φ₁ φ₂ m 0 i =ᵐ[volume] fun κ => ph (t m * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) *
        nearSelected p p' (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) (Φ m) i κ) →
      ∀ᶠ m in atTop, 2 * √2 - δ / 5000 < countCHSH (fun φ₁ φ₂ i j => countIn (bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) (b φ₁ φ₂ m ρ' (i, j))) a₀ a₁ b₀ b₁)
    {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] {d₁ d₂ : ℝ → ℕ → Ω → Drift}
    (hW : ∀ φ₁ φ₂ m ω, ((d₁ φ₁ m ω).both (d₂ φ₂ m ω)).Within (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) Y)
    {a b : ℝ → ℝ → ℕ → Ω → ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)}
    (fly : ∀ φ₁ φ₂ m ω, SweptFlight (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) r₁ r₂ ((d₁ φ₁ m ω).both (d₂ φ₂ m ω)) (t m) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ m ω) (b φ₁ φ₂ m ω))
    (start : ∀ φ₁ φ₂ m ω i, a φ₁ φ₂ m ω 0 (rung₂ i) =ᵐ[volume] fun κ => ph (t m * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) *
      nearSelected p p' (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) (Φ m) i κ) (empty : ∀ φ₁ φ₂ m ω j, (∀ i, j ≠ rung₂ i) → a φ₁ φ₂ m ω 0 j = 0)
    (meas : ∀ φ₁ φ₂ m i j, AEStronglyMeasurable (fun ω => countIn (bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) (b φ₁ φ₂ m ω ρ' (rung₂ (i, j)))) ν) :
    ∀ᶠ m in atTop, 2 * √2 - δ < countCHSH (fun φ₁ φ₂ i j => ∫ ω, countIn (bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) (b φ₁ φ₂ m ω ρ' (rung₂ (i, j))) ∂ν) a₀ a₁ b₀ b₁ := by
  obtain ⟨ω₀⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure ν
  have Y0 : 0 ≤ Y := le_trans (intervalIntegral.integral_nonneg (by change (0 : ℝ) ≤ 0 + B.lasers.mirror₁.duration; linarith [B.lasers.mirror₁.duration_nonneg]) fun s _ => mul_nonneg (B.lasers.mirror₁.nonneg _) (abs_nonneg _)) (hW 0 0 0 ω₀).mirror₁_le
  obtain ⟨R₁, R₂⟩ := recoil_pos B M (P₀ := P₀) (T₁ := T₁) (T₂ := T₂) hp
  have Q : Sequence (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) r₁ r₂ C X K Y σ ρ₀ ρ'
      (bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) :=
    ⟨⟨hp, fun h => hp (neg_injective h), fun κ => ⟨c₁.mirror_le κ, c₁.split_le κ, c₂.mirror_le κ, c₂.split_le κ⟩, g₁, g₂, j₁, j₂, g₃, g₄⟩, c₁, c₂, R₁, R₂, X0, X1, Y0, fun κ hκ => window_detuning B M hη2 hκ⟩
  exact lasers_square_chsh hR hD M hF hF2 hG B P₀ hp Q.offBy_nonneg Q.time.beam hδ hδ' off g₁ g₂ j₁ j₂ g₃ g₄ Q.near held ht hΦ two ν (d₁ := fun φ m ω => ⟨d₁ φ m ω, (hW φ 0 m ω).first⟩)
    (d₂ := fun φ m ω => ⟨d₂ φ m ω, (hW 0 φ m ω).second⟩) (fun φ₁ φ₂ m ω => (fly φ₁ φ₂ m ω).pulses) start empty meas

end LongTail

namespace SixTail

variable {L : LongTail} {D R κ₀ : ℝ} (H : SixTail L D R κ₀)
include H

/-- **Two Gaussian atoms reach `S > 2√2 - δ` with pulse errors of the order `√δ`.** The real pulses also reach any number of other rungs, and the laser phases wander, for each atom in a way of its own (`d₁`, `d₂`) that may
differ from trial to trial (`ω`). Together this changes the amplitudes by at most the part `offBy C X K Y = (30 K + 20) X (1 + 2X) + 4 C Y`. The square of this part may be up to `δ/50`. The cost of the pulse shapes on the two states has
to be at most `ε₀`, which depends only on `δ`, as in `swept_two_gaussian_chsh_near_max`. -/
theorem swept_two_gaussian_chsh_square (h0 : L.outerSin 0 ≠ 0) (ha : L.scatteringLength ≠ 0) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 5) :
    ∃ ε₀ > (0 : ℝ), ∃ k₀ > (0 : ℝ), ∀ k ∈ Ioo 0 k₀, ∀ (M : TwoMasses) {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (q₁ q₂ x₁ x₂ : Space3) (n₀ n n' : Direction) {w : ℝ},
      0 < w → 2 * w < ‖k • (n' : Space3) - k • (n : Space3)‖ → M.μ₂ • q₁ - M.μ₁ • q₂ = k • (n₀ : Space3) → n ≠ n₀ → n' ≠ n₀ → n ≠ n' → (x₁ ≠ x₂ → w < k) →
      ∃ D₀ > (0 : ℝ), ∃ l₀ > (0 : ℝ), ∀ {l : ℝ} (hl : 0 < l), l₀ < l → ∀ E : PulseErrors,
      E.cost (M.ħ * ‖k • (n' : Space3) - k • (n : Space3)‖ * w / M.total) ≤ ε₀ → E.mismatch ^ 2 ≤ ε₀ → ∀ (χ : ℝ) {r₀ : ℝ}, 0 < r₀ → ∀ T₁ T₂ : ℝ, |T₁ - T₂| < D₀ →
      ∃ η₀ > (0 : ℝ), ∀ η ∈ Ioo 0 η₀, ∃ α : ℝ, ∀ B : BraggBeams,
        (B.sequence M).Fits E χ (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) (Metric.ball (q₁ + q₂) w) r₀ →
        ∀ {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂] {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {C X K Y : ℝ}, 0 ≤ X → X ≤ 1 → offBy C X K Y ^ 2 ≤ δ / 50 →
          (B.flying₁ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₁).Careful r₁ C X K → (B.flying₂ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₂).Careful r₂ C X K →
        ∀ {σ ρ₀ ρ' : ℝ}, B.lasers.mirror₁.duration ≤ σ → B.lasers.mirror₂.duration ≤ σ → ρ₀ ≤ B.lasers.mirror₁.duration + T₁ → ρ₀ ≤ B.lasers.mirror₂.duration + T₂ →
          B.lasers.mirror₁.duration + T₁ + B.lasers.split₁.duration ≤ ρ' → B.lasers.mirror₂.duration + T₂ + B.lasers.split₂.duration ≤ ρ' →
        ∀ {t : ℕ → ℝ}, Tendsto t atTop atTop → ∀ {Φ : ℕ → Space3 → Space3 → ℂ}, (∀ m, IsWaveOfPair M (t m) (fun P => LongTail.flight H.core_lt H.tail_le M.c_pos (t m)
            (((isPairWave_twoAtomsAt (mul_pos hl h₁) (mul_pos hl h₂) M.μ_add q₁ q₂ x₁ x₂).memLp P).toLp (twoAtomsAt (l * s₁) (l * s₂) M.μ₁ M.μ₂ q₁ q₂ x₁ x₂ P))) (Φ m)) →
        ∀ {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] {d₁ d₂ : ℝ → ℕ → Ω → Drift},
          (∀ φ₁ φ₂ m ω, ((d₁ φ₁ m ω).both (d₂ φ₂ m ω)).Within (B.flying₁ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₁) (B.flying₂ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₂) Y) →
        ∀ {a b : ℝ → ℝ → ℕ → Ω → ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)},
          (∀ φ₁ φ₂ m ω, SweptFlight (B.flying₁ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₁) (B.flying₂ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₂) r₁ r₂
            ((d₁ φ₁ m ω).both (d₂ φ₂ m ω)) (t m) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ m ω) (b φ₁ φ₂ m ω)) →
          (∀ φ₁ φ₂ m ω i, a φ₁ φ₂ m ω 0 (rung₂ i) =ᵐ[volume] fun κ =>
            ph (t m * (![0, (B.flying₁ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₁).freq] i.1 +
              ![0, (B.flying₂ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₂).freq] i.2)) *
            nearSelected (k • (n : Space3)) (k • (n' : Space3)) (M.selected (Metric.ball (q₁ + q₂) w) (Metric.ball 0 η)) (Φ m) i κ) →
          (∀ φ₁ φ₂ m ω j, (∀ i, j ≠ rung₂ i) → a φ₁ φ₂ m ω 0 j = 0) →
          (∀ φ₁ φ₂ m i j, AEStronglyMeasurable (fun ω => countIn (bothIn (M.selected (Metric.ball (q₁ + q₂) w) (Metric.ball 0 η))) (b φ₁ φ₂ m ω ρ' (rung₂ (i, j)))) ν) →
          ∀ᶠ m in atTop, 2 * Real.sqrt 2 - δ <
            countCHSH (fun φ₁ φ₂ i j => ∫ ω, countIn (bothIn (M.selected (Metric.ball (q₁ + q₂) w) (Metric.ball 0 η))) (b φ₁ φ₂ m ω ρ' (rung₂ (i, j))) ∂ν)
              α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) := by
  obtain ⟨ε₀, hε₀, k₀, hk₀, hmain⟩ := H.motion_two_gaussian_chsh_cheap h0 ha (show 0 < δ / 5000 by positivity)
  refine ⟨ε₀, hε₀, k₀, hk₀, fun k hk M s₁ s₂ h₁ h₂ q₁ q₂ x₁ x₂ n₀ n n' w hw hw2 hq hn hn' hnn hwk => ?_⟩
  obtain ⟨D₀, hD₀, l₀, hl₀, h3⟩ := hmain k hk M h₁ h₂ q₁ q₂ x₁ x₂ n₀ n n' hw hq hn hn' hnn hwk
  refine ⟨D₀, hD₀, l₀, hl₀, fun {l} hl hlt E hE hE' χ r₀ hr₀ T₁ T₂ hT => ?_⟩
  obtain ⟨η₀, hη₀, h4⟩ := h3 hl hlt E hE hE' χ hr₀ T₁ T₂ hT
  refine ⟨min η₀ ((‖k • (n' : Space3) - k • (n : Space3)‖ - 2 * w) / 2), lt_min hη₀ (by linarith), fun η hη => ?_⟩
  obtain ⟨held, α, hα⟩ := h4 η ⟨hη.1, hη.2.trans_le (min_le_left _ _)⟩
  have hη2 : 2 * (w + η) ≤ ‖k • (n' : Space3) - k • (n : Space3)‖ := by have := hη.2.trans_le (min_le_right _ _); linarith
  refine ⟨α, fun B hB ρ₁ ρ₂ _ _ _ _ r₁ r₂ C X K Y X0 X1 off c₁ c₂ σ ρ₀ ρ' g₁ g₂ j₁ j₂ g₃ g₄ t ht Φ hΦ Ω _ ν _ d₁ d₂ hW a b fly start empty meas => ?_⟩
  have pw := isPairWave_twoAtomsAt (mul_pos hl h₁) (mul_pos hl h₂) M.μ_add q₁ q₂ x₁ x₂
  have hp : k • (n : Space3) ≠ k • (n' : Space3) := fun h => hnn (Subtype.ext (smul_right_injective Space3 hk.1.ne' h))
  have cF : Continuous fun P => (pw.memLp P).toLp (twoAtomsAt (l * s₁) (l * s₂) M.μ₁ M.μ₂ q₁ q₂ x₁ x₂ P) := pw.cont_toLp
  have F2 : Integrable fun P => ‖(pw.memLp P).toLp (twoAtomsAt (l * s₁) (l * s₂) M.μ₁ M.μ₂ q₁ q₂ x₁ x₂ P)‖ ^ 2 := by simpa only [norm_toLp_sq] using pw.sq
  obtain ⟨G, hG⟩ := LongTail.exists_isFinal H.core_lt H.tail_le M cF
  exact LongTail.square_chsh H.core_lt H.tail_le M cF F2 hG B (q₁ + q₂) hp c₁ c₂ X0 X1 hδ hδ' off g₁ g₂ j₁ j₂ g₃ g₄ hη2 held ht hΦ
    (hα B hB (fun κ => ⟨c₁.mirror_le κ, c₁.split_le κ, c₂.mirror_le κ, c₂.split_le κ⟩) g₁ g₂ j₁ j₂ g₃ g₄ ht hΦ) ν hW fly start empty meas

/-- **Two Gaussian atoms on the whole ladders reach `S > 2√2 - δ` with pulse errors of the order `√δ`.** The same as `swept_two_gaussian_chsh_square` for lasers of constant frequency. -/
theorem ladder_two_gaussian_chsh_square (h0 : L.outerSin 0 ≠ 0) (ha : L.scatteringLength ≠ 0) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 5) :
    ∃ ε₀ > (0 : ℝ), ∃ k₀ > (0 : ℝ), ∀ k ∈ Ioo 0 k₀, ∀ (M : TwoMasses) {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (q₁ q₂ x₁ x₂ : Space3) (n₀ n n' : Direction) {w : ℝ},
      0 < w → 2 * w < ‖k • (n' : Space3) - k • (n : Space3)‖ → M.μ₂ • q₁ - M.μ₁ • q₂ = k • (n₀ : Space3) → n ≠ n₀ → n' ≠ n₀ → n ≠ n' → (x₁ ≠ x₂ → w < k) →
      ∃ D₀ > (0 : ℝ), ∃ l₀ > (0 : ℝ), ∀ {l : ℝ} (hl : 0 < l), l₀ < l → ∀ E : PulseErrors,
      E.cost (M.ħ * ‖k • (n' : Space3) - k • (n : Space3)‖ * w / M.total) ≤ ε₀ → E.mismatch ^ 2 ≤ ε₀ → ∀ (χ : ℝ) {r₀ : ℝ}, 0 < r₀ → ∀ T₁ T₂ : ℝ, |T₁ - T₂| < D₀ →
      ∃ η₀ > (0 : ℝ), ∀ η ∈ Ioo 0 η₀, ∃ α : ℝ, ∀ B : BraggBeams,
        (B.sequence M).Fits E χ (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) (Metric.ball (q₁ + q₂) w) r₀ →
        ∀ {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂] {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {C X K : ℝ}, 0 ≤ X → X ≤ 1 → ((30 * K + 20) * X * (1 + 2 * X)) ^ 2 ≤ δ / 50 →
          (B.flying₁ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₁).Careful r₁ C X K → (B.flying₂ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₂).Careful r₂ C X K →
        ∀ {σ ρ₀ ρ' : ℝ}, B.lasers.mirror₁.duration ≤ σ → B.lasers.mirror₂.duration ≤ σ → ρ₀ ≤ B.lasers.mirror₁.duration + T₁ → ρ₀ ≤ B.lasers.mirror₂.duration + T₂ →
          B.lasers.mirror₁.duration + T₁ + B.lasers.split₁.duration ≤ ρ' → B.lasers.mirror₂.duration + T₂ + B.lasers.split₂.duration ≤ ρ' →
        ∀ {t : ℕ → ℝ}, Tendsto t atTop atTop → ∀ {Φ : ℕ → Space3 → Space3 → ℂ}, (∀ m, IsWaveOfPair M (t m) (fun P => LongTail.flight H.core_lt H.tail_le M.c_pos (t m)
            (((isPairWave_twoAtomsAt (mul_pos hl h₁) (mul_pos hl h₂) M.μ_add q₁ q₂ x₁ x₂).memLp P).toLp (twoAtomsAt (l * s₁) (l * s₂) M.μ₁ M.μ₂ q₁ q₂ x₁ x₂ P))) (Φ m)) →
        ∀ {a b : ℝ → ℝ → ℕ → ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)},
          (∀ φ₁ φ₂ m, LadderFlight (B.flying₁ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₁) (B.flying₂ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₂) r₁ r₂
            (t m) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ m) (b φ₁ φ₂ m)) →
          (∀ φ₁ φ₂ m i, a φ₁ φ₂ m 0 (rung₂ i) =ᵐ[volume] fun κ =>
            ph (t m * (![0, (B.flying₁ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₁).freq] i.1 +
              ![0, (B.flying₂ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₂).freq] i.2)) *
            nearSelected (k • (n : Space3)) (k • (n' : Space3)) (M.selected (Metric.ball (q₁ + q₂) w) (Metric.ball 0 η)) (Φ m) i κ) →
          (∀ φ₁ φ₂ m j, (∀ i, j ≠ rung₂ i) → a φ₁ φ₂ m 0 j = 0) →
          ∀ᶠ m in atTop, 2 * Real.sqrt 2 - δ <
            countCHSH (fun φ₁ φ₂ i j => countIn (bothIn (M.selected (Metric.ball (q₁ + q₂) w) (Metric.ball 0 η))) (b φ₁ φ₂ m ρ' (rung₂ (i, j))))
              α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) := by
  obtain ⟨ε₀, hε₀, k₀, hk₀, h1⟩ := H.swept_two_gaussian_chsh_square h0 ha hδ hδ'
  refine ⟨ε₀, hε₀, k₀, hk₀, fun k hk M s₁ s₂ h₁ h₂ q₁ q₂ x₁ x₂ n₀ n n' w hw hw2 hq hn hn' hnn hwk => ?_⟩
  obtain ⟨D₀, hD₀, l₀, hl₀, h2⟩ := h1 k hk M h₁ h₂ q₁ q₂ x₁ x₂ n₀ n n' hw hw2 hq hn hn' hnn hwk
  refine ⟨D₀, hD₀, l₀, hl₀, fun {l} hl hlt E hE hE' χ r₀ hr₀ T₁ T₂ hT => ?_⟩
  obtain ⟨η₀, hη₀, h3⟩ := h2 hl hlt E hE hE' χ hr₀ T₁ T₂ hT
  refine ⟨η₀, hη₀, fun η hη => ?_⟩
  obtain ⟨α, h4⟩ := h3 η hη
  refine ⟨α, fun B hB ρ₁ ρ₂ _ _ _ _ r₁ r₂ C X K X0 X1 hKX c₁ c₂ σ ρ₀ ρ' g₁ g₂ j₁ j₂ g₃ g₄ t ht Φ hΦ a b fly start empty => ?_⟩
  have area : ∀ (P : PulseShape) s₀, wanderArea P s₀ (fun _ => 0) ≤ 0 := fun P s₀ => by simp [wanderArea]
  have zero : ∀ φ₁ φ₂ m, SweptFlight (B.flying₁ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₁) (B.flying₂ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₂) r₁ r₂
      (Drift.both ⟨fun _ => 0, fun _ => 0⟩ ⟨fun _ => 0, fun _ => 0⟩) (t m) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ m) (b φ₁ φ₂ m) := fun φ₁ φ₂ m => by
    refine ⟨?_, ?_, (fly φ₁ φ₂ m).flight⟩
    · simp only [Drift.both, FlyingAtom.mirrorSwept, swept_zero]; exact (fly φ₁ φ₂ m).mirror
    · simp only [Drift.both, FlyingAtom.splitSwept, swept_zero]; exact (fly φ₁ φ₂ m).split
  have k := h4 B hB (Y := 0) X0 X1 (by simpa [offBy] using hKX) c₁ c₂ g₁ g₂ j₁ j₂ g₃ g₄ ht hΦ (Measure.dirac ()) (d₁ := fun _ _ _ => ⟨fun _ => 0, fun _ => 0⟩) (d₂ := fun _ _ _ => ⟨fun _ => 0, fun _ => 0⟩)
    (fun _ _ _ _ => ⟨⟨continuous_const, continuous_const, continuous_const, continuous_const⟩, area _ _, area _ _, area _ _, area _ _⟩) (a := fun φ₁ φ₂ m _ => a φ₁ φ₂ m) (b := fun φ₁ φ₂ m _ => b φ₁ φ₂ m)
    (fun φ₁ φ₂ m _ => zero φ₁ φ₂ m) (fun φ₁ φ₂ m _ i => start φ₁ φ₂ m i) (fun φ₁ φ₂ m _ j hj => empty φ₁ φ₂ m j hj) (fun _ _ _ _ _ => aestronglyMeasurable_const)
  simpa using k

end SixTail

end PhyslibColdAtoms.Scattering
