/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.LadderPairBell
import PhyslibColdAtoms.Scattering.MotionBell

/-!
# `S > 2√2 - δ` with pulses that reach every rung of the ladder

## Overview

`MotionBell` derives `S > 2√2 - δ` for two Gaussian atoms from the equation of motion in the laser beams, with two momentum states for each atom and pulse. Here each pulse reaches any finite number of rungs of
the ladder of momentum states. What the atoms that go astray cost in `S` is at most `240 K X (1 + 2X)`, with the stray amplitude `X` of one pulse and its largest strength times its duration `K`.

## Key results

* `window_detuning` : the Doppler shifts are below the recoil frequencies for a window of the total momentum that is narrower than half of `‖p' - p‖`.
* `LongTail.exists_two_states` : **`S` on the ladders is close to the `S` of a flight with two states** and the same start.
* `SixTail.ladder_two_gaussian_chsh_stable` : the next result for all trials whose amplitudes are a little off from those on the ladders. `SweptBell` uses it for lasers with a phase that wanders.
* `SixTail.ladder_two_gaussian_chsh_near_max` : **two Gaussian atoms reach `S > 2√2 - δ` also when the pulses drive every rung**, if they cost little and are gentle. `GentleBeams` shows that such
  pulses exist.

## Hypotheses

Those of `MotionBell` without the one on two momentum states. Each step of a ladder has the same strength, the pairs start the pulses in the two states of each atom, and only atoms that are found in these two
states count. The number of further rungs is finite and doesn't enter the bounds. `SweptBell` lets the laser frequency
change during a pulse.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate ENNReal

/-! ## A. The window -/

section Window

variable (B : BraggBeams) (M : TwoMasses) {P₀ p p' : Space3} {T₁ T₂ : ℝ}

lemma flying₁_recoil : (B.flying₁ M P₀ p p' T₁).recoil = M.ħ / (2 * M.m₁) * ‖p' - p‖ ^ 2 := rfl

lemma flying₂_recoil : (B.flying₂ M P₀ p p' T₂).recoil = M.ħ / (2 * M.m₂) * ‖p' - p‖ ^ 2 := by
  change M.ħ / (2 * M.m₂) * ‖-p' - -p‖ ^ 2 = _
  rw [neg_sub_neg, norm_sub_rev]

/-- The recoil frequencies are positive. -/
lemma recoil_pos (hp : p ≠ p') : 0 < (B.flying₁ M P₀ p p' T₁).recoil ∧ 0 < (B.flying₂ M P₀ p p' T₂).recoil := by
  have := M.ħ_pos; have := M.m₁_pos; have := M.m₂_pos
  have : 0 < ‖p' - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hp.symm)
  rw [flying₁_recoil, flying₂_recoil]
  constructor <;> positivity

/-- **The Doppler shifts in the window are smaller than the recoil frequencies**, for a window that is narrower than half of the momentum that the lasers give. -/
lemma window_detuning {w η : ℝ} (h : 2 * (w + η) ≤ ‖p' - p‖) {κ : Both Space3 Space3} (hκ : κ ∈ bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) :
    |(B.flying₁ M P₀ p p' T₁).detuning κ.fst| ≤ (B.flying₁ M P₀ p p' T₁).recoil ∧ |(B.flying₂ M P₀ p p' T₂).detuning κ.snd| ≤ (B.flying₂ M P₀ p p' T₂).recoil := by
  obtain ⟨h1, h2⟩ : κ.fst + κ.snd ∈ Metric.ball P₀ w ∧ M.μ₂ • κ.fst - M.μ₁ • κ.snd ∈ Metric.ball 0 η := hκ
  rw [Metric.mem_ball, dist_eq_norm] at h1
  rw [mem_ball_zero_iff] at h2
  have m₁ : 0 < M.μ₁ := div_pos M.m₁_pos M.total_pos
  have m₂ : 0 < M.μ₂ := div_pos M.m₂_pos M.total_pos
  have hm := M.μ_add
  have hm' : M.μ₂ = 1 - M.μ₁ := by linarith
  have ħ0 := M.ħ_pos; have M1 := M.m₁_pos; have M2 := M.m₂_pos
  have part : ∀ {μ : ℝ}, 0 < μ → μ ≤ 1 → ∀ {v : Space3}, ‖v‖ < η → ‖μ • (κ.fst + κ.snd - P₀) + v‖ ≤ w + η := fun {μ} h0 h1' v hv => by
    refine (norm_add_le _ _).trans (add_le_add ?_ hv.le)
    rw [norm_smul, Real.norm_of_nonneg h0.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) h1').trans h1.le
  have num : ∀ {m : ℝ} {v : Space3}, 0 < m → ‖v‖ ≤ w + η → M.ħ / m * |⟪p' - p, v⟫_ℝ| ≤ M.ħ / (2 * m) * ‖p' - p‖ ^ 2 := fun {m v} m0 hv => by
    have k := (abs_real_inner_le_norm (p' - p) v).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
    have k2 := mul_le_mul_of_nonneg_left h (norm_nonneg (p' - p))
    calc _ ≤ M.ħ / m * (‖p' - p‖ ^ 2 / 2) := by gcongr; linarith
      _ = _ := by field_simp
  constructor
  · rw [B.flying₁_detuning, flying₁_recoil, TwoMasses.doppler₁, abs_neg, abs_mul, abs_of_pos (div_pos ħ0 M1)]
    refine num M1 ?_
    rw [show M.μ₁ • (0 - P₀) + κ.fst = M.μ₁ • (κ.fst + κ.snd - P₀) + (M.μ₂ • κ.fst - M.μ₁ • κ.snd) by rw [hm']; module]
    exact part m₁ (by linarith) h2
  · rw [B.flying₂_detuning, flying₂_recoil]
    beta_reduce
    rw [TwoMasses.doppler₂, abs_mul, abs_of_pos (div_pos ħ0 M2)]
    refine num M2 ?_
    rw [show M.μ₂ • (0 - P₀) - -κ.snd = M.μ₂ • (κ.fst + κ.snd - P₀) + -(M.μ₂ • κ.fst - M.μ₁ • κ.snd) by rw [hm']; module]
    exact part m₂ (by linarith) (by rwa [norm_neg])

end Window

/-! ## B. `S` on the ladders and on the two states -/

namespace LongTail

variable {L : LongTail} {D R : ℝ} (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6) (M : TwoMasses)
  {F : Space3 → SquareIntegrable} (hF : Continuous F) (hF2 : Integrable fun P => ‖F P‖ ^ 2) {G : Space3 → Space3 → ℂ} (hG : IsFinal hR hD M F G)
  {ρ₁ ρ₂ : Type*} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂] {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ}
include hF hF2 hG

/-- **`S` changes little when the pulses reach all rungs.** The amplitudes `a`, `b` on the ladders start in the two states of each atom, as the wave of the colliding pair. Then there is a flight `b₂` with
the same start whose pulses reach only the two states, and long after the collision the two values of `S` differ by less than any `ζ > 8x` with `x = 30 K X (1 + 2X)`. The same holds with `ζ > 8(x + y)` for the
mean counts of trials `ω` with other amplitudes `g`, each off by at most the part `y` from those on the ladders. -/
theorem exists_two_states (B : BraggBeams) {C X K : ℝ} (P₀ : Space3) {p p' : Space3} (hp : p ≠ p') {T₁ T₂ σ ρ₀ ρ' : ℝ} (c₁ : (B.flying₁ M P₀ p p' T₁).Careful r₁ C X K)
    (c₂ : (B.flying₂ M P₀ p p' T₂).Careful r₂ C X K) (X0 : 0 ≤ X) (X1 : X ≤ 1) (h₁ : B.lasers.mirror₁.duration ≤ σ) (h₂ : B.lasers.mirror₂.duration ≤ σ)
    (j₁ : ρ₀ ≤ B.lasers.mirror₁.duration + T₁) (j₂ : ρ₀ ≤ B.lasers.mirror₂.duration + T₂) (k₁ : B.lasers.mirror₁.duration + T₁ + B.lasers.split₁.duration ≤ ρ')
    (k₂ : B.lasers.mirror₂.duration + T₂ + B.lasers.split₂.duration ≤ ρ') {w η : ℝ} (hw : 2 * (w + η) ≤ ‖p' - p‖)
    (held : 0 < ∫ P in Metric.ball P₀ w, selWeight p p' (Metric.ball 0 η) (scatteringOperator hR hD (F P))) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    {Φ : ℕ → Space3 → Space3 → ℂ} (hΦ : ∀ n, IsWaveOfPair M (t n) (fun P => flight hR hD M.c_pos (t n) (F P)) (Φ n))
    {a b : ℝ → ℝ → ℕ → ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)}
    (fly : ∀ φ₁ φ₂ n, LadderFlight (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) r₁ r₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ n) (b φ₁ φ₂ n))
    (start : ∀ φ₁ φ₂ n i, a φ₁ φ₂ n 0 (rung₂ i) =ᵐ[volume] fun κ => ph (t n * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) *
      nearSelected p p' (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) (Φ n) i κ) (empty : ∀ φ₁ φ₂ n j, (∀ i, j ≠ rung₂ i) → a φ₁ φ₂ n 0 j = 0) :
    ∃ a₂ b₂ : ℝ → ℝ → ℕ → ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3),
      (∀ φ₁ φ₂ n, PairFlight (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) (t n) σ ρ₀ ρ' φ₁ φ₂ (a₂ φ₁ φ₂ n) (b₂ φ₁ φ₂ n)) ∧
      (∀ φ₁ φ₂ n i, a₂ φ₁ φ₂ n 0 i =ᵐ[volume] fun κ => ph (t n * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) *
        nearSelected p p' (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) (Φ n) i κ) ∧
      ∀ a₀ a₁ b₀ b₁ ζ y : ℝ, 0 ≤ y → 8 * (30 * (K * X) * (1 + 2 * X) + y) < ζ → ∀ᶠ n in atTop, ∀ {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
        (g : ℝ → ℝ → Ω → Fin 2 × Fin 2 → Packet (Both Space3 Space3)), (∀ φ₁ φ₂ ω, sizeOf₂ (fun i => g φ₁ φ₂ ω i - b φ₁ φ₂ n ρ' (rung₂ i)) ≤ y * sizeOf₂ (a φ₁ φ₂ n 0)) →
        (∀ φ₁ φ₂ i j, AEStronglyMeasurable (fun ω => counts (bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) (g φ₁ φ₂ ω) i j) ν) →
        |countCHSH (fun φ₁ φ₂ i j => ∫ ω, counts (bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) (g φ₁ φ₂ ω) i j ∂ν) a₀ a₁ b₀ b₁ -
          countCHSH (fun φ₁ φ₂ => counts (bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) (b₂ φ₁ φ₂ n ρ')) a₀ a₁ b₀ b₁| < ζ := by
  have T0 : 0 ≤ σ := B.lasers.mirror₁.duration_nonneg.trans h₁
  have R0 : ρ₀ ≤ ρ' := by linarith [B.lasers.split₁.duration_nonneg]
  have hW : MeasurableSet (Metric.ball P₀ w) := measurableSet_ball
  have hV : MeasurableSet (Metric.ball (0 : Space3) η) := measurableSet_ball
  have mE := measurableSet_selected M hW hV
  have mD := measurableSet_bothIn mE
  choose a₂ b₂ g g0 using fun φ₁ φ₂ n => exists_pairFlight (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂)
    (fun κ => ⟨c₁.mirror_le κ, c₁.split_le κ, c₂.mirror_le κ, c₂.split_le κ⟩) (t n) T0 R0 φ₁ φ₂ (fun i => a φ₁ φ₂ n 0 (rung₂ i))
  have start₂ : ∀ φ₁ φ₂ n i, a₂ φ₁ φ₂ n 0 i =ᵐ[volume] fun κ => ph (t n * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) *
      nearSelected p p' (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) (Φ n) i κ := fun φ₁ φ₂ n i => by rw [g0]; exact start φ₁ φ₂ n i
  refine ⟨a₂, b₂, g, start₂, fun a₀ a₁ b₀ b₁ ζ y y0 hζ => ?_⟩
  obtain ⟨f, hf⟩ : ∃ f : Fin 2 × Fin 2 → Packet (Both Space3 Space3), f = fun i => (memLp_near_final hR hD M hF2 hG p p' mE i).toLp _ := ⟨_, rfl⟩
  have fG : ∀ i, f i =ᵐ[volume] nearSelected p p' (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) G i := fun i => by rw [hf]; exact MemLp.coeFn_toLp _
  have off : ∀ i, ∀ᵐ κ, κ ∉ bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) → f i κ = 0 := fun i => by
    filter_upwards [fG i] with κ h hκ
    rw [h]; exact near_of_notMem G i hκ
  have f0 : f ≠ 0 := fun h0 => by
    refine near_final_ne_zero hR hD M hG p p' hW hV held ?_
    refine ae_all_iff.2 fun i => ?_
    filter_upwards [fG i, Lp.coeFn_zero ℂ 2 (volume : Measure (Both Space3 Space3))] with κ h1 h2
    rw [← h1, h0]; exact h2
  obtain ⟨R₁, R₂⟩ := recoil_pos B M (P₀ := P₀) (T₁ := T₁) (T₂ := T₂) hp
  obtain ⟨x, hx⟩ : ∃ x, x = 30 * (K * X) * (1 + 2 * X) := ⟨_, rfl⟩
  rw [← hx] at hζ
  obtain ⟨m, m', gm, -, em⟩ := c₁.mirror
  have x0 : 0 ≤ x := by
    have K0 : 0 ≤ K := le_trans (mul_nonneg ((B.mirror₁.nonneg 0).trans (c₁.mirror_le 0)) (mul_nonneg gm.nonneg B.lasers.mirror₁.duration_nonneg)) em
    rw [hx]; positivity
  obtain ⟨ε, hε, hεζ⟩ : ∃ ε > 0, 8 * (x + ε + y * (1 + ε)) < ζ := by
    have c : Continuous fun ε : ℝ => 8 * (x + ε + y * (1 + ε)) := by fun_prop
    obtain ⟨ε, h1, h2⟩ := ((c.tendsto 0).eventually (gt_mem_nhds (show 8 * (x + 0 + y * (1 + 0)) < ζ by linarith)) |>.filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    exact ⟨ε, h2, h1⟩
  have all : ∀ᶠ n in atTop, ∀ φ₁ ∈ ({a₀, a₁} : Set ℝ), ∀ φ₂ ∈ ({b₀, b₁} : Set ℝ), _ := (Set.toFinite _).eventually_all.2 fun φ₁ _ => (Set.toFinite _).eventually_all.2 fun φ₂ _ =>
    eventually_ladder_near hp (fun h => hp (neg_injective h)) c₁ c₂ R₁ R₂ X0 X1 mD (fun κ hκ => window_detuning B M hw hκ) h₁ h₂ j₁ j₂ k₁ k₂ off f0 ht (fly φ₁ φ₂) (g φ₁ φ₂)
      (fun n => by
        rw [g0]; funext j
        rcases extend_cases (fun i => a φ₁ φ₂ n 0 (rung₂ i)) j with ⟨i, rfl, e⟩ | ⟨hj, e⟩
        · exact e.symm
        · rw [e]; exact empty φ₁ φ₂ n j hj)
      (tendsto_start hR hD M hF hF2 hG B P₀ p p' T₁ T₂ (fun _ => mE) ht hΦ (start₂ φ₁ φ₂) hf) hε
  filter_upwards [all] with n hn Ω _ ν _ g' hg meas
  refine (abs_countCHSH_sub_le (x := x + ε + y * (1 + ε)) fun φ₁ h1 φ₂ h2 => ?_).trans_lt hεζ
  obtain ⟨l0, l1, l2⟩ := hn φ₁ h1 φ₂ h2
  rw [← hx] at l2
  refine abs_mean_corr_sub_le mD (by positivity) l0 (fun ω => ?_) fun i j => meas φ₁ φ₂ i j
  have e : g' φ₁ φ₂ ω - b₂ φ₁ φ₂ n ρ' = (fun i => g' φ₁ φ₂ ω i - b φ₁ φ₂ n ρ' (rung₂ i)) + fun i => b φ₁ φ₂ n ρ' (rung₂ i) - b₂ φ₁ φ₂ n ρ' i := by funext i; simp
  rw [e]
  have l3 := (hg φ₁ φ₂ ω).trans (mul_le_mul_of_nonneg_left l1 y0)
  refine (sizeOf₂_add_le _ _).trans ((add_le_add l3 l2).trans_eq ?_)
  ring

end LongTail

/-! ## C. Two Gaussian atoms -/

namespace SixTail

variable {L : LongTail} {D R κ₀ : ℝ} (H : SixTail L D R κ₀)
include H

/-- **Two Gaussian atoms reach `2√2` also when the pulses drive every rung of the ladder, and small further errors cost little.** For any `δ > 0` there is a bound `ε₀` that depends only on `δ`. The pulses must
cost at most `ε₀` (`E.cost`, `E.mismatch`), and the product of `K`, their largest strength times their duration, and the amplitude `X` that one pulse sends astray must be at most `ε₀`. The amplitudes `g` of
the trials `ω` may be off from those on the ladders by the part `y ≤ ε₀`, and `S` comes from the mean counts. The window for the total momentum is narrower than half of the momentum that the lasers give. The number of
further rungs is any finite number, and doesn't enter the bounds. -/
theorem ladder_two_gaussian_chsh_stable (h0 : L.outerSin 0 ≠ 0) (ha : L.scatteringLength ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε₀ > (0 : ℝ), ∃ k₀ > (0 : ℝ), ∀ k ∈ Ioo 0 k₀, ∀ (M : TwoMasses) {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (q₁ q₂ x₁ x₂ : Space3) (n₀ n n' : Direction) {w : ℝ},
      0 < w → 2 * w < ‖k • (n' : Space3) - k • (n : Space3)‖ → M.μ₂ • q₁ - M.μ₁ • q₂ = k • (n₀ : Space3) → n ≠ n₀ → n' ≠ n₀ → n ≠ n' → (x₁ ≠ x₂ → w < k) →
      ∃ D₀ > (0 : ℝ), ∃ l₀ > (0 : ℝ), ∀ {l : ℝ} (hl : 0 < l), l₀ < l → ∀ E : PulseErrors,
      E.cost (M.ħ * ‖k • (n' : Space3) - k • (n : Space3)‖ * w / M.total) ≤ ε₀ → E.mismatch ^ 2 ≤ ε₀ → ∀ (χ : ℝ) {r₀ : ℝ}, 0 < r₀ → ∀ T₁ T₂ : ℝ, |T₁ - T₂| < D₀ →
      ∃ η₀ > (0 : ℝ), ∀ η ∈ Ioo 0 η₀, ∃ α : ℝ, ∀ B : BraggBeams,
        (B.sequence M).Fits E χ (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) (Metric.ball (q₁ + q₂) w) r₀ →
        ∀ {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂] {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {C X K y : ℝ}, 0 ≤ X → X ≤ 1 → K * X ≤ ε₀ → 0 ≤ y → y ≤ ε₀ →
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
          ∀ᶠ m in atTop, ∀ {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] (g : ℝ → ℝ → Ω → Fin 2 × Fin 2 → Packet (Both Space3 Space3)),
            (∀ φ₁ φ₂ ω, sizeOf₂ (fun i => g φ₁ φ₂ ω i - b φ₁ φ₂ m ρ' (rung₂ i)) ≤ y * sizeOf₂ (a φ₁ φ₂ m 0)) →
            (∀ φ₁ φ₂ i j, AEStronglyMeasurable (fun ω => counts (bothIn (M.selected (Metric.ball (q₁ + q₂) w) (Metric.ball 0 η))) (g φ₁ φ₂ ω) i j) ν) →
            2 * Real.sqrt 2 - δ < countCHSH (fun φ₁ φ₂ i j => ∫ ω, counts (bothIn (M.selected (Metric.ball (q₁ + q₂) w) (Metric.ball 0 η))) (g φ₁ φ₂ ω) i j ∂ν) α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) := by
  obtain ⟨ε₀, hε₀, k₀, hk₀, hmain⟩ := H.motion_two_gaussian_chsh_cheap h0 ha (half_pos hδ)
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min ε₀ (δ / 2000) := ⟨_, rfl⟩
  have e1 : ε ≤ ε₀ := by rw [hε]; exact min_le_left _ _
  have e3 : ε ≤ δ / 2000 := by rw [hε]; exact min_le_right _ _
  refine ⟨ε, by rw [hε]; positivity, k₀, hk₀, fun k hk M s₁ s₂ h₁ h₂ q₁ q₂ x₁ x₂ n₀ n n' w hw hw2 hq hn hn' hnn hwk => ?_⟩
  obtain ⟨D₀, hD₀, l₀, hl₀, h3⟩ := hmain k hk M h₁ h₂ q₁ q₂ x₁ x₂ n₀ n n' hw hq hn hn' hnn hwk
  refine ⟨D₀, hD₀, l₀, hl₀, fun {l} hl hlt E hE hE' χ r₀ hr₀ T₁ T₂ hT => ?_⟩
  obtain ⟨η₀, hη₀, h4⟩ := h3 hl hlt E (hE.trans e1) (hE'.trans e1) χ hr₀ T₁ T₂ hT
  refine ⟨min η₀ ((‖k • (n' : Space3) - k • (n : Space3)‖ - 2 * w) / 2), lt_min hη₀ (by linarith), fun η hη => ?_⟩
  obtain ⟨held, α, hα⟩ := h4 η ⟨hη.1, hη.2.trans_le (min_le_left _ _)⟩
  have hη2 : 2 * (w + η) ≤ ‖k • (n' : Space3) - k • (n : Space3)‖ := by have := hη.2.trans_le (min_le_right _ _); linarith
  refine ⟨α, fun B hB ρ₁ ρ₂ _ _ _ _ r₁ r₂ C X K y X0 X1 hKX y0 hy c₁ c₂ σ ρ₀ ρ' g₁ g₂ j₁ j₂ g₃ g₄ t ht Φ hΦ a b fly start empty => ?_⟩
  have pw := isPairWave_twoAtomsAt (mul_pos hl h₁) (mul_pos hl h₂) M.μ_add q₁ q₂ x₁ x₂
  have hp : k • (n : Space3) ≠ k • (n' : Space3) := fun h => hnn (Subtype.ext (smul_right_injective Space3 hk.1.ne' h))
  have cF : Continuous fun P => (pw.memLp P).toLp (twoAtomsAt (l * s₁) (l * s₂) M.μ₁ M.μ₂ q₁ q₂ x₁ x₂ P) := pw.cont_toLp
  have F2 : Integrable fun P => ‖(pw.memLp P).toLp (twoAtomsAt (l * s₁) (l * s₂) M.μ₁ M.μ₂ q₁ q₂ x₁ x₂ P)‖ ^ 2 := by simpa only [norm_toLp_sq] using pw.sq
  obtain ⟨G, hG⟩ := LongTail.exists_isFinal H.core_lt H.tail_le M cF
  obtain ⟨a₂, b₂, fly₂, start₂, close⟩ := LongTail.exists_two_states H.core_lt H.tail_le M cF F2 hG B (q₁ + q₂) hp c₁ c₂ X0 X1 g₁ g₂ j₁ j₂ g₃ g₄ hη2 held ht hΦ fly start empty
  have near := hα B hB (fun κ => ⟨c₁.mirror_le κ, c₁.split_le κ, c₂.mirror_le κ, c₂.split_le κ⟩) g₁ g₂ j₁ j₂ g₃ g₄ ht hΦ fly₂ start₂
  have K0 : 0 ≤ K * X := by
    obtain ⟨m, m', gm, -, em⟩ := c₁.mirror
    have C0 : 0 ≤ C := (B.mirror₁.nonneg 0).trans (c₁.mirror_le 0)
    exact mul_nonneg (le_trans (mul_nonneg C0 (mul_nonneg gm.nonneg B.lasers.mirror₁.duration_nonneg)) em) X0
  have num : 8 * (30 * (K * X) * (1 + 2 * X) + y) < δ / 2 := by
    have q := mul_le_mul_of_nonneg_left (show 1 + 2 * X ≤ 3 by linarith) (show 0 ≤ 30 * (K * X) by positivity)
    linarith
  filter_upwards [near, close α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) _ y y0 num] with m f1 f2 Ω _ ν _ g hg meas
  have := (abs_lt.1 (f2 ν g hg meas)).1
  have f1' : 2 * Real.sqrt 2 - δ / 2 < countCHSH (fun φ₁ φ₂ => counts (bothIn (M.selected (Metric.ball (q₁ + q₂) w) (Metric.ball 0 η))) (b₂ φ₁ φ₂ m ρ')) α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) := f1
  linarith

/-- **Two Gaussian atoms reach `2√2` also when the pulses drive every rung of the ladder.** For any `δ > 0` there is a bound `ε₀` that depends only on `δ`. The pulses must cost at most `ε₀`
(`E.cost`, `E.mismatch`), and the product of `K`, their largest strength times their duration, and the amplitude `X` that one pulse sends astray must be at most `ε₀`. The window for the total momentum is narrower than half of the
momentum that the lasers give. The number of further rungs is any finite number, and doesn't enter the bounds. -/
theorem ladder_two_gaussian_chsh_near_max (h0 : L.outerSin 0 ≠ 0) (ha : L.scatteringLength ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε₀ > (0 : ℝ), ∃ k₀ > (0 : ℝ), ∀ k ∈ Ioo 0 k₀, ∀ (M : TwoMasses) {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (q₁ q₂ x₁ x₂ : Space3) (n₀ n n' : Direction) {w : ℝ},
      0 < w → 2 * w < ‖k • (n' : Space3) - k • (n : Space3)‖ → M.μ₂ • q₁ - M.μ₁ • q₂ = k • (n₀ : Space3) → n ≠ n₀ → n' ≠ n₀ → n ≠ n' → (x₁ ≠ x₂ → w < k) →
      ∃ D₀ > (0 : ℝ), ∃ l₀ > (0 : ℝ), ∀ {l : ℝ} (hl : 0 < l), l₀ < l → ∀ E : PulseErrors,
      E.cost (M.ħ * ‖k • (n' : Space3) - k • (n : Space3)‖ * w / M.total) ≤ ε₀ → E.mismatch ^ 2 ≤ ε₀ → ∀ (χ : ℝ) {r₀ : ℝ}, 0 < r₀ → ∀ T₁ T₂ : ℝ, |T₁ - T₂| < D₀ →
      ∃ η₀ > (0 : ℝ), ∀ η ∈ Ioo 0 η₀, ∃ α : ℝ, ∀ B : BraggBeams,
        (B.sequence M).Fits E χ (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) (Metric.ball (q₁ + q₂) w) r₀ →
        ∀ {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂] {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {C X K : ℝ}, 0 ≤ X → X ≤ 1 → K * X ≤ ε₀ →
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
  obtain ⟨ε₀, hε₀, k₀, hk₀, h1⟩ := H.ladder_two_gaussian_chsh_stable h0 ha hδ
  refine ⟨ε₀, hε₀, k₀, hk₀, fun k hk M s₁ s₂ h₁ h₂ q₁ q₂ x₁ x₂ n₀ n n' w hw hw2 hq hn hn' hnn hwk => ?_⟩
  obtain ⟨D₀, hD₀, l₀, hl₀, h2⟩ := h1 k hk M h₁ h₂ q₁ q₂ x₁ x₂ n₀ n n' hw hw2 hq hn hn' hnn hwk
  refine ⟨D₀, hD₀, l₀, hl₀, fun {l} hl hlt E hE hE' χ r₀ hr₀ T₁ T₂ hT => ?_⟩
  obtain ⟨η₀, hη₀, h3⟩ := h2 hl hlt E hE hE' χ hr₀ T₁ T₂ hT
  refine ⟨η₀, hη₀, fun η hη => ?_⟩
  obtain ⟨α, h4⟩ := h3 η hη
  refine ⟨α, fun B hB ρ₁ ρ₂ _ _ _ _ r₁ r₂ C X K X0 X1 hKX c₁ c₂ σ ρ₀ ρ' g₁ g₂ j₁ j₂ g₃ g₄ t ht Φ hΦ a b fly start empty => ?_⟩
  filter_upwards [h4 B hB X0 X1 hKX le_rfl hε₀.le c₁ c₂ g₁ g₂ j₁ j₂ g₃ g₄ ht hΦ fly start empty] with m hm
  have k := hm (Measure.dirac ()) (fun φ₁ φ₂ _ i => b φ₁ φ₂ m ρ' (rung₂ i)) (fun φ₁ φ₂ _ => by simp [sizeOf₂]) fun φ₁ φ₂ i j => aestronglyMeasurable_const
  simpa [counts] using k

end SixTail

end PhyslibColdAtoms.Scattering
