/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.HaloDensity

/-!
# How many pairs a trial may hold, for two Gaussian atoms

## Overview

A trial with several pairs also has accidental coincidences, between atoms of different pairs. `DerivedTrials` bounds what they cost by the chance `a` that two such atoms have offsets that fit together, and the chance `p` that a pair is
selected. This file works both out for two Gaussian atoms that collide. The atoms have the widths `l s₁` and `l s₂`.

The start of the pulses is the whole pair, with the atoms that didn't scatter and those that went elsewhere. Nothing is assumed about them.

The result is `a/p ≤ C/l`. So `S` loses at most `C' g/l` when each pair has `g` other pairs in its trial on average. `C'` depends on the energy, the window of total momenta and the ratio of the widths, but not on `l`, on the size of the
selection or on the pulses. **For any number of pairs there are atoms wide enough for `S` near `2√2`.** `C'` comes from the proof as a product of bounds and isn't worked out as a number.

## Key results

* `LongTail.whole_trials_chsh` : `S` from whole trials, for any pair that collides, with the whole pair at the start of the pulses.
* `SixTail.trials_two_gaussian_chsh_square` : **two Gaussian atoms reach `S > 2√2 - δ - ε - C' g/l` from whole trials.**

## Hypotheses

Those of `SquareBell`, uniformly continuous beams, and pairs that are independent of each other. The window of total momenta is so narrow that no selected atom can have a momentum of the beam.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate ENNReal

variable {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂] {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ}

namespace LongTail

variable {L : LongTail} {D R : ℝ} (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6) (M : TwoMasses)
  {F : Space3 → SquareIntegrable} (hF : Continuous F) (hF2 : Integrable fun P => ‖F P‖ ^ 2) {G : Space3 → Space3 → ℂ} (hG : IsFinal hR hD M F G)
include hF hF2 hG

/-- **`S` of colliding pairs from whole trials, with real pulses.** The same as `square_chsh`, with several pairs in each trial. `χ` is the wave of the whole pair at the start of the pulses. `S` loses at most `10 g a / p` to the
accidental coincidences. `p` is the chance that a pair is selected, and `a` the chance that two atoms of different pairs have offsets that fit together, both long after the collision and before the pulses. -/
theorem whole_trials_chsh (B : BraggBeams) (uB : B.Uniform) {C X K Y : ℝ} (P₀ : Space3) {p p' : Space3} (hp : p ≠ p') {T₁ T₂ σ ρ₀ ρ' : ℝ} (c₁ : (B.flying₁ M P₀ p p' T₁).Careful r₁ C X K)
    (c₂ : (B.flying₂ M P₀ p p' T₂).Careful r₂ C X K) (X0 : 0 ≤ X) (X1 : X ≤ 1) (Y0 : 0 ≤ Y) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 5) (off : offBy C X K Y ^ 2 ≤ δ / 50)
    (g₁ : B.lasers.mirror₁.duration ≤ σ) (g₂ : B.lasers.mirror₂.duration ≤ σ)
    (j₁ : ρ₀ ≤ B.lasers.mirror₁.duration + T₁) (j₂ : ρ₀ ≤ B.lasers.mirror₂.duration + T₂) (g₃ : B.lasers.mirror₁.duration + T₁ + B.lasers.split₁.duration ≤ ρ')
    (g₄ : B.lasers.mirror₂.duration + T₂ + B.lasers.split₂.duration ≤ ρ') {w η : ℝ} (hw : 0 < w) (hη2 : 2 * (w + η) ≤ ‖p' - p‖) (mE : MeasurableSet (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)))
    {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (hf : f = fun i => (memLp_near_final hR hD M hF2 hG p p' mE i).toLp _)
    (offD : ∀ i, ∀ᵐ κ, κ ∉ bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) → f i κ = 0) (f0 : 0 < sizeOf₂ f) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    {Φ : ℕ → Space3 → Space3 → ℂ} (hΦ : ∀ n, IsWaveOfPair M (t n) (fun P => flight hR hD M.c_pos (t n) (F P)) (Φ n)) {a₀ a₁ b₀ b₁ : ℝ}
    (two : ∀ {a b : ℝ → ℝ → ℕ → ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)}, (∀ φ₁ φ₂ m, PairFlight (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) (t m) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ m) (b φ₁ φ₂ m)) →
      (∀ φ₁ φ₂ m i, a φ₁ φ₂ m 0 i =ᵐ[volume] fun κ => ph (t m * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) *
        nearSelected p p' (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) (Φ m) i κ) →
      ∀ᶠ m in atTop, 2 * √2 - δ / 5000 < countCHSH (fun φ₁ φ₂ i j => countIn (bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) (b φ₁ φ₂ m ρ' (i, j))) a₀ a₁ b₀ b₁)
    {χ : ℕ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (start : ∀ m i, χ m i =ᵐ[volume] fun κ => ph (t m * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) *
      nearSelected p p' (cell M P₀ p p' i) (Φ m) i κ) {ε g : ℝ} (ε0 : 0 < ε) (g0 : 0 ≤ g) :
    ∀ᶠ n in atTop, ∀ {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] {d₁ d₂ : ℝ → Ω → Drift}, (∀ φ₁ φ₂ ω, ((d₁ φ₁ ω).both (d₂ φ₂ ω)).Within (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) Y) →
      ∀ {a b : ℝ → ℝ → Ω → ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)},
      (∀ φ₁ φ₂ ω, SweptFlight (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) r₁ r₂ ((d₁ φ₁ ω).both (d₂ φ₂ ω)) (t n) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ ω) (b φ₁ φ₂ ω)) →
      (∀ φ₁ φ₂ ω, a φ₁ φ₂ ω 0 = extend (χ n)) →
      (∀ φ₁ φ₂ i j, AEStronglyMeasurable (fun ω => countIn (bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) (b φ₁ φ₂ ω ρ' (rung₂ (i, j)))) ν) →
      ∀ ρ : Measure ℕ, meanPairs ρ ≠ 0 → meanPairs ρ ≠ ⊤ → meanOthers ρ ≤ ENNReal.ofReal g * meanPairs ρ → ∀ e₁ e₂ : ℝ≥0∞, e₁ ≠ 0 → e₁ ≠ ⊤ → e₂ ≠ 0 → e₂ ≠ ⊤ →
      2 * √2 - δ - ε - 10 * g * accidental (extend (ρ₁ := ρ₁) (ρ₂ := ρ₂) (wholeFinal hR hD M hF2 hG P₀ p p')) (M.selected (Metric.closedBall P₀ w) (Metric.closedBall 0 η)) /
          (sizeOf₂ f ^ 2 * sizeOf₂ (extend (ρ₁ := ρ₁) (ρ₂ := ρ₂) (wholeFinal hR hD M hF2 hG P₀ p p')) ^ 2) <
        trialS ν ρ e₁ e₂ (fun φ₁ φ₂ ω => pairLaw r₁ r₂ (b φ₁ φ₂ ω ρ')) (rungSet (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) a₀ a₁ b₀ b₁ := by
  have T0 : 0 ≤ σ := B.lasers.mirror₁.duration_nonneg.trans g₁
  have R0 : ρ₀ ≤ ρ' := by linarith [B.lasers.split₁.duration_nonneg]
  have mD := measurableSet_bothIn mE
  obtain ⟨R₁, R₂⟩ := recoil_pos B M (P₀ := P₀) (T₁ := T₁) (T₂ := T₂) hp
  have Q : Sequence (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) r₁ r₂ C X K Y σ ρ₀ ρ'
      (bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) :=
    ⟨⟨hp, fun h => hp (neg_injective h), fun κ => ⟨c₁.mirror_le κ, c₁.split_le κ, c₂.mirror_le κ, c₂.split_le κ⟩, g₁, g₂, j₁, j₂, g₃, g₄⟩, c₁, c₂, R₁, R₂, X0, X1, Y0, fun κ hκ => window_detuning B M hη2 hκ⟩
  obtain ⟨ψ, rest, R', split, startψ, hR', whole⟩ := whole_settles (ρ₁ := ρ₁) (ρ₂ := ρ₂) hR hD M hF hF2 hG B P₀ p p' T₁ T₂ hw hη2 mE hf ht hΦ start
  have lim : Tendsto (fun n => ‖ψ n - freeStart (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) (t n) f‖) atTop (𝓝 0) := tendsto_start hR hD M hF hF2 hG B P₀ p p' T₁ T₂ (fun _ => mE) ht hΦ (a₀ := ψ) startψ hf
  choose a₂ b₂ fly₂ first using fun φ₁ φ₂ m => exists_pairFlight (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) Q.time.beam (t m) T0 R0 φ₁ φ₂ (ψ m)
  have best := model_best Q.time mD offD f0 ht fly₂ (fun φ₁ φ₂ => by simpa only [first] using lim) (two fly₂ fun φ₁ φ₂ m i => by rw [first]; exact startψ m i)
  have key := eventually_trials Q ⟨uB.mirror₁, uB.mirror₂, uB.split₁, uB.split₂⟩ mE (isCompact_selected M P₀ w η) (selected_mono M P₀ w η) offD f0 hδ hδ' off best ht lim hR' ε0 g0
  simp only [← split, whole] at key
  exact key

end LongTail

namespace SixTail

variable {L : LongTail} {D R κ₀ : ℝ} (H : SixTail L D R κ₀)
include H

omit [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂] in
/-- **Two Gaussian atoms reach `S > 2√2 - δ - ε - C' g/l` from whole trials with real pulses.** Each trial holds any number of independent pairs, with the distribution `ρ`. All of them obey the equation of motion in the same laser beams, whose
phases wander, for each kind of atom in a way of its own that may differ from trial to trial (`ω`). The detectors register an atom with the probability `e₁` or `e₂`, and `S` comes from the mean numbers of coincidences, the accidental ones
between atoms of different pairs included. The pulses change the amplitudes by at most the part `offBy C X K Y`, whose square may be up to `δ/50`.

The pulses start with the whole pair `χ'` after the collision. `g` bounds the mean of `n(n - 1)` divided by the mean of `n`, the mean number of other pairs that a pair has in its trial. `l` gives the widths `l s₁` and `l s₂` of the atoms, and `C'`
doesn't depend on `l`, on the size `η` of the selection or on the pulses. -/
theorem trials_two_gaussian_chsh_square (h0 : L.outerSin 0 ≠ 0) (ha : L.scatteringLength ≠ 0) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 5) :
    ∃ ε₀ > (0 : ℝ), ∃ k₀ > (0 : ℝ), ∀ k ∈ Ioo 0 k₀, ∀ (M : TwoMasses) {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (q₁ q₂ x₁ x₂ : Space3) (n₀ n n' : Direction) {w : ℝ},
      0 < w → 2 * w < ‖k • (n' : Space3) - k • (n : Space3)‖ → M.μ₂ • q₁ - M.μ₁ • q₂ = k • (n₀ : Space3) → w < ‖k • (n : Space3) - k • (n₀ : Space3)‖ → w < ‖k • (n' : Space3) - k • (n₀ : Space3)‖ → (x₁ ≠ x₂ → w < k) →
      ∃ C' : ℝ, 0 ≤ C' ∧ ∃ D₀ > (0 : ℝ), ∃ l₀ > (0 : ℝ), ∀ {l : ℝ} (hl : 0 < l), l₀ < l → ∀ E : PulseErrors,
      E.cost (M.ħ * ‖k • (n' : Space3) - k • (n : Space3)‖ * w / M.total) ≤ ε₀ → E.mismatch ^ 2 ≤ ε₀ → ∀ (χ : ℝ) {r₀ : ℝ}, 0 < r₀ → ∀ T₁ T₂ : ℝ, |T₁ - T₂| < D₀ →
      ∃ η₀ > (0 : ℝ), ∀ η ∈ Ioo 0 η₀, ∃ α : ℝ, ∀ ε > (0 : ℝ), ∀ g ≥ (0 : ℝ), ∀ B : BraggBeams, B.Uniform →
        (B.sequence M).Fits E χ (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) (Metric.ball (q₁ + q₂) w) r₀ →
        ∀ {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂] {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {C X K Y : ℝ}, 0 ≤ X → X ≤ 1 → 0 ≤ Y → offBy C X K Y ^ 2 ≤ δ / 50 →
          (B.flying₁ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₁).Careful r₁ C X K → (B.flying₂ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₂).Careful r₂ C X K →
        ∀ {σ ρ₀ ρ' : ℝ}, B.lasers.mirror₁.duration ≤ σ → B.lasers.mirror₂.duration ≤ σ → ρ₀ ≤ B.lasers.mirror₁.duration + T₁ → ρ₀ ≤ B.lasers.mirror₂.duration + T₂ →
          B.lasers.mirror₁.duration + T₁ + B.lasers.split₁.duration ≤ ρ' → B.lasers.mirror₂.duration + T₂ + B.lasers.split₂.duration ≤ ρ' →
        ∀ {t : ℕ → ℝ}, Tendsto t atTop atTop → ∀ {Φ : ℕ → Space3 → Space3 → ℂ}, (∀ m, IsWaveOfPair M (t m) (fun P => LongTail.flight H.core_lt H.tail_le M.c_pos (t m)
            (((isPairWave_twoAtomsAt (mul_pos hl h₁) (mul_pos hl h₂) M.μ_add q₁ q₂ x₁ x₂).memLp P).toLp (twoAtomsAt (l * s₁) (l * s₂) M.μ₁ M.μ₂ q₁ q₂ x₁ x₂ P))) (Φ m)) →
        ∀ {χ' : ℕ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)}, (∀ m i, χ' m i =ᵐ[volume] fun κ =>
            ph (t m * (![0, (B.flying₁ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₁).freq] i.1 +
              ![0, (B.flying₂ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₂).freq] i.2)) *
            nearSelected (k • (n : Space3)) (k • (n' : Space3)) (cell M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) i) (Φ m) i κ) →
        ∀ᶠ m in atTop, ∀ {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] {d₁ d₂ : ℝ → Ω → Drift},
          (∀ φ₁ φ₂ ω, ((d₁ φ₁ ω).both (d₂ φ₂ ω)).Within (B.flying₁ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₁) (B.flying₂ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₂) Y) →
          ∀ {a b : ℝ → ℝ → Ω → ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)},
          (∀ φ₁ φ₂ ω, SweptFlight (B.flying₁ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₁) (B.flying₂ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₂) r₁ r₂
            ((d₁ φ₁ ω).both (d₂ φ₂ ω)) (t m) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ ω) (b φ₁ φ₂ ω)) → (∀ φ₁ φ₂ ω, a φ₁ φ₂ ω 0 = extend (χ' m)) →
          (∀ φ₁ φ₂ i j, AEStronglyMeasurable (fun ω => countIn (bothIn (M.selected (Metric.ball (q₁ + q₂) w) (Metric.ball 0 η))) (b φ₁ φ₂ ω ρ' (rung₂ (i, j)))) ν) →
          ∀ ρ : Measure ℕ, meanPairs ρ ≠ 0 → meanPairs ρ ≠ ⊤ → meanOthers ρ ≤ ENNReal.ofReal g * meanPairs ρ → ∀ e₁ e₂ : ℝ≥0∞, e₁ ≠ 0 → e₁ ≠ ⊤ → e₂ ≠ 0 → e₂ ≠ ⊤ →
          2 * √2 - δ - ε - C' * g / l <
            trialS ν ρ e₁ e₂ (fun φ₁ φ₂ ω => pairLaw r₁ r₂ (b φ₁ φ₂ ω ρ')) (rungSet (M.selected (Metric.ball (q₁ + q₂) w) (Metric.ball 0 η)))
            α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) := by
  obtain ⟨ε₀, hε₀, k₁, hk₁, hmain⟩ := H.motion_two_gaussian_chsh_cheap h0 ha (show 0 < δ / 5000 by positivity)
  obtain ⟨k₂, hk₂, hacc⟩ := H.exists_accidental_le h0 ha
  refine ⟨ε₀, hε₀, min k₁ k₂, lt_min hk₁ hk₂, fun k hk M s₁ s₂ h₁ h₂ q₁ q₂ x₁ x₂ n₀ n n' w hw hw2 hq hn hn' hwk => ?_⟩
  have ne : ∀ {m : Direction}, w < ‖k • (m : Space3) - k • (n₀ : Space3)‖ → m ≠ n₀ := fun {m} h h' => by rw [h', sub_self, norm_zero] at h; linarith
  have hnn : n ≠ n' := fun h => by rw [h, sub_self, norm_zero] at hw2; linarith
  obtain ⟨D₀, hD₀, l₁, hl₁, h3⟩ := hmain k ⟨hk.1, hk.2.trans_le (min_le_left _ _)⟩ M h₁ h₂ q₁ q₂ x₁ x₂ n₀ n n' hw hq (ne hn) (ne hn') hnn hwk
  obtain ⟨C₀, C00, l₂, hl₂, h5⟩ := hacc k ⟨hk.1, hk.2.trans_le (min_le_right _ _)⟩ M h₁ h₂ q₁ q₂ x₁ x₂ n₀ n n' hw hq hn hn' hwk
  refine ⟨10 * C₀, by positivity, D₀, hD₀, max l₁ l₂, lt_max_of_lt_left hl₁, fun {l} hl hlt E hE hE' χ r₀ hr₀ T₁ T₂ hT => ?_⟩
  obtain ⟨η₁, hη₁, h4⟩ := h3 hl ((le_max_left _ _).trans_lt hlt) E hE hE' χ hr₀ T₁ T₂ hT
  obtain ⟨η₂, hη₂, h6⟩ := h5 hl ((le_max_right _ _).trans_lt hlt)
  refine ⟨min (min η₁ η₂) ((‖k • (n' : Space3) - k • (n : Space3)‖ - 2 * w) / 2), lt_min (lt_min hη₁ hη₂) (by linarith), fun η hη => ?_⟩
  have hη' := hη.2.trans_le (min_le_left _ _)
  obtain ⟨held, α, hα⟩ := h4 η ⟨hη.1, hη'.trans_le (min_le_left _ _)⟩
  have hη2 : 2 * (w + η) ≤ ‖k • (n' : Space3) - k • (n : Space3)‖ := by have := hη.2.trans_le (min_le_right _ _); linarith
  have pw := isPairWave_twoAtomsAt (mul_pos hl h₁) (mul_pos hl h₂) M.μ_add q₁ q₂ x₁ x₂
  have hp : k • (n : Space3) ≠ k • (n' : Space3) := fun h => hnn (Subtype.ext (smul_right_injective Space3 hk.1.ne' h))
  have cF : Continuous fun P => (pw.memLp P).toLp (twoAtomsAt (l * s₁) (l * s₂) M.μ₁ M.μ₂ q₁ q₂ x₁ x₂ P) := pw.cont_toLp
  have F2 : Integrable fun P => ‖(pw.memLp P).toLp (twoAtomsAt (l * s₁) (l * s₂) M.μ₁ M.μ₂ q₁ q₂ x₁ x₂ P)‖ ^ 2 := by simpa only [norm_toLp_sq] using pw.sq
  obtain ⟨G, hG⟩ := LongTail.exists_isFinal H.core_lt H.tail_le M cF
  have mE := measurableSet_selected M (measurableSet_ball (x := q₁ + q₂) (ε := w)) (measurableSet_ball (x := (0 : Space3)) (ε := η))
  obtain ⟨f, hf, offD, f0⟩ := LongTail.exists_final H.core_lt H.tail_le M F2 hG (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) held mE
  refine ⟨α, fun ε hε g g0 B uB hB ρ₁ ρ₂ _ _ _ _ r₁ r₂ C X K Y X0 X1 Y0 off c₁ c₂ σ ρ₀ ρ' g₁ g₂ j₁ j₂ g₃ g₄ t ht Φ hΦ χ' start => ?_⟩
  have key := LongTail.whole_trials_chsh H.core_lt H.tail_le M cF F2 hG B uB (q₁ + q₂) hp c₁ c₂ X0 X1 Y0 hδ hδ' off g₁ g₂ j₁ j₂ g₃ g₄ hw hη2 mE hf offD f0 ht hΦ
    (hα B hB (fun κ => ⟨c₁.mirror_le κ, c₁.split_le κ, c₂.mirror_le κ, c₂.split_le κ⟩) g₁ g₂ j₁ j₂ g₃ g₄ ht hΦ) start hε g0
  have few := h6 η ⟨hη.1, hη'.trans_le (min_le_right _ _)⟩ rfl F2 hG mE hf (ρ₁ := ρ₁) (ρ₂ := ρ₂)
  have few' : 10 * g * accidental (extend (ρ₁ := ρ₁) (ρ₂ := ρ₂) (LongTail.wholeFinal H.core_lt H.tail_le M F2 hG (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)))) (M.selected (Metric.closedBall (q₁ + q₂) w) (Metric.closedBall 0 η)) /
      (sizeOf₂ f ^ 2 * sizeOf₂ (extend (ρ₁ := ρ₁) (ρ₂ := ρ₂) (LongTail.wholeFinal H.core_lt H.tail_le M F2 hG (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)))) ^ 2) ≤ 10 * C₀ * g / l := by
    refine div_le_of_le_mul₀ (by positivity) (by positivity) ((mul_le_mul_of_nonneg_left few (by positivity)).trans (le_of_eq (by ring)))
  filter_upwards [key] with m hm Ω _ ν _ d₁ d₂ hd a b fly first ms ρ m0 mt others e₁ e₂ e10 e1t e20 e2t
  exact (sub_le_sub_left few' _).trans_lt (hm ν hd fly first ms ρ m0 mt others e₁ e₂ e10 e1t e20 e2t)

end SixTail

end PhyslibColdAtoms.Scattering
