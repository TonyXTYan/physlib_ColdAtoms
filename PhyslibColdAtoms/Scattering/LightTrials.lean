/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.ForcedTrials
import PhyslibColdAtoms.Scattering.GaussianTrials
import PhyslibColdAtoms.Scattering.LightBell
import PhyslibColdAtoms.Scattering.LightField

/-!
# Several pairs in a trial, for atoms with excited states in beams of light

## Overview

`LightBell` gets `S` for one pair in each trial. A real cloud gives several pairs at once, and the detectors can't tell which atoms belong together. This file adds these accidental coincidences for atoms with excited states that emit photons,
with the bounded force between the atoms of a pair.

## Key results

* `LightAtom.Even` : the coupling among the excited states and what they go on to has uniformly continuous profiles, `LightAtom.InField.even` : it does for an atom in the quantum field.
* `LongTail.forced_trials_chsh` : `S` from whole trials for any lasers that are near ideal.
* `SixTail.light_trials_two_gaussian_chsh_square` : **two Gaussian atoms with excited states reach `S > 2√2 - δ - ε - C' g/l` from whole trials with several pairs.**

## Hypotheses

Those of `LightBell` except that a trial may have any number of pairs, which are independent of each other and meet the same lasers in all trials, and beams that are uniformly continuous.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate ENNReal

/-! ## A. Light has even beams -/

/-- The square root of a uniformly continuous profile is uniformly continuous. -/
lemma uniformContinuous_sqrt_comp {S : Type*} [PseudoMetricSpace S] {g : S → ℝ} (g0 : ∀ v, 0 ≤ g v) (h : UniformContinuous g) : UniformContinuous fun v => √(g v) := by
  rw [Metric.uniformContinuous_iff] at h ⊢
  intro e he
  obtain ⟨d, d0, hd⟩ := h (e ^ 2) (by positivity)
  refine ⟨d, d0, fun {a b} hab => ?_⟩
  have key : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → |x - y| < e ^ 2 → √x - √y < e := fun x y x0 y0 hxy => by
    have h1 : √x < √y + e := by
      rw [Real.sqrt_lt' (by positivity)]
      nlinarith [Real.sq_sqrt y0, Real.sqrt_nonneg y, (abs_lt.1 hxy).2, mul_nonneg (Real.sqrt_nonneg y) he.le]
    linarith
  have hab' := hd hab
  rw [Real.dist_eq] at hab' ⊢
  exact abs_lt.2 ⟨by linarith [key _ _ (g0 b) (g0 a) (by rwa [abs_sub_comm])], key _ _ (g0 a) (g0 b) hab'⟩

namespace LightAtom

variable {ρ ε : Type} {r : ρ → ℤ} {m : ε → Option ℤ} {A : FlyingAtom}

/-- **The beams of the atom and all that couples the states around it have uniformly continuous profiles.** -/
structure Even (ℓ : LightAtom A r m) : Prop where
  mirror : UniformContinuous A.mirrorBeam.strength
  split : UniformContinuous A.splitBeam.strength
  around : ∀ i j, UniformContinuous (ℓ.around.profile i j)
  around' : ∀ φ i j, UniformContinuous ((ℓ.around' φ).profile i j)

lemma uniformContinuous_mirrorProfile (h : UniformContinuous A.mirrorBeam.strength) : UniformContinuous fun v => √(A.mirrorProfile v) :=
  uniformContinuous_sqrt_comp A.mirrorProfile_nonneg (h.comp (uniformContinuous_const_smul _))

lemma uniformContinuous_splitProfile (h : UniformContinuous A.splitBeam.strength) : UniformContinuous fun v => √(A.splitProfile v) :=
  uniformContinuous_sqrt_comp A.splitProfile_nonneg (by unfold FlyingAtom.splitProfile; exact h.comp (uniformContinuous_const_smul _))

/-- The lasers of light have uniformly continuous profiles when the beams do. -/
lemma uniformContinuous_light {F : LightFields} {φ₁ φ₂ T s₀ : ℝ} {E : Fin 2 ⊕ ρ → Space3 → ℝ} {Q : Lasers ε Space3} {h : Space3 → ℝ} [DecidableEq ρ] [DecidableEq ε] (hQ : ∀ i j, UniformContinuous (Q.profile i j)) (uh : UniformContinuous h)
    (i j : Fin 2 ⊕ (ρ ⊕ ε)) : UniformContinuous ((lightLasers F φ₁ φ₂ E Q r m T s₀ h).profile i j) := by
  have uh' : UniformContinuous fun v => ((h v : ℝ) : ℂ) := Complex.isometry_ofReal.uniformContinuous.comp uh
  rcases i with i | i | i <;> rcases j with j | j | j
  all_goals first | exact hQ i j | exact uh'

/-- **The lasers of an atom in even beams have uniformly continuous profiles.** -/
lemma Beams.uniform [Fintype ρ] [Fintype ε] [DecidableEq ρ] [DecidableEq ε] {ℓ : LightAtom A r m} {D₁ : Set Space3} {B w w' V β Y gM gS : ℝ} (c : ℓ.Beams D₁ B w w' V β Y gM gS) (h : ℓ.Even) : c.lasers.Uniform () :=
  ⟨uniformContinuous_light h.around (uniformContinuous_mirrorProfile h.mirror), fun φ => uniformContinuous_light (h.around' φ) (uniformContinuous_splitProfile h.split)⟩

/-- **An atom in the quantum field has even lasers** when its beams are even. -/
lemma InField.even {X Γ K : Type} [Fintype K] [DecidableEq K] {N : ℕ} {x : X → ℤ} {γ : Γ → ℤ} {M : FieldModes K} {photon : Space3} {ℓ : LightAtom A r (dressedRung (Γ := Γ) (K := K) (N := N) x)} (h : ℓ.InField M γ photon)
    (h₁ : UniformContinuous A.mirrorBeam.strength) (h₂ : UniformContinuous A.splitBeam.strength) : ℓ.Even := by
  obtain ⟨F, F', same, R, e, e', rfl⟩ := h
  have prof : ∀ {G : LightFields} {φ T s₀ D : ℝ} {g : Space3 → ℝ}, UniformContinuous g → ∀ i j, UniformContinuous ((M.around (N := N) x γ G φ 0 T s₀ g A photon D).profile i j) := fun {G φ T s₀ D g} hg i j => by
    have one : ∀ p : Prop, [Decidable p] → UniformContinuous fun v => ((if p then g v else 1 : ℝ) : ℂ) := fun p _ => by
      split_ifs
      · exact Complex.isometry_ofReal.uniformContinuous.comp hg
      · exact uniformContinuous_const
    rcases i with i | i <;> rcases j with j | j
    exacts [uniformContinuous_const, one _, one _, uniformContinuous_const]
  exact ⟨h₁, h₂, prof (uniformContinuous_mirrorProfile h₁), fun φ => prof (uniformContinuous_splitProfile h₂)⟩

end LightAtom

/-- The selected momenta of a window are few enough for the bounds on light. -/
lemma careful_of_beams {ρ₁ ρ₂ ε₁ ε₂ : Type} [Fintype ε₁] [Fintype ε₂] {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {m₁ : ε₁ → Option ℤ} {m₂ : ε₂ → Option ℤ} {B : BraggBeams} {M : TwoMasses} {P₀ p p' : Space3} {T₁ T₂ w η : ℝ} {ℓ₁ : LightAtom (B.flying₁ M P₀ p p' T₁) r₁ m₁}
    {ℓ₂ : LightAtom (B.flying₂ M P₀ p p' T₂) r₂ m₂} {C w₁ w₁' V₁ β₁ Y₁ gM₁ gS₁ w₂ w₂' V₂ β₂ Y₂ gM₂ gS₂ : ℝ} (hp : p ≠ p') (hη2 : 2 * (w + η) ≤ ‖p' - p‖)
    (c₁ : ℓ₁.Beams ((fun κ => κ.fst) '' bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) C w₁ w₁' V₁ β₁ Y₁ gM₁ gS₁)
    (c₂ : ℓ₂.Beams ((fun κ => κ.snd) '' bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) C w₂ w₂' V₂ β₂ Y₂ gM₂ gS₂) :
    ℓ₁.Careful ((fun κ => κ.fst) '' bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) C w₁ w₁' V₁ β₁ Y₁ gM₁ gS₁ ∧
      ℓ₂.Careful ((fun κ => κ.snd) '' bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) C w₂ w₂' V₂ β₂ Y₂ gM₂ gS₂ := by
  have rc := recoil_pos B M (P₀ := P₀) (T₁ := T₁) (T₂ := T₂) hp
  exact ⟨⟨c₁, rc.1, by rintro _ ⟨κ, hκ, rfl⟩; exact (window_detuning B M (T₁ := T₁) (T₂ := T₂) hη2 hκ).1⟩, c₂, rc.2, by rintro _ ⟨κ, hκ, rfl⟩; exact (window_detuning B M (T₁ := T₁) (T₂ := T₂) hη2 hκ).2⟩

variable {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂]

/-! ## B. The colliding pair -/

namespace LongTail

variable {L : LongTail} {D R : ℝ} (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6) (M : TwoMasses)
  {F : Space3 → SquareIntegrable} (hF : Continuous F) (hF2 : Integrable fun P => ‖F P‖ ^ 2) {G : Space3 → Space3 → ℂ} (hG : IsFinal hR hD M F G)
include hF hF2 hG

/-- **`S` of colliding pairs from whole trials, for lasers that are near ideal and with a force between the atoms.** `χ` is the wave of the whole pair at the start of the pulses. The detectors see the label `r₁`, `r₂` of each atom in another state, which may be any.
`S` loses at most `10 g a / p` to the accidental coincidences. `p` is the chance that a pair is selected, and `a` the chance that two atoms of different pairs have offsets that fit together, both long after the collision and before the pulses. -/
theorem forced_trials_chsh (B : BraggBeams) {C B₁ B₂ z : ℝ} (P₀ : Space3) {p p' : Space3} (hp : p ≠ p') {T₁ T₂ σ ρ₀ ρ' : ℝ} {C₁ C₂ : Type} {k₁ : AtomLasers (B.flying₁ M P₀ p p' T₁) ρ₁ C₁ B₁} {k₂ : AtomLasers (B.flying₂ M P₀ p p' T₂) ρ₂ C₂ B₂} (z0 : 0 ≤ z)
    (r₁ : ρ₁ → ℤ) (r₂ : ρ₂ → ℤ) (W : PairForce (Fin 2 ⊕ ρ₁) (Fin 2 ⊕ ρ₂)) {α₁ α₂ : ℝ} (a0 : 0 < α₁) (kin₁ : ∀ i, FlyingAtom.Kinetic₁ α₁ (k₁.energy i)) (kin₂ : ∀ i, FlyingAtom.Kinetic₁ α₂ (k₂.energy i))
    (hC : ∀ κ, (B.flying₁ M P₀ p p' T₁).mirrorBeam.strength κ ≤ C ∧ (B.flying₁ M P₀ p p' T₁).splitBeam.strength κ ≤ C ∧ (B.flying₂ M P₀ p p' T₂).mirrorBeam.strength κ ≤ C ∧
      (B.flying₂ M P₀ p p' T₂).splitBeam.strength κ ≤ C) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 5) (off : z ^ 2 ≤ δ / 60)
    (g₁ : B.lasers.mirror₁.duration ≤ σ) (g₂ : B.lasers.mirror₂.duration ≤ σ)
    (j₁ : ρ₀ ≤ B.lasers.mirror₁.duration + T₁) (j₂ : ρ₀ ≤ B.lasers.mirror₂.duration + T₂) (g₃ : B.lasers.mirror₁.duration + T₁ + B.lasers.split₁.duration ≤ ρ')
    (g₄ : B.lasers.mirror₂.duration + T₂ + B.lasers.split₂.duration ≤ ρ') {w η : ℝ} (hw : 0 < w) (hη2 : 2 * (w + η) ≤ ‖p' - p‖) (N : k₁.Near k₂ (bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) σ ρ₀ ρ' z)
    (held : 0 < ∫ P in Metric.ball P₀ w, selWeight p p' (Metric.ball 0 η) (scatteringOperator hR hD (F P))) (mE : MeasurableSet (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)))
    {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (hf : f = fun i => (memLp_near_final hR hD M hF2 hG p p' mE i).toLp _)
    (offD : ∀ i, ∀ᵐ κ, κ ∉ bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) → f i κ = 0) (f0 : 0 < sizeOf₂ f) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    {Φ : ℕ → Space3 → Space3 → ℂ} (hΦ : ∀ n, IsWaveOfPair M (t n) (fun P => flight hR hD M.c_pos (t n) (F P)) (Φ n)) {a₀ a₁ b₀ b₁ : ℝ}
    (two : ∀ {a b : ℝ → ℝ → ℕ → ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)}, (∀ φ₁ φ₂ m, PairFlight (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) (t m) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ m) (b φ₁ φ₂ m)) →
      (∀ φ₁ φ₂ m i, a φ₁ φ₂ m 0 i =ᵐ[volume] fun κ => ph (t m * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) *
        nearSelected p p' (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) (Φ m) i κ) →
      ∀ᶠ m in atTop, 2 * √2 - δ / 6000 < countCHSH (fun φ₁ φ₂ i j => countIn (bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) (b φ₁ φ₂ m ρ' (i, j))) a₀ a₁ b₀ b₁)
    {χ : ℕ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (start : ∀ m i, χ m i =ᵐ[volume] fun κ => ph (t m * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) *
      nearSelected p p' (cell M P₀ p p' i) (Φ m) i κ) {c₁ : C₁} {c₂ : C₂} (u₁ : k₁.Uniform c₁) (u₂ : k₂.Uniform c₂)
    {a c b : ℝ → ℝ → ℕ → ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} (fly : ∀ φ₁ φ₂ m, k₁.ForcedFlight k₂ W c₁ c₂ (t m) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ m) (c φ₁ φ₂ m) (b φ₁ φ₂ m))
    (begins : ∀ φ₁ φ₂ m, a φ₁ φ₂ m 0 = extend (χ m)) {ε g : ℝ} (ε0 : 0 < ε) (g0 : 0 ≤ g) :
    ∀ᶠ m in atTop, ∀ ρ : Measure ℕ, meanPairs ρ ≠ 0 → meanPairs ρ ≠ ⊤ → meanOthers ρ ≤ ENNReal.ofReal g * meanPairs ρ → ∀ e₁ e₂ : ℝ≥0∞, e₁ ≠ 0 → e₁ ≠ ⊤ → e₂ ≠ 0 → e₂ ≠ ⊤ →
      2 * √2 - δ - ε - 10 * g * accidental (extend (ρ₁ := ρ₁) (ρ₂ := ρ₂) (wholeFinal hR hD M hF2 hG P₀ p p')) (M.selected (Metric.closedBall P₀ w) (Metric.closedBall 0 η)) /
          (sizeOf₂ f ^ 2 * sizeOf₂ (extend (ρ₁ := ρ₁) (ρ₂ := ρ₂) (wholeFinal hR hD M hF2 hG P₀ p p')) ^ 2) <
        trialS (Measure.dirac ()) ρ e₁ e₂ (fun φ₁ φ₂ _ => pairLaw r₁ r₂ (b φ₁ φ₂ m ρ')) (rungSet (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) a₀ a₁ b₀ b₁ := by
  have I : InTime (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) C σ ρ₀ ρ' := ⟨hp, fun h => hp (neg_injective h), hC, g₁, g₂, j₁, j₂, g₃, g₄⟩
  have hσ : 0 ≤ σ := B.lasers.mirror₁.duration_nonneg.trans g₁
  have hρ : ρ₀ ≤ ρ' := by linarith [B.lasers.split₁.duration_nonneg]
  obtain ⟨ψ, rest, R', parts, startψ, hR', whole⟩ := whole_settles (ρ₁ := ρ₁) (ρ₂ := ρ₂) hR hD M hF hF2 hG B P₀ p p' T₁ T₂ hw hη2 mE hf ht hΦ start
  have P : PairStart (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) t (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) (M.selected (Metric.closedBall P₀ w) (Metric.closedBall 0 η)) χ ψ rest (wholeFinal hR hD M hF2 hG P₀ p p') f R' :=
    ⟨ht, mE, isCompact_selected M P₀ w η, selected_mono M P₀ w η, parts, whole, tendsto_start hR hD M hF hF2 hG B P₀ p p' T₁ T₂ (fun i => measurableSet_cell M P₀ p p' i) ht hΦ (a₀ := χ) start rfl,
      tendsto_start hR hD M hF hF2 hG B P₀ p p' T₁ T₂ (fun _ => mE) ht hΦ (a₀ := ψ) startψ hf, offD, f0, hR'⟩
  refine AtomLasers.eventually_trials P W a0 kin₁ kin₂ u₁ u₂ hσ hρ hδ hδ' N z0 I off (fun {a b} plain first => ?_) fly begins ε0 g0
  refine lasers_square_chsh_all hR hD M hF hF2 hG B P₀ hp z0 hC hδ hδ' off g₁ g₂ j₁ j₂ g₃ g₄ N held ht hΦ two plain (fun φ₁ φ₂ m i => ?_) fun φ₁ φ₂ m j hj => ?_
  · rw [first]
    rcases extend_cases (ρ₁ := ρ₁) (ρ₂ := ρ₂) (ψ m) (rung₂ i) with ⟨i', e, h⟩ | ⟨h, -⟩
    · rw [h, ← rung₂_inj e]; exact startψ m i
    · exact absurd rfl (h i)
  · rw [first]
    rcases extend_cases (ψ m) j with ⟨i, e, -⟩ | ⟨-, h⟩
    · exact absurd e (hj i)
    · exact h

end LongTail

namespace SixTail

variable {L : LongTail} {D R κ₀ : ℝ} (H : SixTail L D R κ₀)
include H

omit [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂] in
/-- **Two Gaussian atoms reach `S > 2√2 - δ - ε - C' g/l` from whole trials with several pairs, for any lasers that are near ideal.** The lasers `k₁` and `k₂` change the amplitudes of a pair by at most the part `z` more than ideal pulses do, and `z²` may be up to
`δ/60`. All else is as in `light_trials_two_gaussian_chsh_square`, which is this theorem for light. -/
theorem near_trials_two_gaussian_chsh_square (h0 : L.outerSin 0 ≠ 0) (ha : L.scatteringLength ≠ 0) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 5) :
    ∃ ε₀ > (0 : ℝ), ∃ k₀ > (0 : ℝ), ∀ k ∈ Ioo 0 k₀, ∀ (M : TwoMasses) {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (q₁ q₂ x₁ x₂ : Space3) (n₀ n n' : Direction) {w : ℝ},
      0 < w → 2 * w < ‖k • (n' : Space3) - k • (n : Space3)‖ → M.μ₂ • q₁ - M.μ₁ • q₂ = k • (n₀ : Space3) → w < ‖k • (n : Space3) - k • (n₀ : Space3)‖ → w < ‖k • (n' : Space3) - k • (n₀ : Space3)‖ → (x₁ ≠ x₂ → w < k) →
      ∃ C' : ℝ, 0 ≤ C' ∧ ∃ D₀ > (0 : ℝ), ∃ l₀ > (0 : ℝ), ∀ {l : ℝ} (hl : 0 < l), l₀ < l → ∀ E : PulseErrors,
      E.cost (M.ħ * ‖k • (n' : Space3) - k • (n : Space3)‖ * w / M.total) ≤ ε₀ → E.mismatch ^ 2 ≤ ε₀ → ∀ (χ : ℝ) {r₀ : ℝ}, 0 < r₀ → ∀ T₁ T₂ : ℝ, |T₁ - T₂| < D₀ →
      ∃ η₀ > (0 : ℝ), ∀ η ∈ Ioo 0 η₀, ∃ α : ℝ, ∀ ε > (0 : ℝ), ∀ g ≥ (0 : ℝ), ∀ B : BraggBeams,
        (B.sequence M).Fits E χ (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) (Metric.ball (q₁ + q₂) w) r₀ →
        ∀ {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂] {C₁ C₂ : Type} {B₁ B₂ C : ℝ} {k₁ : AtomLasers (B.flying₁ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₁) ρ₁ C₁ B₁}
          {k₂ : AtomLasers (B.flying₂ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₂) ρ₂ C₂ B₂} {c₁ : C₁} {c₂ : C₂}, k₁.Uniform c₁ → k₂.Uniform c₂ → ∀ {α₁ α₂ : ℝ}, 0 < α₁ → (∀ i, FlyingAtom.Kinetic₁ α₁ (k₁.energy i)) → (∀ i, FlyingAtom.Kinetic₁ α₂ (k₂.energy i)) →
          (∀ κ, (B.flying₁ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₁).mirrorBeam.strength κ ≤ C ∧ (B.flying₁ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₁).splitBeam.strength κ ≤ C ∧
            (B.flying₂ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₂).mirrorBeam.strength κ ≤ C ∧ (B.flying₂ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₂).splitBeam.strength κ ≤ C) →
        ∀ {σ ρ₀ ρ' : ℝ}, B.lasers.mirror₁.duration ≤ σ → B.lasers.mirror₂.duration ≤ σ → ρ₀ ≤ B.lasers.mirror₁.duration + T₁ → ρ₀ ≤ B.lasers.mirror₂.duration + T₂ →
          B.lasers.mirror₁.duration + T₁ + B.lasers.split₁.duration ≤ ρ' → B.lasers.mirror₂.duration + T₂ + B.lasers.split₂.duration ≤ ρ' →
        ∀ {z : ℝ}, 0 ≤ z → z ^ 2 ≤ δ / 60 → k₁.Near k₂ (bothIn (M.selected (Metric.ball (q₁ + q₂) w) (Metric.ball 0 η))) σ ρ₀ ρ' z →
        ∀ {t : ℕ → ℝ}, Tendsto t atTop atTop → ∀ {Φ : ℕ → Space3 → Space3 → ℂ}, (∀ m, IsWaveOfPair M (t m) (fun P => LongTail.flight H.core_lt H.tail_le M.c_pos (t m)
            (((isPairWave_twoAtomsAt (mul_pos hl h₁) (mul_pos hl h₂) M.μ_add q₁ q₂ x₁ x₂).memLp P).toLp (twoAtomsAt (l * s₁) (l * s₂) M.μ₁ M.μ₂ q₁ q₂ x₁ x₂ P))) (Φ m)) →
        ∀ {χ' : ℕ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)}, (∀ m i, χ' m i =ᵐ[volume] fun κ =>
            ph (t m * (![0, (B.flying₁ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₁).freq] i.1 +
              ![0, (B.flying₂ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₂).freq] i.2)) *
            nearSelected (k • (n : Space3)) (k • (n' : Space3)) (cell M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) i) (Φ m) i κ) →
        ∀ (W : PairForce (Fin 2 ⊕ ρ₁) (Fin 2 ⊕ ρ₂)) (d₁ : ρ₁ → ℤ) (d₂ : ρ₂ → ℤ) {a c b : ℝ → ℝ → ℕ → ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)},
          (∀ φ₁ φ₂ m, k₁.ForcedFlight k₂ W c₁ c₂ (t m) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ m) (c φ₁ φ₂ m) (b φ₁ φ₂ m)) → (∀ φ₁ φ₂ m, a φ₁ φ₂ m 0 = extend (χ' m)) →
        ∀ᶠ m in atTop, ∀ ρ : Measure ℕ, meanPairs ρ ≠ 0 → meanPairs ρ ≠ ⊤ → meanOthers ρ ≤ ENNReal.ofReal g * meanPairs ρ → ∀ e₁ e₂ : ℝ≥0∞, e₁ ≠ 0 → e₁ ≠ ⊤ → e₂ ≠ 0 → e₂ ≠ ⊤ →
          2 * √2 - δ - ε - C' * g / l <
            trialS (Measure.dirac ()) ρ e₁ e₂ (fun φ₁ φ₂ _ => pairLaw d₁ d₂ (b φ₁ φ₂ m ρ')) (rungSet (M.selected (Metric.ball (q₁ + q₂) w) (Metric.ball 0 η)))
            α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) := by
  obtain ⟨ε₀, hε₀, k₁, hk₁, hmain⟩ := H.motion_two_gaussian_chsh_cheap h0 ha (show 0 < δ / 6000 by positivity)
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
  refine ⟨α, fun ε hε g g0 B hB ρ₁ ρ₂ _ _ _ _ C₁ C₂ B₁ B₂ C k₁ k₂ c₁ c₂ v₁ v₂ α₁ α₂ a0 kin₁ kin₂ beam σ ρ₀ ρ' g₁ g₂ j₁ j₂ g₃ g₄ z z0 off N t ht Φ hΦ χ' start W d₁ d₂ a c b fly begins => ?_⟩
  have key := LongTail.forced_trials_chsh H.core_lt H.tail_le M cF F2 hG B (q₁ + q₂) hp z0 d₁ d₂ W a0 kin₁ kin₂ beam hδ hδ' off g₁ g₂ j₁ j₂ g₃ g₄ hw hη2 N held mE hf offD f0 ht hΦ
    (hα B hB beam g₁ g₂ j₁ j₂ g₃ g₄ ht hΦ) start v₁ v₂ fly begins hε g0
  have few := h6 η ⟨hη.1, hη'.trans_le (min_le_right _ _)⟩ rfl F2 hG mE hf (ρ₁ := ρ₁) (ρ₂ := ρ₂)
  have few' : 10 * g * accidental (extend (ρ₁ := ρ₁) (ρ₂ := ρ₂) (LongTail.wholeFinal H.core_lt H.tail_le M F2 hG (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)))) (M.selected (Metric.closedBall (q₁ + q₂) w) (Metric.closedBall 0 η)) /
      (sizeOf₂ f ^ 2 * sizeOf₂ (extend (ρ₁ := ρ₁) (ρ₂ := ρ₂) (LongTail.wholeFinal H.core_lt H.tail_le M F2 hG (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)))) ^ 2) ≤ 10 * C₀ * g / l := by
    refine div_le_of_le_mul₀ (by positivity) (by positivity) ((mul_le_mul_of_nonneg_left few (by positivity)).trans (le_of_eq (by ring)))
  filter_upwards [key] with m hm ρ m0 mt others e₁ e₂ e10 e1t e20 e2t
  exact (sub_le_sub_left few' _).trans_lt (hm ρ m0 mt others e₁ e₂ e10 e1t e20 e2t)

omit [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂] in
/-- **Two Gaussian atoms with excited states reach `S > 2√2 - δ - ε - C' g/l` from whole trials with several pairs.** Each trial holds any number of independent pairs, with the distribution `ρ`. All of them obey the equation of motion of whole atoms, with an
excited state in each momentum state, in the two light beams of each pulse. The excited states may go on to any other states, for instance by the emission of photons into a quantum field. `W` is a force between the atoms of a pair that acts at all times. The pulses
are off by `LightAtom.off`, and the square of what both atoms are off by may be up to `δ/60`.

The detectors register an atom with the probability `e₁` or `e₂` and see it on some rung. `d₁` and `d₂` are the rungs on which atoms in the other states seem to be, in whatever way. `S` comes from the mean numbers of coincidences, the accidental ones between atoms of different
pairs included.

The pulses start with the whole pair `χ'` after the collision. `g` bounds the mean of `n(n - 1)` divided by the mean of `n`, the mean number of other pairs that a pair has in its trial. `l` gives the widths `l s₁` and `l s₂` of the atoms, and `C'`
doesn't depend on `l`, on the size `η` of the selection or on the light. -/
theorem light_trials_two_gaussian_chsh_square (h0 : L.outerSin 0 ≠ 0) (ha : L.scatteringLength ≠ 0) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 5) :
    ∃ ε₀ > (0 : ℝ), ∃ k₀ > (0 : ℝ), ∀ k ∈ Ioo 0 k₀, ∀ (M : TwoMasses) {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (q₁ q₂ x₁ x₂ : Space3) (n₀ n n' : Direction) {w : ℝ},
      0 < w → 2 * w < ‖k • (n' : Space3) - k • (n : Space3)‖ → M.μ₂ • q₁ - M.μ₁ • q₂ = k • (n₀ : Space3) → w < ‖k • (n : Space3) - k • (n₀ : Space3)‖ → w < ‖k • (n' : Space3) - k • (n₀ : Space3)‖ → (x₁ ≠ x₂ → w < k) →
      ∃ C' : ℝ, 0 ≤ C' ∧ ∃ D₀ > (0 : ℝ), ∃ l₀ > (0 : ℝ), ∀ {l : ℝ} (hl : 0 < l), l₀ < l → ∀ E : PulseErrors,
      E.cost (M.ħ * ‖k • (n' : Space3) - k • (n : Space3)‖ * w / M.total) ≤ ε₀ → E.mismatch ^ 2 ≤ ε₀ → ∀ (χ : ℝ) {r₀ : ℝ}, 0 < r₀ → ∀ T₁ T₂ : ℝ, |T₁ - T₂| < D₀ →
      ∃ η₀ > (0 : ℝ), ∀ η ∈ Ioo 0 η₀, ∃ α : ℝ, ∀ ε > (0 : ℝ), ∀ g ≥ (0 : ℝ), ∀ B : BraggBeams,
        (B.sequence M).Fits E χ (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) (Metric.ball (q₁ + q₂) w) r₀ →
        ∀ {ρ₁ ρ₂ ε₁ ε₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [Fintype ε₁] [Fintype ε₂] [DecidableEq ρ₁] [DecidableEq ρ₂] [DecidableEq ε₁] [DecidableEq ε₂] {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {m₁ : ε₁ → Option ℤ} {m₂ : ε₂ → Option ℤ}
          {ℓ₁ : LightAtom (B.flying₁ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₁) r₁ m₁} {ℓ₂ : LightAtom (B.flying₂ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₂) r₂ m₂}
          {C w₁ w₁' V₁ β₁ Y₁ gM₁ gS₁ w₂ w₂' V₂ β₂ Y₂ gM₂ gS₂ : ℝ}, ℓ₁.Even → ℓ₂.Even → (ℓ₁.off w₁ w₁' V₁ β₁ Y₁ + ℓ₂.off w₂ w₂' V₂ β₂ Y₂) ^ 2 ≤ δ / 60 →
        ∀ (c₁ : ℓ₁.Beams ((fun κ => κ.fst) '' bothIn (M.selected (Metric.ball (q₁ + q₂) w) (Metric.ball 0 η))) C w₁ w₁' V₁ β₁ Y₁ gM₁ gS₁)
          (c₂ : ℓ₂.Beams ((fun κ => κ.snd) '' bothIn (M.selected (Metric.ball (q₁ + q₂) w) (Metric.ball 0 η))) C w₂ w₂' V₂ β₂ Y₂ gM₂ gS₂),
        ∀ {σ ρ₀ ρ' : ℝ}, B.lasers.mirror₁.duration ≤ σ → B.lasers.mirror₂.duration ≤ σ → ρ₀ ≤ B.lasers.mirror₁.duration + T₁ → ρ₀ ≤ B.lasers.mirror₂.duration + T₂ →
          B.lasers.mirror₁.duration + T₁ + B.lasers.split₁.duration ≤ ρ' → B.lasers.mirror₂.duration + T₂ + B.lasers.split₂.duration ≤ ρ' →
        ∀ {t : ℕ → ℝ}, Tendsto t atTop atTop → ∀ {Φ : ℕ → Space3 → Space3 → ℂ}, (∀ m, IsWaveOfPair M (t m) (fun P => LongTail.flight H.core_lt H.tail_le M.c_pos (t m)
            (((isPairWave_twoAtomsAt (mul_pos hl h₁) (mul_pos hl h₂) M.μ_add q₁ q₂ x₁ x₂).memLp P).toLp (twoAtomsAt (l * s₁) (l * s₂) M.μ₁ M.μ₂ q₁ q₂ x₁ x₂ P))) (Φ m)) →
        ∀ {χ' : ℕ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)}, (∀ m i, χ' m i =ᵐ[volume] fun κ =>
            ph (t m * (![0, (B.flying₁ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₁).freq] i.1 +
              ![0, (B.flying₂ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₂).freq] i.2)) *
            nearSelected (k • (n : Space3)) (k • (n' : Space3)) (cell M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) i) (Φ m) i κ) →
        ∀ (W : PairForce (Fin 2 ⊕ (ρ₁ ⊕ ε₁)) (Fin 2 ⊕ (ρ₂ ⊕ ε₂))) (d₁ : ρ₁ ⊕ ε₁ → ℤ) (d₂ : ρ₂ ⊕ ε₂ → ℤ) {a c b : ℝ → ℝ → ℕ → ℝ → (Fin 2 ⊕ (ρ₁ ⊕ ε₁)) × (Fin 2 ⊕ (ρ₂ ⊕ ε₂)) → Packet (Both Space3 Space3)},
          (∀ φ₁ φ₂ m, c₁.lasers.ForcedFlight c₂.lasers W () () (t m) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ m) (c φ₁ φ₂ m) (b φ₁ φ₂ m)) → (∀ φ₁ φ₂ m, a φ₁ φ₂ m 0 = extend (χ' m)) →
        ∀ᶠ m in atTop, ∀ ρ : Measure ℕ, meanPairs ρ ≠ 0 → meanPairs ρ ≠ ⊤ → meanOthers ρ ≤ ENNReal.ofReal g * meanPairs ρ → ∀ e₁ e₂ : ℝ≥0∞, e₁ ≠ 0 → e₁ ≠ ⊤ → e₂ ≠ 0 → e₂ ≠ ⊤ →
          2 * √2 - δ - ε - C' * g / l <
            trialS (Measure.dirac ()) ρ e₁ e₂ (fun φ₁ φ₂ _ => pairLaw d₁ d₂ (b φ₁ φ₂ m ρ')) (rungSet (M.selected (Metric.ball (q₁ + q₂) w) (Metric.ball 0 η)))
            α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) := by
  obtain ⟨ε₀, hε₀, k₀, hk₀, hmain⟩ := H.near_trials_two_gaussian_chsh_square h0 ha hδ hδ'
  refine ⟨ε₀, hε₀, k₀, hk₀, fun k hk M s₁ s₂ h₁ h₂ q₁ q₂ x₁ x₂ n₀ n n' w hw hw2 hq hn hn' hwk => ?_⟩
  have hnn : n ≠ n' := fun h => by rw [h, sub_self, norm_zero] at hw2; linarith
  have hp : k • (n : Space3) ≠ k • (n' : Space3) := fun h => hnn (Subtype.ext (smul_right_injective Space3 hk.1.ne' h))
  obtain ⟨C', C0, D₀, hD₀, l₀, hl₀, h3⟩ := hmain k hk M h₁ h₂ q₁ q₂ x₁ x₂ n₀ n n' hw hw2 hq hn hn' hwk
  refine ⟨C', C0, D₀, hD₀, l₀, hl₀, fun {l} hl hlt E hE hE' χ r₀ hr₀ T₁ T₂ hT => ?_⟩
  obtain ⟨η₀, hη₀, h4⟩ := h3 hl hlt E hE hE' χ hr₀ T₁ T₂ hT
  refine ⟨min η₀ ((‖k • (n' : Space3) - k • (n : Space3)‖ - 2 * w) / 2), lt_min hη₀ (by linarith), fun η hη => ?_⟩
  obtain ⟨α, h5⟩ := h4 η ⟨hη.1, hη.2.trans_le (min_le_left _ _)⟩
  have hη2 : 2 * (w + η) ≤ ‖k • (n' : Space3) - k • (n : Space3)‖ := by have := hη.2.trans_le (min_le_right _ _); linarith
  refine ⟨α, fun ε hε g g0 B hB ρ₁ ρ₂ ε₁ ε₂ _ _ _ _ _ _ _ _ r₁ r₂ m₁ m₂ ℓ₁ ℓ₂ C w₁ w₁' V₁ β₁ Y₁ gM₁ gS₁ w₂ w₂' V₂ β₂ Y₂ gM₂ gS₂ v₁ v₂ off c₁ c₂ σ ρ₀ ρ' g₁ g₂ j₁ j₂ g₃ g₄ t ht Φ hΦ χ' start W d₁ d₂ a c b fly begins => ?_⟩
  have beam := fun κ => (⟨c₁.mirror_le κ, c₁.split_le κ, c₂.mirror_le κ, c₂.split_le κ⟩ : _ ∧ _ ∧ _ ∧ _)
  obtain ⟨y₁, y₂⟩ := careful_of_beams hp hη2 c₁ c₂
  exact h5 ε hε g g0 B hB (c₁.uniform v₁) (c₂.uniform v₂) (FlyingAtom.c_pos _) ℓ₁.kinetic₁_energies ℓ₂.kinetic₁_energies beam g₁ g₂ j₁ j₂ g₃ g₄ (add_nonneg y₁.off_nonneg y₂.off_nonneg) off
    (LightAtom.near y₁ y₂ ⟨hp, fun h => hp (neg_injective h), beam, g₁, g₂, j₁, j₂, g₃, g₄⟩ fun κ hκ => ⟨⟨κ, hκ, rfl⟩, κ, hκ, rfl⟩) ht hΦ start W d₁ d₂ fly begins

end SixTail

end PhyslibColdAtoms.Scattering
