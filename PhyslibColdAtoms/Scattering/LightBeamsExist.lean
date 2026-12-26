/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.LightTrials
import PhyslibColdAtoms.Scattering.GentleBeams
import PhyslibColdAtoms.Scattering.LightBell
import PhyslibColdAtoms.Scattering.LightField

/-!
# Beams of light that are good enough exist

## Overview

`SixTail.light_two_gaussian_chsh_square` asks for light far enough from the resonance, slow enough pulses and wide enough beams. This file shows that such light exists, for each photon momentum of the first beams and each quantum field that the atoms emit photons into. The pulses are square with the
Rabi frequency `Ω`, and both beams of a pulse are equally strong, with the Rabi frequency `√(2|D|Ω)`. The light may be above the resonance of an atom or below it.

## Key results

* `FlyingAtom.exists_light` : for one atom, the light is off by at most `540 Ω/ω_r + 24 y` and a rest that vanishes for a large detuning. `ω_r` is the recoil frequency, and `y` is how much the strength of the beams changes from place to place.
* `FlyingAtom.exists_light_all`, `exists_light_beams_all` : the same light does it for all photon momenta and all modes with a common bound.
* `exists_light_beams` : **for any `ε` there are pulses that cost at most `ε`, made of light that is off by at most `ε`**.

## Hypotheses

As for `exists_gentle_beams`, the part `θ₀` in the proof is tiny. It shows that such light exists, and isn't a design for an experiment.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate ENNReal

/-! ## A. One atom -/

/-- Two equal beams with the Rabi frequency `u|D|`. -/
noncomputable def flatLight {u D : ℝ} (hu : 0 ≤ u) (hD : D ≠ 0) : LightFields where
  shape _ := 1
  slope _ := 0
  deriv s := hasDerivAt_const s 1
  w₁ := u * |D|
  w₂ := u * |D|
  D := D
  w₁_nonneg := by positivity
  w₂_nonneg := by positivity
  D_ne := hD

lemma flatLight_shift {u D : ℝ} (hu : 0 ≤ u) (hD : D ≠ 0) (T g : ℝ) : (flatLight hu hD).lightShift 0 T g = u ^ 2 * D / 2 * T * g := by
  simp only [LightFields.lightShift, flatLight, one_pow, intervalIntegral.integral_const, smul_eq_mul, mul_pow, sq_abs]
  field_simp; ring

/-- The bound `lightOff` for two equal beams that make a square pulse with an area of at most `4`. -/
lemma lightOff_flat_le {u D Ω ν R T : ℝ} (hu : 0 ≤ u) (hD : 0 < D) (hΩ : 0 < Ω) (hν : 0 ≤ ν) (hR : 0 < R) (hT : 0 ≤ T) (h : u ^ 2 * D = 2 * Ω) (hA : Ω * T ≤ 4) :
    lightOff (u * D) 0 D ν R T ≤ 90 * Ω / R + u * (2 * (1 + 10 * Ω / R) + 4 / Ω * (ν * (1 + 10 * Ω / R) + 2 * Ω)) := by
  have a1 : (u * D) ^ 2 / D = 2 * Ω := by rw [← h]; field_simp
  have a2 : (u * D) ^ 2 / (2 * D) = Ω := by rw [mul_comm 2 D, ← div_div, a1]; ring
  have a3 : (u * D) ^ 2 / (4 * D) = Ω / 2 := by rw [mul_comm 4 D, ← div_div, a1]; ring
  have a4 : u * D / D = u := by field_simp
  obtain ⟨S, hS⟩ : ∃ S, S = lightSpill (u * D) 0 D R T := ⟨_, rfl⟩
  have S0 : 0 ≤ S := by rw [hS]; unfold lightSpill; positivity
  have S1 : S ≤ 5 * Ω / R := by
    rw [hS, lightSpill, a1, a2, a3, mul_zero, zero_div, zero_add]
    refine div_le_div_of_nonneg_right ?_ hR.le
    have := mul_le_mul_of_nonneg_left hA hΩ.le
    linarith [show T * (Ω / 2 * (2 * Ω)) = Ω * (Ω * T) by ring]
  have T1 : T ≤ 4 / Ω := by rw [le_div_iff₀ hΩ]; linarith
  have e : lightOff (u * D) 0 D ν R T = 4 * (Ω * T) * S + 2 * S + u * (2 * (1 + 2 * S) + T * (ν * (1 + 2 * S) + 2 * Ω)) := by
    rw [lightOff, ← hS, a1, a4, show ((0 + ν * (u * D)) * (1 + 2 * S) + u * D * (2 * Ω)) / D = u * (ν * (1 + 2 * S) + 2 * Ω) by field_simp; ring]
    ring
  have b1 : 1 + 2 * S ≤ 1 + 10 * Ω / R := by linarith [show 2 * (5 * Ω / R) = 10 * Ω / R by ring]
  have b2 : 4 * (Ω * T) * S + 2 * S ≤ 90 * Ω / R := by
    have := mul_le_mul_of_nonneg_right hA S0
    linarith [show 18 * (5 * Ω / R) = 90 * Ω / R by ring]
  rw [e]
  refine add_le_add b2 (mul_le_mul_of_nonneg_left (add_le_add (by linarith) ?_) hu)
  exact mul_le_mul T1 (by gcongr) (by positivity) (by positivity)

/-- A larger rate bounds what the excited states go on to as well. -/
lemma PassOn.mono {ε : Type} [Fintype ε] {m : ε → Option ℤ} {K : ε → ε → ℂ} {β β' : ℝ} (h : PassOn m K β) (hβ : β ≤ β') : PassOn m K β' :=
  fun x hx => (h x hx).trans (mul_le_mul_of_nonneg_right hβ (norm_nonneg _))

/-- **Light for one atom.** The pulses are square with the Rabi frequency `Ω` and areas of at most `4`. In the beams the strength is `1` up to `y` at all places of the atom. The light is so far from the resonance that
it is off by at most `540 Ω/ω_r + 24 y + z`. The same fields `F` do it for all photon momenta up to `q` and all modes with a rate of emission up to `β`. `red` tells whether it is below the resonance or above it. -/
theorem FlyingAtom.exists_light_all (A : FlyingAtom) {Ω y z R : ℝ} (hΩ : 0 < Ω) (hz : 0 < z) (y0 : 0 ≤ y) (hr : 0 < A.recoil) (hM : ∀ s, A.mirror.strength s = Ω) (hS : ∀ s, A.split.strength s = Ω)
    (hTM : Ω * A.mirror.duration ≤ 4) (hTS : Ω * A.split.duration ≤ 4) (b₁ : ∀ κ, A.mirrorBeam.strength κ ≤ 1) (b₂ : ∀ κ, A.splitBeam.strength κ ≤ 1) {D₁ : Set Space3} (hR : ∀ κ ∈ D₁, ‖κ‖ ≤ R)
    (y₁ : ∀ κ ∈ D₁, ∀ a, |A.mirrorBeam.strength (κ + A.site a) - 1| ≤ y) (y₂ : ∀ κ ∈ D₁, ∀ c : Fin 2 × Fin 2, |A.splitBeam.strength (κ + (1 / 2 : ℝ) • (A.site c.1 + A.site c.2)) - 1| ≤ y) (red : Bool) {q β : ℝ} (q0 : 0 ≤ q) (M0 : 0 ≤ β) :
    ∃ (F : LightFields) (w V : ℝ), (F.D < 0 ↔ red = true) ∧ ∀ {ρ X Γ K : Type} [Fintype X] [Fintype Γ] [Fintype K] [DecidableEq K] {r : ρ → ℤ} {x : X → ℤ} {γ : Γ → ℤ} (N : ℕ) (M : FieldModes K) {photon : Space3}, ‖photon‖ ≤ q → M.rate ≤ β → Rungs r (fun b => some (x b)) → Function.Injective γ →
      ∃ ℓ : LightAtom A r (dressedRung (Γ := Γ) (K := K) (N := N) x), ℓ.InField M γ photon ∧ (ℓ.mirror = F ∧ ℓ.split = F) ∧ ℓ.Beams D₁ 1 w 0 V β (4 * y) 1 1 ∧ ℓ.off w 0 V β (4 * y) ≤ 540 * Ω / A.recoil + 24 * y + z := by
  have R0 : 0 ≤ max R 0 := le_max_right _ _
  have cA := A.c_pos
  obtain ⟨V, hV⟩ : ∃ V, V = A.c * (2 * ((max R 0 + ‖A.p‖ + 2 * ‖A.p' - A.p‖) * q) + q ^ 2) := ⟨_, rfl⟩
  have V0 : 0 ≤ V := by rw [hV]; positivity
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 2 * (1 + 10 * Ω / A.recoil) + 4 / Ω * ((V + 5 * A.recoil + β) * (1 + 10 * Ω / A.recoil) + 2 * Ω) := ⟨_, rfl⟩
  have Q0 : 0 < Q := by rw [hQ]; positivity
  obtain ⟨u, hu⟩ : ∃ u, u = z / (6 * Q) := ⟨_, rfl⟩
  have u0 : 0 < u := by rw [hu]; positivity
  obtain ⟨D, hD⟩ : ∃ D, D = 2 * Ω / u ^ 2 := ⟨_, rfl⟩
  have D0 : 0 < D := by rw [hD]; positivity
  have uD : u ^ 2 * D = 2 * Ω := by rw [hD]; field_simp
  obtain ⟨d, hd⟩ : ∃ d, d = if red then -D else D := ⟨_, rfl⟩
  have ad : |d| = D := by rw [hd]; split_ifs <;> simp [abs_of_pos D0]
  have d0 : d ≠ 0 := abs_pos.1 (by rw [ad]; exact D0)
  have uQ : u * Q = z / 6 := by rw [hu]; field_simp
  have strong : Ω = u * |d| * (u * |d|) * 1 ^ 2 / (2 * |d|) := by
    rw [ad, show u * D * (u * D) * 1 ^ 2 / (2 * D) = u ^ 2 * D / 2 by field_simp, uD]; ring
  have field : (u * |d| + u * |d|) / 2 * |(1 : ℝ)| * √1 ≤ u * D := by rw [ad, abs_one, Real.sqrt_one]; linarith
  have slope : (u * |d| + u * |d|) / 2 * |(0 : ℝ)| * √1 ≤ 0 := by simp
  have shift : ∀ {T g : ℝ}, 0 ≤ T → Ω * T ≤ 4 → |g - 1| ≤ y → |(flatLight u0.le d0).lightShift 0 T g - (flatLight u0.le d0).lightShift 0 T 1| ≤ 4 * y := fun {T g} T0 hT hg => by
    rw [flatLight_shift, flatLight_shift, show u ^ 2 * d / 2 * T * g - u ^ 2 * d / 2 * T * 1 = u ^ 2 * d / 2 * T * (g - 1) by ring, abs_mul, abs_mul, abs_div, abs_mul, ad, abs_of_nonneg (sq_nonneg u), uD, abs_two, abs_of_nonneg T0, show 2 * Ω / 2 * T = Ω * T by ring]
    exact mul_le_mul hT hg (abs_nonneg _) (by norm_num)
  have root : ∀ {g : ℝ}, g ≤ 1 → |√g| ≤ max 1 1 := fun {g} hg => by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), max_self]; exact Real.sqrt_le_one.2 hg
  refine ⟨flatLight u0.le d0, u * D, V, ?_, fun {ρ X Γ K _ _ _ _ r x γ} N M {photon} hq hβ Rg inj => ⟨atomInField x A M N γ photon (flatLight u0.le d0) (flatLight u0.le d0) rfl Rg (fun s => (hM s).trans strong) fun s => (hS s).trans strong, ⟨_, _, _, _, _, _, rfl⟩, ⟨rfl, rfl⟩, ?_, ?_⟩⟩
  · change d < 0 ↔ _
    rw [hd]; cases red <;> simp [D0, D0.le]
  · refine ⟨b₁, b₂, fun _ _ => field, fun _ _ => slope, fun _ _ => field, fun _ _ => slope, V0, fun κ hκ k e1 e2 => ?_, M0, fun φ => ?_, fun s v => ?_, fun φ s v => ?_, by positivity, fun κ hκ a => shift A.mirror.duration_nonneg hTM (y₁ κ hκ a), fun κ hκ c => shift A.split.duration_nonneg hTS (y₂ κ hκ c)⟩
    have n1 : ‖κ + A.p + (k : ℝ) • (A.p' - A.p)‖ ≤ max R 0 + ‖A.p‖ + 2 * ‖A.p' - A.p‖ := by
      refine (norm_add₃_le).trans (add_le_add (add_le_add ((hR κ hκ).trans (le_max_left _ _)) le_rfl) ?_)
      rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) (norm_nonneg _)
      · exact_mod_cast e1
      · exact_mod_cast e2
    have n2 := (abs_real_inner_le_norm (κ + A.p + (k : ℝ) • (A.p' - A.p)) photon).trans (mul_le_mul_of_nonneg_right n1 (norm_nonneg _))
    change |A.c * (2 * ⟪κ + A.p + (k : ℝ) • (A.p' - A.p), photon⟫_ℝ + ‖photon‖ ^ 2)| ≤ V
    rw [abs_mul, abs_of_pos cA, hV]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) cA.le
    · rw [abs_mul, abs_two, abs_of_nonneg (sq_nonneg ‖photon‖)]
      have := mul_le_mul_of_nonneg_left hq (show 0 ≤ max R 0 + ‖A.p‖ + 2 * ‖A.p' - A.p‖ by positivity)
      have := pow_le_pow_left₀ (norm_nonneg _) hq 2
      linarith
    · obtain ⟨m₁, q₁⟩ := M.around_oneAtom (N := N) (x := x) (γ := γ) (F := flatLight u0.le d0) (φ₁ := A.χ) (φ₂ := 0) (T := A.mirror.duration) (s₀ := 0) (A := A) (photon := photon) (D := d) (le_max_left 1 1) A.continuous_mirrorProfile.sqrt fun v => root (b₁ _)
      obtain ⟨m₂, q₂⟩ := M.around_oneAtom (N := N) (x := x) (γ := γ) (F := flatLight u0.le d0) (φ₁ := φ + A.freq * A.delay) (φ₂ := 0) (T := A.split.duration) (s₀ := A.mirror.duration + A.delay) (A := A) (photon := photon) (D := d) (le_max_left 1 1)
        A.continuous_splitProfile.sqrt fun v => root (b₂ _)
      exact ⟨max m₁ m₂, ⟨⟨q₁.regular.mono (le_max_left _ _) le_rfl, q₁.nonneg.trans (le_max_left _ _), q₁.hermitian, q₁.switched⟩, q₁.bound, q₁.diag⟩,
        ⟨⟨q₂.regular.mono (le_max_right _ _) le_rfl, q₂.nonneg.trans (le_max_right _ _), q₂.hermitian, q₂.switched⟩, q₂.bound, q₂.diag⟩⟩
    · exact PassOn.mono (M.passOn inj (fun b b' h => Rg.far b b' _ (by rw [h]) rfl) s v) hβ
    · exact PassOn.mono (M.passOn inj (fun b b' h => Rg.far b b' _ (by rw [h]) rfl) s v) hβ
  · have k := fun T T0 hT => lightOff_flat_le (T := T) u0.le D0 hΩ (show 0 ≤ V + 5 * A.recoil + β by positivity) hr T0 uD hT
    have k₁ := k _ A.mirror.duration_nonneg hTM
    have k₂ := k _ A.split.duration_nonneg hTS
    rw [← hQ, uQ] at k₁ k₂
    change 2 * (lightOff (u * D) 0 |d| (V + 5 * A.recoil + β) A.recoil A.mirror.duration + 4 * y) + 4 * (lightOff (u * D) 0 |d| (V + 5 * A.recoil + β) A.recoil A.split.duration + 4 * y) ≤ _
    rw [ad]
    linarith [show 540 * Ω / A.recoil = 6 * (90 * Ω / A.recoil) by ring]

/-- **Light for one atom.** The pulses are square with the Rabi frequency `Ω` and areas of at most `4`. In the beams the strength is `1` up to `y` at all places of the atom. For any photon momentum there is light so far from the resonance that
it is off by at most `540 Ω/ω_r + 24 y + z`. `red` tells whether it is below the resonance or above it. -/
theorem FlyingAtom.exists_light (A : FlyingAtom) {Ω y z R : ℝ} (hΩ : 0 < Ω) (hz : 0 < z) (y0 : 0 ≤ y) (hr : 0 < A.recoil) (hM : ∀ s, A.mirror.strength s = Ω) (hS : ∀ s, A.split.strength s = Ω)
    (hTM : Ω * A.mirror.duration ≤ 4) (hTS : Ω * A.split.duration ≤ 4) (b₁ : ∀ κ, A.mirrorBeam.strength κ ≤ 1) (b₂ : ∀ κ, A.splitBeam.strength κ ≤ 1) {D₁ : Set Space3} (hR : ∀ κ ∈ D₁, ‖κ‖ ≤ R)
    (y₁ : ∀ κ ∈ D₁, ∀ a, |A.mirrorBeam.strength (κ + A.site a) - 1| ≤ y) (y₂ : ∀ κ ∈ D₁, ∀ c : Fin 2 × Fin 2, |A.splitBeam.strength (κ + (1 / 2 : ℝ) • (A.site c.1 + A.site c.2)) - 1| ≤ y) (photon : Space3) (red : Bool) {K : Type} [Fintype K]
    [DecidableEq K] (M : FieldModes K) : ∃ V : ℝ, ∀ {ρ X Γ : Type} [Fintype X] [Fintype Γ] {r : ρ → ℤ} {x : X → ℤ} {γ : Γ → ℤ} (N : ℕ), Rungs r (fun b => some (x b)) → Function.Injective γ →
      ∃ (ℓ : LightAtom A r (dressedRung (Γ := Γ) (K := K) (N := N) x)) (w : ℝ), ℓ.InField M γ photon ∧ (ℓ.mirror.D < 0 ↔ red = true) ∧ ℓ.Beams D₁ 1 w 0 V M.rate (4 * y) 1 1 ∧ ℓ.off w 0 V M.rate (4 * y) ≤ 540 * Ω / A.recoil + 24 * y + z := by
  obtain ⟨F, w, V, d, h⟩ := A.exists_light_all hΩ hz y0 hr hM hS hTM hTS b₁ b₂ hR y₁ y₂ red (norm_nonneg photon) M.rate_nonneg
  refine ⟨V, fun {ρ X Γ _ _ r x γ} N Rg inj => ?_⟩
  obtain ⟨ℓ, e, i, c, o⟩ := h N M le_rfl le_rfl Rg inj
  exact ⟨ℓ, w, e, by rw [i.1]; exact d, c, o⟩

/-! ## B. Two atoms in Gaussian beams -/

/-- The momenta of both atoms of a selected pair are in a ball. -/
lemma TwoMasses.norm_selected_le (M : TwoMasses) {P₀ : Space3} {w η : ℝ} {κ : Both Space3 Space3} (hκ : κ ∈ bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) : ‖κ.fst‖ ≤ ‖P₀‖ + w + |η| ∧ ‖κ.snd‖ ≤ ‖P₀‖ + w + |η| := by
  have m1 := M.m₁_pos; have m2 := M.m₂_pos; have m0 := M.total_pos
  obtain ⟨h1, h2⟩ : κ.fst + κ.snd ∈ Metric.ball P₀ w ∧ M.μ₂ • κ.fst - M.μ₁ • κ.snd ∈ Metric.ball 0 η := hκ
  rw [Metric.mem_ball, dist_eq_norm] at h1
  rw [mem_ball_zero_iff] at h2
  have m₁ : 0 < M.μ₁ := div_pos m1 m0
  have m₂ : 0 < M.μ₂ := div_pos m2 m0
  have hm := M.μ_add
  have h3 : ‖κ.fst + κ.snd‖ ≤ ‖P₀‖ + w := by
    have := norm_add_le P₀ (κ.fst + κ.snd - P₀)
    rw [add_sub_cancel] at this; linarith
  have h4 : ‖M.μ₂ • κ.fst - M.μ₁ • κ.snd‖ ≤ |η| := h2.le.trans (le_abs_self η)
  have part : ∀ {μ : ℝ}, 0 < μ → μ ≤ 1 → ‖μ • (κ.fst + κ.snd)‖ ≤ ‖P₀‖ + w := fun {μ} h0 h1 => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos h0]
    exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans h3
  constructor
  · have e : κ.fst = M.μ₁ • (κ.fst + κ.snd) + (M.μ₂ • κ.fst - M.μ₁ • κ.snd) := by
      rw [show M.μ₂ = 1 - M.μ₁ by linarith]; module
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add (part m₁ (by linarith)) h4)
  · have e : κ.snd = M.μ₂ • (κ.fst + κ.snd) - (M.μ₂ • κ.fst - M.μ₁ • κ.snd) := by
      rw [show M.μ₂ = 1 - M.μ₁ by linarith]; module
    rw [e]
    exact (norm_sub_le _ _).trans (add_le_add (part m₂ (by linarith)) h4)

/-- **The pulses come in Gaussian beams**, and the pair flies through their middle. The strengths of the pulses are bounded. -/
def BraggBeams.IsGaussian (B : BraggBeams) (M : TwoMasses) (P₀ p p' : Space3) : Prop :=
  ∃ (l : BraggLasers) (b c : ℝ), 0 < b ∧ (∀ s, l.mirror₁.strength s ≤ c ∧ l.mirror₂.strength s ≤ c ∧ l.split₁.strength s ≤ c ∧ l.split₂.strength s ≤ c) ∧ B = .gaussian l M P₀ p p' b

/-- **Light that is good enough exists**, for all photon momenta up to `q` and all modes with rates of emission up to `β₁` and `β₂` at once. For any `ε > 0` the window may have a radius up to the part `θ₀` of the momentum `|p' - p|` that the lasers give. Then there are pulses in Gaussian beams that cost at most `ε`. Each is made of two beams of
light in the fields `F₁` or `F₂`, below the resonance or above it as `red₁` and `red₂` tell. The lasers of both atoms together are off by at most `ε`. -/
theorem exists_light_beams_all {ε : ℝ} (hε : 0 < ε) : ∃ θ₀ > (0 : ℝ), ∀ (M : TwoMasses) (P₀ : Space3) {p p' : Space3} {w : ℝ}, p ≠ p' → 0 < w → w ≤ θ₀ * ‖p' - p‖ →
    ∃ E : PulseErrors, E.cost (M.ħ * ‖p' - p‖ * w / M.total) ≤ ε ∧ E.mismatch ^ 2 ≤ ε ∧
      ∀ {r₀ : ℝ}, 0 < r₀ → ∀ (η : ℝ) {q β₁ β₂ : ℝ}, 0 ≤ q → 0 ≤ β₁ → 0 ≤ β₂ → ∀ (red₁ red₂ : Bool), ∃ B : BraggBeams, B.IsGaussian M P₀ p p' ∧ B.Uniform ∧ (B.sequence M).Fits E 0 P₀ p p' (Metric.ball P₀ w) r₀ ∧
        ∀ (T₁ T₂ : ℝ), ∃ (F₁ F₂ : LightFields) (w₁ V₁ Y w₂ V₂ : ℝ), (F₁.D < 0 ↔ red₁ = true) ∧ (F₂.D < 0 ↔ red₂ = true) ∧
        ∀ {ρ₁ ρ₂ X₁ X₂ Γ₁ Γ₂ K₁ K₂ : Type} [Fintype X₁] [Fintype X₂] [Fintype Γ₁] [Fintype Γ₂] [Fintype K₁] [Fintype K₂] [DecidableEq K₁] [DecidableEq K₂] {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {x₁ : X₁ → ℤ} {x₂ : X₂ → ℤ} {γ₁ : Γ₁ → ℤ} {γ₂ : Γ₂ → ℤ} (N₁ N₂ : ℕ) (M₁ : FieldModes K₁) (M₂ : FieldModes K₂)
          {photon₁ photon₂ : Space3}, ‖photon₁‖ ≤ q → ‖photon₂‖ ≤ q → M₁.rate ≤ β₁ → M₂.rate ≤ β₂ → Rungs r₁ (fun b => some (x₁ b)) → Rungs r₂ (fun b => some (x₂ b)) → Function.Injective γ₁ → Function.Injective γ₂ →
          ∃ (ℓ₁ : LightAtom (B.flying₁ M P₀ p p' T₁) r₁ (dressedRung (Γ := Γ₁) (K := K₁) (N := N₁) x₁)) (ℓ₂ : LightAtom (B.flying₂ M P₀ p p' T₂) r₂ (dressedRung (Γ := Γ₂) (K := K₂) (N := N₂) x₂)),
            ℓ₁.InField M₁ γ₁ photon₁ ∧ ℓ₂.InField M₂ γ₂ photon₂ ∧ (ℓ₁.mirror = F₁ ∧ ℓ₁.split = F₁) ∧ (ℓ₂.mirror = F₂ ∧ ℓ₂.split = F₂) ∧ ℓ₁.Beams ((fun κ => κ.fst) '' bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) 1 w₁ 0 V₁ β₁ Y 1 1 ∧
            ℓ₂.Beams ((fun κ => κ.snd) '' bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) 1 w₂ 0 V₂ β₂ Y 1 1 ∧ ℓ₁.off w₁ 0 V₁ β₁ Y + ℓ₂.off w₂ 0 V₂ β₂ Y ≤ ε := by
  obtain ⟨θ₀, hθ, h⟩ := exists_square_beams (ε := ε / 5000) (by positivity)
  refine ⟨θ₀, hθ, fun M P₀ p p' w hp hw hwq => ?_⟩
  obtain ⟨E, Ω, Ω0, cost, mis, slow, fits⟩ := h M P₀ hp hw hwq
  refine ⟨E, by linarith, by linarith, fun {r₀} hr₀ η {q β₁ β₂} q0 β0₁ β0₂ red₁ red₂ => ?_⟩
  obtain ⟨b₀, hb₀, fits⟩ := fits hr₀
  have m1 := M.m₁_pos; have m2 := M.m₂_pos; have m0 := M.total_pos
  have pi4 := Real.pi_lt_four; have pi0 := Real.pi_pos
  -- all momenta are in a ball
  obtain ⟨R, hR⟩ : ∃ R, R = ‖P₀‖ + w + |η| := ⟨_, rfl⟩
  have R0 : 0 ≤ R := by rw [hR]; positivity
  have inside : ∀ κ ∈ bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)), ‖κ.fst‖ ≤ R ∧ ‖κ.snd‖ ≤ R := fun κ hκ => by rw [hR]; exact M.norm_selected_le hκ
  -- a beam wide enough for all of them
  obtain ⟨C, hC⟩ : ∃ C, C = R + ‖p‖ + ‖p'‖ + (‖M.μ₁ • P₀ + (1 / 2 : ℝ) • (p + p')‖ + ‖M.μ₂ • P₀ - (1 / 2 : ℝ) • (p + p')‖) := ⟨_, rfl⟩
  have C0 : 0 ≤ C := by rw [hC]; positivity
  obtain ⟨y, hy⟩ : ∃ y, y = ε / 200 := ⟨_, rfl⟩
  have y0 : 0 < y := by rw [hy]; positivity
  obtain ⟨b, hb⟩ : ∃ b, b = b₀ + 1 + C / √y := ⟨_, rfl⟩
  have sy := Real.sqrt_pos.2 y0
  have b1 : C / √y ≤ b := by rw [hb]; linarith
  have b2 : b₀ < b := by rw [hb]; have : 0 ≤ C / √y := by positivity
                         linarith
  have bpos : 0 < b := hb₀.trans b2
  have flat : ∀ {κ₀ κ : Space3}, ‖κ - κ₀‖ ≤ C → |(BeamProfile.gaussian κ₀ b).strength κ - 1| ≤ y := fun {κ₀ κ} hκ => by
    refine (BeamProfile.abs_gaussian_sub_one_le κ₀ b κ).trans ?_
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ sy] at b1
    calc _ ≤ (b * √y) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hκ.trans b1) 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt y0.le, mul_comm]
  have t1 : 0 ≤ Real.pi / Ω := by positivity
  have A1 : Ω * (Real.pi / Ω) ≤ 4 := by rw [mul_div_cancel₀ _ Ω0.ne']; exact pi4.le
  have A2 : Ω * (Real.pi / (2 * Ω)) ≤ 4 := by
    rw [show Ω * (Real.pi / (2 * Ω)) = Real.pi / 2 by field_simp]; linarith
  have rc := fun T₁ T₂ => recoil_pos (BraggBeams.gaussian (BraggLasers.square Ω0 Ω0 Ω0 0 0) M P₀ p p' b) M (P₀ := P₀) (T₁ := T₁) (T₂ := T₂) hp
  have small : ∀ {r : ℝ}, 0 < r → Ω ≤ ε / 5000 * r → 540 * Ω / r + 24 * y + ε / 10 ≤ ε / 2 := fun {r} h0 h1 => by
    have : 540 * Ω / r ≤ 540 * (ε / 5000) := by rw [div_le_iff₀ h0]; linarith
    rw [hy]; linarith
  -- the places of an atom
  have mid : ∀ {κ a b : Space3}, ‖κ‖ ≤ R → ‖a‖ ≤ ‖p‖ + ‖p'‖ → ‖b‖ ≤ ‖M.μ₁ • P₀ + (1 / 2 : ℝ) • (p + p')‖ + ‖M.μ₂ • P₀ - (1 / 2 : ℝ) • (p + p')‖ → ‖κ + a - b‖ ≤ C := fun {κ a b} h1 h2 h3 => by
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    rw [hC]; linarith
  have half : ∀ {a b : Space3}, ‖a‖ ≤ ‖p‖ + ‖p'‖ → ‖b‖ ≤ ‖p‖ + ‖p'‖ → ‖(1 / 2 : ℝ) • (a + b)‖ ≤ ‖p‖ + ‖p'‖ := fun {a b} h1 h2 => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [norm_add_le a b]
  have near₁ : ∀ T a, ‖((BraggBeams.gaussian (BraggLasers.square Ω0 Ω0 Ω0 0 0) M P₀ p p' b).flying₁ M P₀ p p' T).site a‖ ≤ ‖p‖ + ‖p'‖ := fun T a => by
    fin_cases a
    · change ‖p‖ ≤ _; linarith [norm_nonneg p']
    · change ‖p'‖ ≤ _; linarith [norm_nonneg p]
  have near₂ : ∀ T a, ‖((BraggBeams.gaussian (BraggLasers.square Ω0 Ω0 Ω0 0 0) M P₀ p p' b).flying₂ M P₀ p p' T).site a‖ ≤ ‖p‖ + ‖p'‖ := fun T a => by
    fin_cases a
    · change ‖-p‖ ≤ _; rw [norm_neg]; linarith [norm_nonneg p']
    · change ‖-p'‖ ≤ _; rw [norm_neg]; linarith [norm_nonneg p]
  refine ⟨_, ⟨_, b, Ω, bpos, fun _ => ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, rfl⟩, ⟨BeamProfile.uniformContinuous_gaussian _ bpos.ne', BeamProfile.uniformContinuous_gaussian _ bpos.ne', BeamProfile.uniformContinuous_gaussian _ bpos.ne', BeamProfile.uniformContinuous_gaussian _ bpos.ne'⟩, fits b b2, fun T₁ T₂ => ?_⟩
  obtain ⟨F₁, w₁, V₁, d₁, h₁⟩ := ((BraggBeams.gaussian (BraggLasers.square Ω0 Ω0 Ω0 0 0) M P₀ p p' b).flying₁ M P₀ p p' T₁).exists_light_all (z := ε / 10) (R := R)
    (D₁ := (fun κ => κ.fst) '' bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) Ω0 (by positivity) y0.le (rc T₁ T₂).1 (fun _ => rfl) (fun _ => rfl) A1 A2 (gaussian_le_one _ _) (gaussian_le_one _ _)
    (by rintro _ ⟨κ, hκ, rfl⟩; exact (inside κ hκ).1)
    (by rintro _ ⟨κ, hκ, rfl⟩ a; exact flat (mid (inside κ hκ).1 (near₁ T₁ a) (by linarith [norm_nonneg (M.μ₂ • P₀ - (1 / 2 : ℝ) • (p + p'))])))
    (by rintro _ ⟨κ, hκ, rfl⟩ c; exact flat (mid (inside κ hκ).1 (half (near₁ T₁ _) (near₁ T₁ _)) (by linarith [norm_nonneg (M.μ₂ • P₀ - (1 / 2 : ℝ) • (p + p'))]))) red₁ q0 β0₁
  obtain ⟨F₂, w₂, V₂, d₂, h₂⟩ := ((BraggBeams.gaussian (BraggLasers.square Ω0 Ω0 Ω0 0 0) M P₀ p p' b).flying₂ M P₀ p p' T₂).exists_light_all (z := ε / 10) (R := R)
    (D₁ := (fun κ => κ.snd) '' bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) Ω0 (by positivity) y0.le (rc T₁ T₂).2 (fun _ => rfl) (fun _ => rfl) A1 A2 (gaussian_le_one _ _) (gaussian_le_one _ _)
    (by rintro _ ⟨κ, hκ, rfl⟩; exact (inside κ hκ).2)
    (by rintro _ ⟨κ, hκ, rfl⟩ a; exact flat (mid (inside κ hκ).2 (near₂ T₂ a) (by linarith [norm_nonneg (M.μ₁ • P₀ + (1 / 2 : ℝ) • (p + p'))])))
    (by rintro _ ⟨κ, hκ, rfl⟩ c; exact flat (mid (inside κ hκ).2 (half (near₂ T₂ _) (near₂ T₂ _)) (by linarith [norm_nonneg (M.μ₁ • P₀ + (1 / 2 : ℝ) • (p + p'))]))) red₂ q0 β0₂
  refine ⟨F₁, F₂, w₁, V₁, 4 * y, w₂, V₂, d₁, d₂, fun {ρ₁ ρ₂ X₁ X₂ Γ₁ Γ₂ K₁ K₂ _ _ _ _ _ _ _ _ r₁ r₂ x₁ x₂ γ₁ γ₂} N₁ N₂ M₁ M₂ {photon₁ photon₂} hq₁ hq₂ hβ₁ hβ₂ R₁ R₂ inj₁ inj₂ => ?_⟩
  obtain ⟨ℓ₁, e₁, i₁, c₁, o₁⟩ := h₁ N₁ M₁ hq₁ hβ₁ R₁ inj₁
  obtain ⟨ℓ₂, e₂, i₂, c₂, o₂⟩ := h₂ N₂ M₂ hq₂ hβ₂ R₂ inj₂
  refine ⟨ℓ₁, ℓ₂, e₁, e₂, i₁, i₂, c₁, c₂, ?_⟩
  have s₁ := small (rc T₁ T₂).1 (by rw [flying₁_recoil]; exact slow _ m1 (by unfold TwoMasses.total; linarith))
  have s₂ := small (rc T₁ T₂).2 (by rw [flying₂_recoil]; exact slow _ m2 (by unfold TwoMasses.total; linarith))
  linarith

/-- **Light that is good enough exists.** For any `ε > 0` the window may have a radius up to the part `θ₀` of the momentum `|p' - p|` that the lasers give. Then there are pulses in Gaussian beams that cost at most `ε`. These beams are uniformly continuous, as `light_trials_two_gaussian_chsh_square` asks. Each is made of two beams of
light, for any photon momenta of the first beams, below the resonance or above it as `red₁` and `red₂` tell. The atoms emit photons into the modes `M₁` and `M₂` of the light field, whatever these are. The lasers of both atoms together are off by at most `ε`. -/
theorem exists_light_beams {ε : ℝ} (hε : 0 < ε) : ∃ θ₀ > (0 : ℝ), ∀ (M : TwoMasses) (P₀ : Space3) {p p' : Space3} {w : ℝ}, p ≠ p' → 0 < w → w ≤ θ₀ * ‖p' - p‖ →
    ∃ E : PulseErrors, E.cost (M.ħ * ‖p' - p‖ * w / M.total) ≤ ε ∧ E.mismatch ^ 2 ≤ ε ∧
      ∀ {r₀ : ℝ}, 0 < r₀ → ∀ (η : ℝ) (photon₁ photon₂ : Space3) (red₁ red₂ : Bool) {K₁ K₂ : Type} [Fintype K₁] [Fintype K₂] [DecidableEq K₁] [DecidableEq K₂] (M₁ : FieldModes K₁) (M₂ : FieldModes K₂), ∃ B : BraggBeams, B.IsGaussian M P₀ p p' ∧ B.Uniform ∧ (B.sequence M).Fits E 0 P₀ p p' (Metric.ball P₀ w) r₀ ∧
        ∀ (T₁ T₂ : ℝ) {ρ₁ ρ₂ X₁ X₂ Γ₁ Γ₂ : Type} [Fintype X₁] [Fintype X₂] [Fintype Γ₁] [Fintype Γ₂] {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {x₁ : X₁ → ℤ} {x₂ : X₂ → ℤ} {γ₁ : Γ₁ → ℤ} {γ₂ : Γ₂ → ℤ} (N₁ N₂ : ℕ),
          Rungs r₁ (fun b => some (x₁ b)) → Rungs r₂ (fun b => some (x₂ b)) → Function.Injective γ₁ → Function.Injective γ₂ →
          ∃ (ℓ₁ : LightAtom (B.flying₁ M P₀ p p' T₁) r₁ (dressedRung (Γ := Γ₁) (K := K₁) (N := N₁) x₁)) (ℓ₂ : LightAtom (B.flying₂ M P₀ p p' T₂) r₂ (dressedRung (Γ := Γ₂) (K := K₂) (N := N₂) x₂)) (w₁ V₁ Y w₂ V₂ : ℝ),
            ℓ₁.InField M₁ γ₁ photon₁ ∧ ℓ₂.InField M₂ γ₂ photon₂ ∧ (ℓ₁.mirror.D < 0 ↔ red₁ = true) ∧ (ℓ₂.mirror.D < 0 ↔ red₂ = true) ∧ ℓ₁.Beams ((fun κ => κ.fst) '' bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) 1 w₁ 0 V₁ M₁.rate Y 1 1 ∧
            ℓ₂.Beams ((fun κ => κ.snd) '' bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) 1 w₂ 0 V₂ M₂.rate Y 1 1 ∧
            ℓ₁.off w₁ 0 V₁ M₁.rate Y + ℓ₂.off w₂ 0 V₂ M₂.rate Y ≤ ε := by
  obtain ⟨θ₀, hθ, h⟩ := exists_light_beams_all hε
  refine ⟨θ₀, hθ, fun M P₀ p p' w hp hw hwq => ?_⟩
  obtain ⟨E, cost, mis, h⟩ := h M P₀ hp hw hwq
  refine ⟨E, cost, mis, fun {r₀} hr₀ η photon₁ photon₂ red₁ red₂ K₁ K₂ _ _ _ _ M₁ M₂ => ?_⟩
  obtain ⟨B, gB, uB, fits, h⟩ := h hr₀ η (le_max_of_le_left (norm_nonneg photon₁) : 0 ≤ max ‖photon₁‖ ‖photon₂‖) M₁.rate_nonneg M₂.rate_nonneg red₁ red₂
  refine ⟨B, gB, uB, fits, fun T₁ T₂ ρ₁ ρ₂ X₁ X₂ Γ₁ Γ₂ _ _ _ _ r₁ r₂ x₁ x₂ γ₁ γ₂ N₁ N₂ R₁ R₂ inj₁ inj₂ => ?_⟩
  obtain ⟨F₁, F₂, w₁, V₁, Y, w₂, V₂, d₁, d₂, h⟩ := h T₁ T₂
  obtain ⟨ℓ₁, ℓ₂, e₁, e₂, i₁, i₂, c₁, c₂, o⟩ := h N₁ N₂ M₁ M₂ (le_max_left _ _) (le_max_right _ _) le_rfl le_rfl R₁ R₂ inj₁ inj₂
  exact ⟨ℓ₁, ℓ₂, w₁, V₁, Y, w₂, V₂, e₁, e₂, by rw [i₁.1]; exact d₁, by rw [i₂.1]; exact d₂, c₁, c₂, o⟩

end PhyslibColdAtoms.Scattering
