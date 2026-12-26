/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.OutsideStays
import PhyslibColdAtoms.Scattering.SquareTrials

/-!
# The counts of the selected momenta don't notice the other atoms

## Overview

The theorems on real pulses follow the part of a pair with the selected momenta. Most pairs of a trial are elsewhere: atoms that didn't scatter, or that scattered in other directions. The same pulses act on them. This file proves
that after long flights they add nothing to the counts of the selected momenta, on any rung, for all wanders of the laser phases at once.

## Key results

* `UniformBeams` : the four beams are uniformly continuous. `BeamProfile.uniformContinuous_gaussian` : Gaussian beams are.
* `KeepsWindows` : flights that keep every smooth window of offsets, whatever the lasers are.
* `KeepsWindows.rest_out`, `eventually_rest_out` : **atoms that start outside a compact set of offsets give no counts in it**, up to any small number.
* `eventually_counts_near` : the counts of the whole pair and of its selected part come as close as we like.
* `eventually_counts_ge` : at least nine tenths of the selected part are counted.

## Hypotheses

Those of `Sequence`, and uniformly continuous beams. The rest of the wave settles to fixed momenta, up to phases. This is a limit for long flights, with no rate.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate

/-- **A Gaussian beam is uniformly continuous.** -/
lemma BeamProfile.uniformContinuous_gaussian (κ₀ : Space3) {b : ℝ} (hb : b ≠ 0) : UniformContinuous (BeamProfile.gaussian κ₀ b).strength := by
  refine (BeamProfile.gaussian κ₀ b).cont.uniformContinuous_of_tendsto_cocompact (x := 0) ?_
  have h1 : Tendsto (fun κ : Space3 => ‖κ - κ₀‖) (cocompact Space3) atTop := by
    refine tendsto_atTop_mono (fun κ => norm_sub_norm_le κ κ₀) ?_
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-‖κ₀‖) (tendsto_norm_cocompact_atTop (E := Space3))
  have h2 : Tendsto (fun κ : Space3 => ‖κ - κ₀‖ ^ 2 / b ^ 2) (cocompact Space3) atTop := ((tendsto_pow_atTop two_ne_zero).comp h1).atTop_div_const (by positivity)
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp h2

lemma mult_swap {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [MeasurableSpace S] [BorelSpace S] [FiniteDimensional ℝ S] {m m' : S → ℂ} (h : Tame m) (h' : Tame m') (f : Packet S) :
    mult m (mult m' f) = mult m' (mult m f) := by
  rw [mult_mult h h', mult_mult h' h]; simp only [mul_comm]

/-- The beams of both atoms are uniformly continuous. -/
structure UniformBeams (A₁ A₂ : FlyingAtom) : Prop where
  mirror₁ : UniformContinuous A₁.mirrorBeam.strength
  mirror₂ : UniformContinuous A₂.mirrorBeam.strength
  split₁ : UniformContinuous A₁.splitBeam.strength
  split₂ : UniformContinuous A₂.splitBeam.strength

variable {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂] {A₁ A₂ : FlyingAtom} {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {B X K Y : ℝ} {σ ρ₀ ρ' : ℝ} {D : Set (Both Space3 Space3)}

omit [Fintype ρ₁] [Fintype ρ₂] in
/-- The profile of a pair of beams. -/
lemma uniform_pair_profile {L₁ : Lasers (Fin 2 ⊕ ρ₁) Space3} {L₂ : Lasers (Fin 2 ⊕ ρ₂) Space3} (h₁ : ∀ i j, UniformContinuous (L₁.profile i j)) (h₂ : ∀ i j, UniformContinuous (L₂.profile i j))
    (i j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) : UniformContinuous ((pairLasers L₁ L₂).profile i j) := by
  have c1 : UniformContinuous fun κ : Both Space3 Space3 => κ.fst := (WithLp.fstL 2 ℝ Space3 Space3).uniformContinuous
  have c2 : UniformContinuous fun κ : Both Space3 Space3 => κ.snd := (WithLp.sndL 2 ℝ Space3 Space3).uniformContinuous
  by_cases h : i.2 = j.2
  · simp only [pairLasers, ite_eq_left h]; exact (h₁ _ _).comp c1
  · simp only [pairLasers, ite_eq_right h]; exact (h₂ _ _).comp c2

lemma uniform_profile {g : Space3 → ℝ} (h : UniformContinuous g) (c : ℝ) : UniformContinuous fun v => ((g (c • v) : ℝ) : ℂ) :=
  Complex.ofRealCLM.uniformContinuous.comp (h.comp (uniformContinuous_const_smul c))

/-- A smooth window during two pulses and the free flight between them. -/
lemma window_two_le {S ι : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] [Fintype ι] {h : S → ℂ} (th : Tame h) {E : ι → S → ℝ} (mE : ∀ j, Measurable (E j))
    {x y x' y' : ι → Packet S} {ε : ℝ} (e0 : 0 ≤ ε) (k1 : sizeOf₂ (fun i => mult h (y i)) ≤ sizeOf₂ (fun i => mult h (x i)) + ε / 2 * sizeOf₂ x)
    (k2 : sizeOf₂ (fun i => mult h (y' i)) ≤ sizeOf₂ (fun i => mult h (x' i)) + ε / 2 * sizeOf₂ x') (s : sizeOf₂ y ≤ sizeOf₂ x) (free : ∀ j, x' j = mult (fun κ => ph (E j κ)) (y j)) :
    sizeOf₂ (fun i => mult h (y' i)) ≤ sizeOf₂ (fun i => mult h (x i)) + ε * sizeOf₂ x := by
  have f1 : sizeOf₂ (fun i => mult h (x' i)) = sizeOf₂ fun i => mult h (y i) := by
    refine Eq.trans ?_ (sizeOf₂_phase mE fun i => mult h (y i))
    congr 1; funext i
    rw [free i, mult_swap th (tame_ph (mE i))]
  have f2 : sizeOf₂ x' = sizeOf₂ y := by rw [funext free]; exact sizeOf₂_phase mE _
  rw [f1, f2] at k2
  have := mul_le_mul_of_nonneg_left s (half_pos (lt_of_lt_of_le one_pos (le_refl (1 : ℝ)))).le
  nlinarith

omit [Fintype ρ₁] [Fintype ρ₂] in
lemma mirror_profile_uniform (u : UniformBeams A₁ A₂) (ϑ₁ ϑ₂ : ℝ → ℝ) : ∀ i j, UniformContinuous ((pairLasers (A₁.mirrorSwept r₁ ϑ₁) (A₂.mirrorSwept r₂ ϑ₂)).profile i j) :=
  uniform_pair_profile (fun _ _ => uniform_profile u.mirror₁ _) fun _ _ => uniform_profile u.mirror₂ _

omit [Fintype ρ₁] [Fintype ρ₂] in
lemma split_profile_uniform (u : UniformBeams A₁ A₂) (φ₁ φ₂ : ℝ) (ϑ₁ ϑ₂ : ℝ → ℝ) : ∀ i j, UniformContinuous ((pairLasers (A₁.splitSwept r₁ φ₁ ϑ₁) (A₂.splitSwept r₂ φ₂ ϑ₂)).profile i j) :=
  uniform_pair_profile (fun _ _ => uniform_profile u.split₁ _) fun _ _ => uniform_profile u.split₂ _

/-- A family of lasers with the same beams and the same bounds. -/
lemma eventually_window_family {S ι α : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] [Fintype ι] {h : S → ℂ} (wh : Window h) {F : α → Lasers ι S} (w₀ : α)
    (e : ∀ w, (F w).profile = (F w₀).profile) (uG : ∀ i j, UniformContinuous ((F w₀).profile i j)) {M B : ℝ} (M0 : 0 ≤ M) (reg : ∀ w, (F w).Regular M B) (H : ∀ w, (F w).Hermitian) {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ w a, (F w).Moves T s₀ s₁ a → sizeOf₂ (fun i => mult h (a s₁ i)) ≤ sizeOf₂ (fun i => mult h (a s₀ i)) + ε * sizeOf₂ (a s₀) := by
  filter_upwards [Lasers.Moves.window_le wh uG M0 (reg w₀).profile_le hs hε] with T k w a ha
  exact k (F w) (e w) (reg w) (H w) a ha

omit [Fintype ρ₁] [Fintype ρ₂] in
lemma pair_profile_congr {L₁ L₁' : Lasers (Fin 2 ⊕ ρ₁) Space3} {L₂ L₂' : Lasers (Fin 2 ⊕ ρ₂) Space3} (h₁ : L₁.profile = L₁'.profile) (h₂ : L₂.profile = L₂'.profile) :
    (pairLasers L₁ L₂).profile = (pairLasers L₁' L₂').profile := by
  funext i j v; simp only [pairLasers, h₁, h₂]

/-- The mirror pulses, for all wanders at once. -/
lemma eventually_window_mirror (c₁ : A₁.Careful r₁ B X K) (c₂ : A₂.Careful r₂ B X K) (u : UniformBeams A₁ A₂) (T0 : 0 ≤ σ) {h : Both Space3 Space3 → ℂ} (wh : Window h) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ (W : Wander) (a : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)), (pairLasers (A₁.mirrorSwept r₁ W.mirror₁) (A₂.mirrorSwept r₂ W.mirror₂)).Moves T 0 σ a →
      sizeOf₂ (fun i => mult h (a σ i)) ≤ sizeOf₂ (fun i => mult h (a 0 i)) + ε * sizeOf₂ (a 0) := by
  obtain ⟨M, M0, reg⟩ := sweeps_regular_all c₁ c₂ 0 0
  exact eventually_window_family wh (F := fun W : Wander => pairLasers (A₁.mirrorSwept r₁ W.mirror₁) (A₂.mirrorSwept r₂ W.mirror₂)) ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩
    (fun _ => pair_profile_congr rfl rfl) (mirror_profile_uniform u _ _) M0 (fun W => (reg W).1.1) (fun _ => pairLasers_hermitian swept_hermitian swept_hermitian) T0 hε

/-- The splitting pulses, for all wanders at once. -/
lemma eventually_window_split (c₁ : A₁.Careful r₁ B X K) (c₂ : A₂.Careful r₂ B X K) (u : UniformBeams A₁ A₂) (R0 : ρ₀ ≤ ρ') {h : Both Space3 Space3 → ℂ} (wh : Window h) (φ₁ φ₂ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ (W : Wander) (b : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)), (pairLasers (A₁.splitSwept r₁ φ₁ W.split₁) (A₂.splitSwept r₂ φ₂ W.split₂)).Moves T ρ₀ ρ' b →
      sizeOf₂ (fun i => mult h (b ρ' i)) ≤ sizeOf₂ (fun i => mult h (b ρ₀ i)) + ε * sizeOf₂ (b ρ₀) := by
  obtain ⟨M, M0, reg⟩ := sweeps_regular_all c₁ c₂ φ₁ φ₂
  exact eventually_window_family wh (F := fun W : Wander => pairLasers (A₁.splitSwept r₁ φ₁ W.split₁) (A₂.splitSwept r₂ φ₂ W.split₂)) ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩
    (fun _ => pair_profile_congr rfl rfl) (split_profile_uniform u φ₁ φ₂ _ _) M0 (fun W => (reg W).1.2) (fun _ => pairLasers_hermitian swept_hermitian swept_hermitian) R0 hε

/-- A smooth window during a whole flight: the atoms in it don't become more, up to any small part of the whole. -/
lemma eventually_window_flight (c₁ : A₁.Careful r₁ B X K) (c₂ : A₂.Careful r₂ B X K) (u : UniformBeams A₁ A₂) (T0 : 0 ≤ σ) (R0 : ρ₀ ≤ ρ') {h : Both Space3 Space3 → ℂ} (wh : Window h) {t : ℕ → ℝ}
    (ht : Tendsto t atTop atTop) (φ₁ φ₂ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ {W : Wander} {a b : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)}, SweptFlight A₁ A₂ r₁ r₂ W (t n) σ ρ₀ ρ' φ₁ φ₂ a b →
      sizeOf₂ (fun i => mult h (b ρ' i)) ≤ sizeOf₂ (fun i => mult h (a 0 i)) + ε * sizeOf₂ (a 0) := by
  have w1 := ht.eventually (eventually_window_mirror c₁ c₂ u T0 wh (half_pos hε))
  have w2 := (ht.const_mul_atTop two_pos).eventually (eventually_window_split c₁ c₂ u R0 wh φ₁ φ₂ (half_pos hε))
  obtain ⟨M, M0, reg⟩ := sweeps_regular_all c₁ c₂ φ₁ φ₂
  filter_upwards [w1, w2] with n k1 k2 W a b fly
  obtain ⟨⟨Q1, Q2⟩, Q3, -⟩ := reg W
  exact window_two_le wh.tame (fun j => ((Q3.energy j).measurable.const_mul (t n)).neg) hε.le (k1 W a fly.mirror) (k2 W b fly.split)
    (fly.mirror.sizeOf₂_le Q1 (pairLasers_hermitian swept_hermitian swept_hermitian) ⟨T0, le_rfl⟩) fly.flight

/-- A start that is mostly the packets `R`, up to phases, in a smooth window that leaves little of `R`. -/
lemma start_window_le {ι : Type*} [Fintype ι] {h : Both Space3 Space3 → ℂ} (th : Tame h) (h2 : ∀ κ, ‖h κ‖ ≤ 1) {x R : ι → Packet (Both Space3 Space3)} {θ : ι → Both Space3 Space3 → ℝ} (mθ : ∀ j, Measurable (θ j)) {d e : ℝ}
    (hd : sizeOf₂ (x - fun j => mult (fun κ => ph (θ j κ)) (R j)) ≤ d) (he : sizeOf₂ (fun j => mult h (R j)) ≤ e) : sizeOf₂ x ≤ d + sizeOf₂ R ∧ sizeOf₂ (fun i => mult h (x i)) ≤ d + e := by
  obtain ⟨g, hg⟩ : ∃ g, g = fun j => mult (fun κ => ph (θ j κ)) (R j) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = x - g := ⟨_, rfl⟩
  have er : x = y + g := by rw [hy, sub_add_cancel]
  rw [← hg, ← hy] at hd
  have sg : sizeOf₂ g = sizeOf₂ R := by rw [hg]; exact sizeOf₂_phase mθ R
  have hd1 : sizeOf₂ (fun i => mult h (y i)) ≤ sizeOf₂ y := Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) ((norm_mult_le th.meas h2 (y i)).trans_eq (one_mul _)) 2)
  have hg1 : sizeOf₂ (fun i => mult h (g i)) = sizeOf₂ fun i => mult h (R i) := by
    refine Eq.trans ?_ (sizeOf₂_phase mθ fun i => mult h (R i))
    congr 1; funext i
    rw [hg, mult_swap th (tame_ph (mθ i))]
  refine ⟨by rw [er]; exact (sizeOf₂_add_le _ _).trans (add_le_add hd sg.le), ?_⟩
  have e : (fun i => mult h (x i)) = (fun i => mult h (y i)) + fun i => mult h (g i) := by funext i; rw [er, Pi.add_apply, Pi.add_apply, map_add]
  rw [e]
  exact (sizeOf₂_add_le _ _).trans (add_le_add (hd1.trans hd) (hg1.le.trans he))

/-- The counts in a set on which the window is 1. -/
lemma sum_countIn_le_window {ι : Type*} [Fintype ι] {h : Both Space3 Space3 → ℂ} (th : Tame h) (h2 : ∀ κ, ‖h κ‖ ≤ 1) (mD : MeasurableSet D) (h1 : ∀ κ ∈ D, h κ = 1) (x : ι → Packet (Both Space3 Space3)) :
    ∑ j, countIn D (x j) ≤ sizeOf₂ (fun i => mult h (x i)) ^ 2 := by
  rw [sizeOf₂_sq]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_mult_sq th, countIn, ← integral_indicator mD]
  refine integral_mono ((integrable_norm_sq_packet _).indicator mD) ?_ fun κ => ?_
  · refine (integrable_norm_sq_packet (x j)).bdd_mul (c := 1) (th.meas.norm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun κ => ?_)
    rw [Real.norm_of_nonneg (by positivity)]; exact pow_le_one₀ (norm_nonneg _) (h2 κ)
  · by_cases hκ : κ ∈ D
    · simp only [indicator_of_mem hκ, h1 κ hκ, norm_one, one_pow, one_mul]; exact le_rfl
    · simp only [indicator_of_notMem hκ]; positivity

/-- **Flights that keep every smooth window of offsets**: from the start `start n`, all ends `y` with `P n y` have no more atoms in the window than the start, up to as little as we like after long flights. -/
def KeepsWindows {ι : Type*} [Fintype ι] (start : ℕ → ι → Packet (Both Space3 Space3)) (P : ℕ → (ι → Packet (Both Space3 Space3)) → Prop) : Prop :=
  ∀ h : Both Space3 Space3 → ℂ, Window h → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y, P n y → sizeOf₂ (fun i => mult h (y i)) ≤ sizeOf₂ (fun i => mult h (start n i)) + ε

/-- A start that is the packets `R` up to phases has a bounded size. -/
lemma eventually_size_le {ι : Type*} [Fintype ι] {start : ℕ → ι → Packet (Both Space3 Space3)} {R : ι → Packet (Both Space3 Space3)} {θ : ℕ → ι → Both Space3 Space3 → ℝ} (mθ : ∀ n j, Measurable (θ n j))
    (settles : Tendsto (fun n => sizeOf₂ (start n - fun j => mult (fun κ => ph (θ n j κ)) (R j))) atTop (𝓝 0)) : ∀ᶠ n in atTop, sizeOf₂ (start n) ≤ 1 + sizeOf₂ R := by
  filter_upwards [settles.eventually (gt_mem_nhds one_pos)] with n hn
  have k := sizeOf₂_add_le (start n - fun j => mult (fun κ => ph (θ n j κ)) (R j)) fun j => mult (fun κ => ph (θ n j κ)) (R j)
  rw [sub_add_cancel, sizeOf₂_phase (mθ n) R] at k
  linarith

/-- A loss that is a small part of the start is small. -/
lemma KeepsWindows.of_flights {ι : Type*} [Fintype ι] {start : ℕ → ι → Packet (Both Space3 Space3)} {P : ℕ → (ι → Packet (Both Space3 Space3)) → Prop}
    (w : ∀ {h : Both Space3 Space3 → ℂ}, Window h → ∀ {ε : ℝ}, 0 < ε → ∀ᶠ n in atTop, ∀ y, P n y → sizeOf₂ (fun i => mult h (y i)) ≤ sizeOf₂ (fun i => mult h (start n i)) + ε * sizeOf₂ (start n)) {N : ℝ} (N0 : 0 < N)
    (hN : ∀ᶠ n in atTop, sizeOf₂ (start n) ≤ N) : KeepsWindows start P := fun h wh ε hε => by
  filter_upwards [w wh (show 0 < ε / N by positivity), hN] with n h1 h2 y hy
  have q : ε / N * sizeOf₂ (start n) ≤ ε := (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by field_simp)
  linarith [h1 y hy]

/-- The flights in lasers whose phases wander keep every window, for all wanders at once. -/
lemma keepsWindows_swept (c₁ : A₁.Careful r₁ B X K) (c₂ : A₂.Careful r₂ B X K) (u : UniformBeams A₁ A₂) (T0 : 0 ≤ σ) (R0 : ρ₀ ≤ ρ') {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (φ₁ φ₂ : ℝ)
    {start : ℕ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} {N : ℝ} (N0 : 0 < N) (hN : ∀ᶠ n in atTop, sizeOf₂ (start n) ≤ N) :
    KeepsWindows start fun n y => ∃ (W : Wander) (a b : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)), SweptFlight A₁ A₂ r₁ r₂ W (t n) σ ρ₀ ρ' φ₁ φ₂ a b ∧ a 0 = start n ∧ b ρ' = y :=
  KeepsWindows.of_flights (fun {h} wh {ε} hε => by
    filter_upwards [eventually_window_flight c₁ c₂ u T0 R0 wh ht φ₁ φ₂ hε] with n k y hy
    obtain ⟨W, a, b, fly, a0, rfl⟩ := hy
    rw [← a0]; exact k fly) N0 hN

/-- **Atoms that start outside a compact set of offsets give no counts in it**, in any state, for all flights that keep the windows. -/
theorem KeepsWindows.rest_out {ι : Type*} [Fintype ι] {rest : ℕ → ι → Packet (Both Space3 Space3)} {P : ℕ → (ι → Packet (Both Space3 Space3)) → Prop} (keep : KeepsWindows rest P) {k : Set (Both Space3 Space3)} (ck : IsCompact k) (hD : D ⊆ k)
    (mD : MeasurableSet D) {R : ι → Packet (Both Space3 Space3)} (hR : ∀ j, ∀ᵐ κ, κ ∈ k → R j κ = 0) {θ : ℕ → ι → Both Space3 Space3 → ℝ} (mθ : ∀ n j, Measurable (θ n j))
    (settles : Tendsto (fun n => sizeOf₂ (rest n - fun j => mult (fun κ => ph (θ n j κ)) (R j))) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ y, P n y → ∑ j, countIn D (y j) ≤ ε ^ 2 := by
  obtain ⟨h, wh, h1, h2, h3⟩ := exists_window ck R hR (show 0 < ε / 4 by positivity)
  filter_upwards [keep h wh _ (show 0 < ε / 4 by positivity), settles.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity))] with n k1 k3 y hy
  obtain ⟨-, s1⟩ := start_window_le wh.tame h2 (mθ n) k3.le h3
  have fin : sizeOf₂ (fun i => mult h (y i)) ≤ ε := by linarith [k1 y hy]
  exact (sum_countIn_le_window wh.tame h2 mD (fun κ hκ => h1 κ (hD hκ)) _).trans (pow_le_pow_left₀ (sizeOf₂_nonneg _) fin 2)

/-- The same for all wanders of the laser phases at once. -/
theorem eventually_rest_out (c₁ : A₁.Careful r₁ B X K) (c₂ : A₂.Careful r₂ B X K) (u : UniformBeams A₁ A₂) (T0 : 0 ≤ σ) (R0 : ρ₀ ≤ ρ') {k : Set (Both Space3 Space3)} (ck : IsCompact k) (hD : D ⊆ k)
    (mD : MeasurableSet D) {R : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} (hR : ∀ j, ∀ᵐ κ, κ ∈ k → R j κ = 0) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    {rest : ℕ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} {θ : ℕ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Both Space3 Space3 → ℝ} (mθ : ∀ n j, Measurable (θ n j))
    (settles : Tendsto (fun n => sizeOf₂ (rest n - fun j => mult (fun κ => ph (θ n j κ)) (R j))) atTop (𝓝 0)) (φ₁ φ₂ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ {W : Wander} {a b : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)}, SweptFlight A₁ A₂ r₁ r₂ W (t n) σ ρ₀ ρ' φ₁ φ₂ a b → a 0 = rest n →
      ∑ j, countIn D (b ρ' j) ≤ ε ^ 2 := by
  have keep := keepsWindows_swept c₁ c₂ u T0 R0 ht φ₁ φ₂ (by linarith [sizeOf₂_nonneg R]) (eventually_size_le mθ settles)
  filter_upwards [keep.rest_out ck hD mD hR mθ settles hε] with n h W a b fly a0
  exact h _ ⟨W, a, b, fly, a0, rfl⟩

/-- Two packets that differ by one with few counts have close counts. -/
lemma abs_countIn_add_sub_le {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {D : Set S} (mD : MeasurableSet D) (f g : Packet S)
    {Z ε : ℝ} (hZ : ‖f‖ ≤ Z) (e0 : 0 ≤ ε) (hg : countIn D g ≤ ε ^ 2) : |countIn D (f + g) - countIn D f| ≤ ε * (2 * Z + ε) := by
  classical
  obtain ⟨P, hP⟩ : ∃ P : Packet S →L[ℂ] Packet S, P = mult (D.indicator fun _ => (1 : ℂ)) := ⟨_, rfl⟩
  have eP : ∀ g, countIn D g = ‖P g‖ ^ 2 := fun g => by rw [hP, countIn_eq mD]
  have nP : ‖P f‖ ≤ Z := by
    rw [hP]
    exact ((norm_mult_le (measurable_const.indicator mD) (C := 1) (fun x => by by_cases h : x ∈ D <;> simp [h]) f).trans_eq (one_mul _)).trans hZ
  rw [eP] at hg
  have g1 : ‖P g‖ ≤ ε := (sq_le_sq₀ (norm_nonneg _) e0).1 hg
  rw [eP, eP, map_add, sq_sub_sq, abs_mul]
  have a1 : |‖P f + P g‖ - ‖P f‖| ≤ ε := (abs_norm_sub_norm_le _ _).trans (by rwa [add_sub_cancel_left])
  have a2 : |‖P f + P g‖ + ‖P f‖| ≤ 2 * Z + ε := by
    rw [abs_of_nonneg (by positivity)]; linarith [norm_add_le (P f) (P g)]
  rw [mul_comm]
  exact mul_le_mul a1 a2 (abs_nonneg _) e0

/-- **The counts of the whole pair and of its selected part** come as close as we like after long flights. -/
theorem eventually_counts_near (Q : Sequence A₁ A₂ r₁ r₂ B X K Y σ ρ₀ ρ' D) (u : UniformBeams A₁ A₂) {k : Set (Both Space3 Space3)} (ck : IsCompact k) (hD : D ⊆ k) (mD : MeasurableSet D)
    {R : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} (hR : ∀ j, ∀ᵐ κ, κ ∈ k → R j κ = 0) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    {rest : ℕ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} {θ : ℕ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Both Space3 Space3 → ℝ} (mθ : ∀ n j, Measurable (θ n j))
    (settles : Tendsto (fun n => sizeOf₂ (rest n - fun j => mult (fun κ => ph (θ n j κ)) (R j))) atTop (𝓝 0)) {ψ : ℕ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)} {Z : ℝ}
    (hψ : ∀ᶠ n in atTop, sizeOf₂ (ψ n) ≤ Z) (φ₁ φ₂ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ {d₁ d₂ : Drift} {a b a' b' : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)}, (d₁.both d₂).Within A₁ A₂ Y →
      SweptFlight A₁ A₂ r₁ r₂ (d₁.both d₂) (t n) σ ρ₀ ρ' φ₁ φ₂ a b → SweptFlight A₁ A₂ r₁ r₂ (d₁.both d₂) (t n) σ ρ₀ ρ' φ₁ φ₂ a' b' → a 0 = extend (ψ n) + rest n → a' 0 = extend (ψ n) →
      ∀ j, |countIn D (b ρ' j) - countIn D (b' ρ' j)| ≤ ε := by
  have T0 : 0 ≤ σ := A₁.mirror.duration_nonneg.trans Q.time.mirror₁
  have R0 : ρ₀ ≤ ρ' := by linarith [A₁.split.duration_nonneg, Q.time.before₁, Q.time.after₁]
  obtain ⟨n₀, hn₀⟩ := hψ.exists
  have Z0 : 0 ≤ Z := (sizeOf₂_nonneg _).trans hn₀
  obtain ⟨e, he⟩ : ∃ e, e = min 1 (ε / (2 * Z + 1)) := ⟨_, rfl⟩
  have e0 : 0 < e := by rw [he]; positivity
  have e1 : e ≤ 1 := by rw [he]; exact min_le_left _ _
  have e2 : e * (2 * Z + 1) ≤ ε := by rw [← le_div_iff₀ (by positivity), he]; exact min_le_right _ _
  filter_upwards [eventually_rest_out Q.first Q.second u T0 R0 ck hD mD hR ht mθ settles φ₁ φ₂ e0, hψ] with n h1 h2 d₁ d₂ a b a' b' hW fly fly' a0 a0' j
  obtain ⟨a'', b'', fly'', a0''⟩ := exists_sweptFlight Q.first Q.second hW (t n) T0 R0 φ₁ φ₂ (rest n)
  have add : SweptFlight A₁ A₂ r₁ r₂ (d₁.both d₂) (t n) σ ρ₀ ρ' φ₁ φ₂ (a' + a'') (b' + b'') := by
    have p := fly'.pulses.add fly''.pulses
    exact ⟨p.mirror, p.split, p.flight⟩
  have same := (fly.unique Q.first Q.second T0 add (by rw [a0, Pi.add_apply, a0', a0''])).2 ρ' ⟨R0, le_rfl⟩
  obtain ⟨_, m₁, n₁⟩ := swept_oneAtom Q.first φ₁ hW.cont.1 hW.cont.2.2.1
  obtain ⟨_, m₂, n₂⟩ := swept_oneAtom Q.second φ₂ hW.cont.2.1 hW.cont.2.2.2
  have size := fly'.pulses.size_eq m₁ n₁ m₂ n₂ T0 R0
  rw [same, Pi.add_apply, Pi.add_apply]
  refine (abs_countIn_add_sub_le mD (b' ρ' j) (b'' ρ' j) (Z := Z) ?_ e0.le ((Finset.single_le_sum (f := fun j => countIn D (b'' ρ' j)) (fun _ _ => countIn_nonneg _ _) (Finset.mem_univ j)).trans (h1 fly'' a0''))).trans
    (le_trans (mul_le_mul_of_nonneg_left (by linarith) e0.le) e2)
  refine (norm_le_sizeOf₂ _ j).trans ?_
  rw [size, a0', sizeOf₂_extend]; exact h2

/-- **At least nine tenths of the selected part are counted**, if the pulses change the amplitudes by a part whose square is below a twentieth. -/
theorem eventually_counts_ge (Q : Sequence A₁ A₂ r₁ r₂ B X K Y σ ρ₀ ρ' D) (mD : MeasurableSet D) {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (hf : ∀ i, ∀ᵐ κ, κ ∉ D → f i κ = 0) (f0 : 0 < sizeOf₂ f)
    (off : offBy B X K Y ^ 2 < 1 / 20) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) {ψ : ℕ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (hψ : Tendsto (fun n => ‖ψ n - freeStart A₁ A₂ (t n) f‖) atTop (𝓝 0)) (φ₁ φ₂ : ℝ) :
    ∀ᶠ n in atTop, ∀ {d₁ d₂ : Drift} {a b : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)}, (d₁.both d₂).Within A₁ A₂ Y → SweptFlight A₁ A₂ r₁ r₂ (d₁.both d₂) (t n) σ ρ₀ ρ' φ₁ φ₂ a b →
      a 0 = extend (ψ n) → 9 / 10 * sizeOf₂ f ^ 2 ≤ ∑ i, countIn D (b ρ' (rung₂ i)) := by
  have T0 : 0 ≤ σ := A₁.mirror.duration_nonneg.trans Q.time.mirror₁
  have R0 : ρ₀ ≤ ρ' := by linarith [A₁.split.duration_nonneg, Q.time.before₁, Q.time.after₁]
  choose a₂ b₂ g g0 using fun n => exists_pairFlight A₁ A₂ Q.time.beam (t n) T0 R0 φ₁ φ₂ (ψ n)
  filter_upwards [eventually_few_lost Q ht mD hf f0 (Real.lt_sqrt_of_sq_lt off) g (by simpa only [g0] using hψ)] with n h d₁ d₂ a b hW fly a0
  obtain ⟨h1, h2⟩ := h hW fly (by rw [a0, g0])
  rw [Real.sq_sqrt (by norm_num)] at h1 h2
  have e : ∀ i, countIn D (b ρ' (rung₂ i)) = ‖b ρ' (rung₂ i)‖ ^ 2 - countIn Dᶜ (b ρ' (rung₂ i)) := fun i => by rw [← countIn_compl mD]; ring
  simp only [e, Finset.sum_sub_distrib]
  linarith

end PhyslibColdAtoms.Scattering
