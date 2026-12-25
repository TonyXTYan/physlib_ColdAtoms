/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.AloneCount
import PhyslibColdAtoms.Scattering.TrialMeans
import PhyslibColdAtoms.Scattering.SquareBell

/-!
# `S` near `2√2` from whole trials, with real pulses

## Overview

An experiment repeats trials. Each trial holds several pairs, the detectors miss some atoms, and a coincidence can join two atoms of different pairs. This file joins this to the real pulses of `SquareBell`: every pair of a trial obeys
the equation of motion in the same laser beams, whose phases may wander from trial to trial, and `S` comes from the mean numbers of coincidences.

Most atoms of a trial don't have the selected momenta. They are part of the pairs here, on any rung and with any other offset, and they take part in the accidental coincidences.

## Key results

* `eventually_trials` : **what several pairs in a trial cost.** `S` loses at most `10 g p₁ p₂ / p` more than with one pair, where `g` is the mean number of other pairs for each pair, `p` the chance that a pair is selected, and `p₁`,
  `p₂` the chances that one atom alone has an offset that a selected pair can have. For `p = p₁ = p₂` this is `10 g p`: the pairs in a trial may be many as long as few of them are selected.
* `SixTail.trials_two_gaussian_chsh_square` : **two Gaussian atoms reach `S > 2√2 - δ - ε - 10 g p₁ p₂ / p` from whole trials**, with pulse errors of the order `√δ` and detectors that miss atoms.

## Hypotheses

Those of `SquareBell`, uniformly continuous beams, and pairs that are independent of each other. The rest of the wave settles to fixed momenta, up to phases, and has no atoms in the closed set of the selected offsets.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate ENNReal

/-- **How a start settles.** The part of the pair outside the selection is the packets `R` up to phases, after long flights. -/
structure Settles {ι : Type} [Fintype ι] (rest : ℕ → ι → Packet (Both Space3 Space3)) (R : ι → Packet (Both Space3 Space3)) (k : Set (Both Space3 Space3)) : Prop where
  outside : ∀ j, ∀ᵐ κ, κ ∈ k → R j κ = 0
  phases : ∃ θ : ℕ → ι → Both Space3 Space3 → ℝ, (∀ n j, Measurable (θ n j)) ∧ Tendsto (fun n => sizeOf₂ (rest n - fun j => mult (fun κ => ph (θ n j κ)) (R j))) atTop (𝓝 0)

lemma Settles.eventually_size {ι : Type} [Fintype ι] {rest : ℕ → ι → Packet (Both Space3 Space3)} {R : ι → Packet (Both Space3 Space3)} {k : Set (Both Space3 Space3)} (h : Settles rest R k) {e : ℝ} (he : 0 < e) :
    ∀ᶠ n in atTop, sizeOf₂ (rest n) ≤ sizeOf₂ R + e := by
  obtain ⟨θ, mθ, hθ⟩ := h.phases
  filter_upwards [hθ.eventually (gt_mem_nhds he)] with n hn
  have k := sizeOf₂_add_le (rest n - fun j => mult (fun κ => ph (θ n j κ)) (R j)) fun j => mult (fun κ => ph (θ n j κ)) (R j)
  rw [sub_add_cancel, sizeOf₂_phase (mθ n) R] at k
  linarith

variable {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂] {A₁ A₂ : FlyingAtom} {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {B X K Y : ℝ} {σ ρ₀ ρ' : ℝ} {E : Set (Space3 × Space3)}

/-- What long enough flights have in common, for one choice of the two laser phases: the whole pair and its selected part give close counts, and at least the part `T` of the selected atoms is counted. -/
def CountsNear (A₁ A₂ : FlyingAtom) (r₁ : ρ₁ → ℤ) (r₂ : ρ₂ → ℤ) (Y t σ ρ₀ ρ' φ₁ φ₂ : ℝ) (D : Set (Both Space3 Space3)) (x : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) (y : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)) (e T : ℝ) : Prop :=
  ∀ {d₁ d₂ : Drift} {a b a' b' : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)}, (d₁.both d₂).Within A₁ A₂ Y → SweptFlight A₁ A₂ r₁ r₂ (d₁.both d₂) t σ ρ₀ ρ' φ₁ φ₂ a b →
    SweptFlight A₁ A₂ r₁ r₂ (d₁.both d₂) t σ ρ₀ ρ' φ₁ φ₂ a' b' → a 0 = extend x + y → a' 0 = extend x →
    (∀ j, |countIn D (b ρ' j) - countIn D (b' ρ' j)| ≤ e) ∧ T ≤ ∑ i, countIn D (b' ρ' (rung₂ i))

/-- The atoms that have a selected offset by themselves don't become more during the flight, except by `e`. -/
def AloneKept (A₁ A₂ : FlyingAtom) (r₁ : ρ₁ → ℤ) (r₂ : ρ₂ → ℤ) (t σ ρ₀ ρ' φ₁ φ₂ : ℝ) (K₁ K₂ : Set Space3) (s : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)) (e : ℝ) : Prop :=
  ∀ {W : Wander} {a b : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)}, SweptFlight A₁ A₂ r₁ r₂ W t σ ρ₀ ρ' φ₁ φ₂ a b → a 0 = s →
    alone₁ K₁ (b ρ') ≤ alone₁ K₁ s + e ∧ alone₂ K₂ (b ρ') ≤ alone₂ K₂ s + e

/-- The cost of the accidental coincidences. `u` is the size of the selected part long after the collision, `s` its size at the start of the pulses. -/
lemma accidental_cost_le {u ε x g Z V₁ V₂ s : ℝ} (u0 : 0 < u) (ε0 : 0 < ε) (hx : x ≤ ε * u / 80) (g0 : 0 ≤ g) (Z0 : 0 < Z) (s0 : 0 < s) (hs : s ≤ 26 / 25 * u + u / 100) (h₁ : 3 / 5 * u ≤ V₁) (h₂ : 3 / 5 * u ≤ V₂) :
    8 * ((8 * x + g * Z * ((V₁ + u / 200) / Z * ((V₂ + u / 200) / Z))) / (9 / 10 * u)) ≤ ε + 10 * g * (V₁ * V₂) / (s * Z) := by
  have v1 : 0 < V₁ := by linarith
  have v2 : 0 < V₂ := by linarith
  have e : g * Z * ((V₁ + u / 200) / Z * ((V₂ + u / 200) / Z)) = g * ((V₁ + u / 200) * (V₂ + u / 200)) / Z := by field_simp
  have p : (V₁ + u / 200) * (V₂ + u / 200) ≤ 121 / 120 * V₁ * (121 / 120 * V₂) := mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have a : 8 * (8 * x / (9 / 10 * u)) ≤ ε := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith [mul_pos ε0 u0]
  have b : 8 * (g * ((V₁ + u / 200) * (V₂ + u / 200)) / Z / (9 / 10 * u)) ≤ 10 * g * (V₁ * V₂) / (s * Z) := by
    calc _ ≤ 8 * (g * (121 / 120 * V₁ * (121 / 120 * V₂)) / Z / (9 / 10 * u)) := by gcongr
      _ = 8 * (121 / 120) ^ 2 / (9 / 10) * (g * (V₁ * V₂) / Z) / u := by field_simp
      _ ≤ 10 * (g * (V₁ * V₂) / Z) / s := by
          rw [div_le_div_iff₀ u0 s0]
          have q : 0 ≤ g * (V₁ * V₂) / Z := by positivity
          calc _ ≤ 8 * (121 / 120) ^ 2 / (9 / 10) * (g * (V₁ * V₂) / Z) * (26 / 25 * u + u / 100) := by gcongr
            _ = 8 * (121 / 120) ^ 2 / (9 / 10) * (26 / 25 + 1 / 100) * (g * (V₁ * V₂) / Z * u) := by ring
            _ ≤ 10 * (g * (V₁ * V₂) / Z * u) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
            _ = _ := by ring
      _ = _ := by field_simp
  rw [e, add_div, mul_add]
  exact add_le_add a b

/-- **What several pairs in each trial cost**, with real pulses. `f` is the selected part of the pair long after the collision and `R` the rest. When `g` times as many pairs of other pairs come as pairs, the accidental coincidences
cost `S` at most `10 g p₁ p₂ / p`. Here `p` is the chance that a pair is selected, and `p₁`, `p₂` are the chances that the first or the second atom alone has an offset in `K₁` or `K₂`, all at the start of the pulses. -/
theorem eventually_trials (Q : Sequence A₁ A₂ r₁ r₂ B X K Y σ ρ₀ ρ' (bothIn E)) (u : UniformBeams A₁ A₂) (mE : MeasurableSet E) {k : Set (Both Space3 Space3)} (ck : IsCompact k) (hk : bothIn E ⊆ k)
    {K₁ K₂ : Set Space3} (cK₁ : IsCompact K₁) (cK₂ : IsCompact K₂) (sub : E ⊆ K₁ ×ˢ K₂)
    {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (hf : ∀ i, ∀ᵐ κ, κ ∉ bothIn E → f i κ = 0) (f0 : 0 < sizeOf₂ f) {δ : ℝ} (δ0 : 0 < δ) (δ1 : δ ≤ 1 / 5) (off : offBy B X K Y ^ 2 ≤ δ / 50) {a₀ a₁ b₀ b₁ : ℝ}
    (best : 2 * √2 - δ / 5000 ≤ countCHSH (fun φ₁ φ₂ i j => ∫ κ, modelCount A₁ A₂ φ₁ φ₂ (fun n => f n) 0 i j κ) a₀ a₁ b₀ b₁) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    {ψ : ℕ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (hψ : Tendsto (fun n => ‖ψ n - freeStart A₁ A₂ (t n) f‖) atTop (𝓝 0)) {rest : ℕ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)}
    {R : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} (hR : Settles rest R k) {ε : ℝ} (ε0 : 0 < ε) :
    ∀ᶠ n in atTop, ∀ {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] {d₁ d₂ : ℝ → Ω → Drift}, (∀ φ₁ φ₂ ω, ((d₁ φ₁ ω).both (d₂ φ₂ ω)).Within A₁ A₂ Y) →
      ∀ {a b : ℝ → ℝ → Ω → ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)},
      (∀ φ₁ φ₂ ω, SweptFlight A₁ A₂ r₁ r₂ ((d₁ φ₁ ω).both (d₂ φ₂ ω)) (t n) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ ω) (b φ₁ φ₂ ω)) → (∀ φ₁ φ₂ ω, a φ₁ φ₂ ω 0 = extend (ψ n) + rest n) →
      (∀ φ₁ φ₂ i j, AEStronglyMeasurable (fun ω => countIn (bothIn E) (b φ₁ φ₂ ω ρ' (rung₂ (i, j)))) ν) →
      ∀ ρ : Measure ℕ, meanPairs ρ ≠ 0 → meanPairs ρ ≠ ⊤ → ∀ {g : ℝ}, 0 ≤ g → meanOthers ρ ≤ ENNReal.ofReal g * meanPairs ρ → ∀ e₁ e₂ : ℝ≥0∞, e₁ ≠ 0 → e₁ ≠ ⊤ → e₂ ≠ 0 → e₂ ≠ ⊤ →
      2 * √2 - δ - ε - 10 * g * (alone₁ K₁ (extend (ψ n) + rest n) * alone₂ K₂ (extend (ψ n) + rest n)) / (sizeOf₂ (ψ n) ^ 2 * sizeOf₂ (extend (ψ n) + rest n) ^ 2) <
        trialS ν ρ e₁ e₂ (fun φ₁ φ₂ ω => pairLaw r₁ r₂ (b φ₁ φ₂ ω ρ')) (rungSet E) a₀ a₁ b₀ b₁ := by
  have T0 : 0 ≤ σ := A₁.mirror.duration_nonneg.trans Q.time.mirror₁
  have R0 : ρ₀ ≤ ρ' := by linarith [A₁.split.duration_nonneg, Q.time.before₁, Q.time.after₁]
  have mD := measurableSet_bothIn mE
  have o2 : offBy B X K Y ^ 2 < 1 / 20 := by linarith
  obtain ⟨F, hF⟩ : ∃ F, F = sizeOf₂ f := ⟨_, rfl⟩
  rw [← hF] at f0
  obtain ⟨x, hx⟩ : ∃ x, x = min (F ^ 2 / 16) (ε * F ^ 2 / 80) := ⟨_, rfl⟩
  have x0 : 0 < x := by rw [hx]; positivity
  have x1 : x ≤ F ^ 2 / 16 := by rw [hx]; exact min_le_left _ _
  have x2 : x ≤ ε * F ^ 2 / 80 := by rw [hx]; exact min_le_right _ _
  have size := tendsto_sizeOf₂ hψ fun n => sizeOf₂_freeStart (t n) f
  rw [← hF] at size
  obtain ⟨θ, mθ, hθ⟩ := hR.phases
  have cn : ∀ φ₁ φ₂, ∀ᶠ n in atTop, CountsNear A₁ A₂ r₁ r₂ Y (t n) σ ρ₀ ρ' φ₁ φ₂ (bothIn E) (ψ n) (rest n) x (9 / 10 * F ^ 2) := fun φ₁ φ₂ => by
    filter_upwards [eventually_counts_near Q u ck hk mD hR.outside ht mθ hθ ((size.eventually (gt_mem_nhds (lt_add_one F))).mono fun _ h => h.le) φ₁ φ₂ x0,
      eventually_counts_ge Q mD hf (hF ▸ f0) o2 ht hψ φ₁ φ₂] with n h1 h2 d₁ d₂ a b a' b' hW fly fly' s s'
    exact ⟨h1 hW fly fly' s s', by rw [hF]; exact h2 hW fly' s'⟩
  obtain ⟨θ', mθ', hθ'⟩ := exists_whole_phases (A₁ := A₁) (A₂ := A₂) mD hf (fun j => (hR.outside j).mono fun κ h hκ => h (hk hκ)) hψ mθ hθ
  have ak : ∀ φ₁ φ₂, ∀ᶠ n in atTop, AloneKept A₁ A₂ r₁ r₂ (t n) σ ρ₀ ρ' φ₁ φ₂ K₁ K₂ (extend (ψ n) + rest n) (F ^ 2 / 200) := fun φ₁ φ₂ => by
    filter_upwards [eventually_alone₁_le Q.first Q.second u T0 R0 cK₁ ht mθ' hθ' φ₁ φ₂ (show 0 < F ^ 2 / 200 by positivity),
      eventually_alone₂_le Q.first Q.second u T0 R0 cK₂ ht mθ' hθ' φ₁ φ₂ (show 0 < F ^ 2 / 200 by positivity)] with n h1 h2 W a b fly s
    exact ⟨h1 fly s, h2 fly s⟩
  have sq := eventually_square Q mD hf (hF ▸ f0) δ0 δ1 off best ht hψ
  filter_upwards [cn a₀ b₀, cn a₀ b₁, cn a₁ b₀, cn a₁ b₁, ak a₀ b₀, ak a₀ b₁, ak a₁ b₀, ak a₁ b₁, sq, size.eventually (gt_mem_nhds (show F < 51 / 50 * F by linarith)), size.eventually (lt_mem_nhds f0)]
    with n k1 k2 k3 k4 l1 l2 l3 l4 sq s1 s2 Ω _ ν _ d₁ d₂ hd a b fly begins meas ρ hm0 hm g g0 ho e₁ e₂ h₁ h₁' h₂ h₂'
  have settings : ∀ φ₁ ∈ ({a₀, a₁} : Set ℝ), ∀ φ₂ ∈ ({b₀, b₁} : Set ℝ), CountsNear A₁ A₂ r₁ r₂ Y (t n) σ ρ₀ ρ' φ₁ φ₂ (bothIn E) (ψ n) (rest n) x (9 / 10 * F ^ 2) := by
    rintro φ₁ (rfl | rfl) φ₂ (rfl | rfl) <;> assumption
  have kept : ∀ φ₁ ∈ ({a₀, a₁} : Set ℝ), ∀ φ₂ ∈ ({b₀, b₁} : Set ℝ), AloneKept A₁ A₂ r₁ r₂ (t n) σ ρ₀ ρ' φ₁ φ₂ K₁ K₂ (extend (ψ n) + rest n) (F ^ 2 / 200) := by
    rintro φ₁ (rfl | rfl) φ₂ (rfl | rfl) <;> assumption
  -- the selected part alone
  choose a' b' fly' first using fun φ₁ φ₂ ω => exists_sweptFlight Q.first Q.second (hd φ₁ φ₂ ω) (t n) T0 R0 φ₁ φ₂ (extend (ψ n))
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = sizeOf₂ (extend (ψ n) + rest n) ^ 2 := ⟨_, rfl⟩
  have sb : ∀ φ₁ φ₂ ω, sizeOf₂ (b φ₁ φ₂ ω ρ') ^ 2 = Z := fun φ₁ φ₂ ω => by
    have cont := (hd φ₁ φ₂ ω).cont
    obtain ⟨_, m₁, n₁⟩ := swept_oneAtom Q.first φ₁ cont.1 cont.2.2.1
    obtain ⟨_, m₂, n₂⟩ := swept_oneAtom Q.second φ₂ cont.2.1 cont.2.2.2
    rw [(fly φ₁ φ₂ ω).pulses.size_eq m₁ n₁ m₂ n₂ T0 R0, begins, hZ]
  obtain ⟨ω₀⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure ν
  have split : ∀ c : Fin 2 × Fin 2 → ℝ, ∑ i, c i = c (0, 0) + c (0, 1) + c (1, 0) + c (1, 1) := fun c => by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; ring
  obtain ⟨V₁, hV₁⟩ : ∃ V, V = alone₁ K₁ (extend (ψ n) + rest n) := ⟨_, rfl⟩
  obtain ⟨V₂, hV₂⟩ : ∃ V, V = alone₂ K₂ (extend (ψ n) + rest n) := ⟨_, rfl⟩
  have lower : 0 < Z ∧ 3 / 5 * F ^ 2 ≤ V₁ ∧ 3 / 5 * F ^ 2 ≤ V₂ := by
    obtain ⟨p1, p2⟩ := settings a₀ (by simp) b₀ (by simp) (hd a₀ b₀ ω₀) (fly a₀ b₀ ω₀) (fly' a₀ b₀ ω₀) (begins _ _ _) (first _ _ _)
    rw [split] at p2
    have q1 := (abs_le.1 (p1 (rung₂ (0, 0)))).1; have q2 := (abs_le.1 (p1 (rung₂ (0, 1)))).1; have q3 := (abs_le.1 (p1 (rung₂ (1, 0)))).1; have q4 := (abs_le.1 (p1 (rung₂ (1, 1)))).1
    have q5 := sum_counts_le (b a₀ b₀ ω₀ ρ') mD
    rw [sb] at q5
    have : 0 < F ^ 2 := by positivity
    obtain ⟨m1, m2⟩ := sum_counts_le_alone sub (b a₀ b₀ ω₀ ρ')
    obtain ⟨m3, m4⟩ := kept a₀ (by simp) b₀ (by simp) (fly a₀ b₀ ω₀) (begins _ _ _)
    rw [split] at m1 m2
    rw [← hV₁] at m3; rw [← hV₂] at m4
    exact ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨Z0, low₁, low₂⟩ := lower
  have α0 : 0 ≤ (V₁ + F ^ 2 / 200) / Z * ((V₂ + F ^ 2 / 200) / Z) := by
    have : 0 < F ^ 2 := by positivity
    exact mul_nonneg (div_nonneg (by linarith) Z0.le) (div_nonneg (by linarith) Z0.le)
  have sb0 : ∀ φ₁ φ₂ ω, 0 < sizeOf₂ (b φ₁ φ₂ ω ρ') := fun φ₁ φ₂ ω => (sizeOf₂_nonneg _).lt_of_ne' fun h => by
    have := sb φ₁ φ₂ ω
    rw [h] at this; norm_num at this; linarith
  have key := trialS_gt (ν := ν) (ρ := ρ) hm0 hm g0 ho h₁ h₁' h₂ h₂' (μ := fun φ₁ φ₂ ω => pairLaw r₁ r₂ (b φ₁ φ₂ ω ρ')) (O := rungSet E) (measurableSet_rungSet mE) (a₀ := a₀) (a₁ := a₁) (b₀ := b₀) (b₁ := b₁)
    (c := fun φ₁ φ₂ ω i j => countIn (bothIn E) (b φ₁ φ₂ ω ρ' (rung₂ (i, j)))) (p := fun φ₁ φ₂ ω i j => countIn (bothIn E) (b' φ₁ φ₂ ω ρ' (rung₂ (i, j)))) (Z := Z) (T := 9 / 10 * F ^ 2) (r := (8 * x + g * Z * ((V₁ + F ^ 2 / 200) / Z * ((V₂ + F ^ 2 / 200) / Z))) / (9 / 10 * F ^ 2)) (x := x)
    (S := 2 * √2 - δ) Z0 (by positivity) x0 (fun φ₁ φ₂ ω => isProbabilityMeasure_pairLaw (sb0 _ _ _))
    (fun φ₁ φ₂ ω i j => by rw [pairLaw_outcome (rungs_injective Q.first.inj Q.first.ne) (rungs_injective Q.second.inj Q.second.ne) (sb0 _ _ _) mE, sb]) (fun _ _ _ _ _ => countIn_nonneg _ _) (fun φ₁ φ₂ ω i j => ?_) meas
    (fun φ₁ m₁ φ₂ m₂ ω i j => (settings φ₁ m₁ φ₂ m₂ (hd _ _ ω) (fly _ _ ω) (fly' _ _ ω) (begins _ _ _) (first _ _ _)).1 _)
    (fun φ₁ m₁ φ₂ m₂ ω => (settings φ₁ m₁ φ₂ m₂ (hd _ _ ω) (fly _ _ ω) (fly' _ _ ω) (begins _ _ _) (first _ _ _)).2.trans_eq (split _))
    (fun {ι} _ ν' _ z all => sq ν' (d₁ := fun φ i => d₁ φ (z i)) (d₂ := fun φ i => d₂ φ (z i)) (fun φ₁ φ₂ i => hd φ₁ φ₂ (z i)) (a := fun φ₁ φ₂ i => a' φ₁ φ₂ (z i)) (b := fun φ₁ φ₂ i => b' φ₁ φ₂ (z i))
      (fun φ₁ φ₂ i => fly' φ₁ φ₂ (z i)) (fun φ₁ φ₂ i => first φ₁ φ₂ (z i)) fun φ₁ φ₂ i j => (show Measurable _ from fun s _ => all _).aestronglyMeasurable)
    (α := (V₁ + F ^ 2 / 200) / Z * ((V₂ + F ^ 2 / 200) / Z)) α0 (fun φ₁ m₁ φ₂ m₂ ω => ?_) (div_mul_cancel₀ _ (by positivity)).ge
  · refine lt_of_le_of_lt ?_ key
    have s3 : sizeOf₂ (ψ n) ^ 2 ≤ 26 / 25 * F ^ 2 + F ^ 2 / 100 := by nlinarith
    have cost := accidental_cost_le (s := sizeOf₂ (ψ n) ^ 2) (by positivity) ε0 x2 g0 Z0 (by positivity) s3 low₁ low₂
    rw [← hV₁, ← hV₂, ← hZ]
    linarith
  · have q := sum_counts_le (b φ₁ φ₂ ω ρ') mD
    rw [sb] at q
    have n1 := fun i j => countIn_nonneg (bothIn E) (b φ₁ φ₂ ω ρ' (rung₂ (i, j)))
    have a := n1 0 0; have b := n1 0 1; have c := n1 1 0; have d := n1 1 1
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith
  · refine (sum_accidental_le (sb0 φ₁ φ₂ ω) cK₁.measurableSet cK₂.measurableSet sub).trans (ENNReal.ofReal_le_ofReal ?_)
    obtain ⟨m3, m4⟩ := kept φ₁ m₁ φ₂ m₂ (fly φ₁ φ₂ ω) (begins _ _ _)
    rw [sb]
    rw [← hV₁] at m3; rw [← hV₂] at m4
    exact mul_le_mul (div_le_div_of_nonneg_right m3 Z0.le) (div_le_div_of_nonneg_right m4 Z0.le) (div_nonneg (alone₂_nonneg _ _) Z0.le)
      (div_nonneg ((alone₁_nonneg _ _).trans m3) Z0.le)

/-! ## The colliding pair -/

/-- The closed set of the selected offsets is compact. -/
lemma isCompact_selected (M : TwoMasses) (P₀ : Space3) (w η : ℝ) : IsCompact (bothIn (M.selected (Metric.closedBall P₀ w) (Metric.closedBall 0 η))) := by
  have k := ((isCompact_closedBall P₀ w).prod (isCompact_closedBall (0 : Space3) η)).image (f := fun y : Space3 × Space3 => (WithLp.toLp 2 (M.split y) : Both Space3 Space3))
    ((WithLp.prod_continuous_toLp 2 Space3 Space3).comp (by unfold TwoMasses.split; fun_prop))
  have h3 : M.μ₂ = 1 - M.μ₁ := by linarith [M.μ_add]
  convert k using 1
  ext κ
  constructor
  · intro h
    refine ⟨(κ.fst + κ.snd, M.μ₂ • κ.fst - M.μ₁ • κ.snd), h, ?_⟩
    have e1 : M.μ₁ • (κ.fst + κ.snd) + (M.μ₂ • κ.fst - M.μ₁ • κ.snd) = κ.fst := by rw [h3]; module
    have e2 : M.μ₂ • (κ.fst + κ.snd) - (M.μ₂ • κ.fst - M.μ₁ • κ.snd) = κ.snd := by rw [h3]; module
    simp only [TwoMasses.split, e1, e2]; rfl
  · rintro ⟨y, hy, rfl⟩
    exact (split_mem M _ _ y).2 hy

lemma selected_mono (M : TwoMasses) (P₀ : Space3) (w η : ℝ) :
    bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) ⊆ bothIn (M.selected (Metric.closedBall P₀ w) (Metric.closedBall 0 η)) :=
  fun _ h => ⟨Metric.ball_subset_closedBall h.1, Metric.ball_subset_closedBall h.2⟩

/-- The four laser beams are uniformly continuous. -/
structure BraggBeams.Uniform (B : BraggBeams) : Prop where
  mirror₁ : UniformContinuous B.mirror₁.strength
  mirror₂ : UniformContinuous B.mirror₂.strength
  split₁ : UniformContinuous B.split₁.strength
  split₂ : UniformContinuous B.split₂.strength

namespace LongTail

variable {L : LongTail} {D R : ℝ} (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6) (M : TwoMasses)
  {F : Space3 → SquareIntegrable} (hF : Continuous F) (hF2 : Integrable fun P => ‖F P‖ ^ 2) {G : Space3 → Space3 → ℂ} (hG : IsFinal hR hD M F G)
include hF hF2 hG

/-- **`S` of colliding pairs from whole trials, with real pulses.** The same as `square_chsh`, with the rest of each pair and with several pairs in each trial. -/
theorem trials_chsh (B : BraggBeams) (uB : B.Uniform) {C X K Y : ℝ} (P₀ : Space3) {p p' : Space3} (hp : p ≠ p') {T₁ T₂ σ ρ₀ ρ' : ℝ} (c₁ : (B.flying₁ M P₀ p p' T₁).Careful r₁ C X K)
    (c₂ : (B.flying₂ M P₀ p p' T₂).Careful r₂ C X K) (X0 : 0 ≤ X) (X1 : X ≤ 1) (Y0 : 0 ≤ Y) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 5) (off : offBy C X K Y ^ 2 ≤ δ / 50)
    (g₁ : B.lasers.mirror₁.duration ≤ σ) (g₂ : B.lasers.mirror₂.duration ≤ σ)
    (j₁ : ρ₀ ≤ B.lasers.mirror₁.duration + T₁) (j₂ : ρ₀ ≤ B.lasers.mirror₂.duration + T₂) (g₃ : B.lasers.mirror₁.duration + T₁ + B.lasers.split₁.duration ≤ ρ')
    (g₄ : B.lasers.mirror₂.duration + T₂ + B.lasers.split₂.duration ≤ ρ') {w η : ℝ} (hη2 : 2 * (w + η) ≤ ‖p' - p‖) (mE : MeasurableSet (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)))
    {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (hf : f = fun i => (memLp_near_final hR hD M hF2 hG p p' mE i).toLp _)
    (offD : ∀ i, ∀ᵐ κ, κ ∉ bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) → f i κ = 0) (f0 : 0 < sizeOf₂ f) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    {Φ : ℕ → Space3 → Space3 → ℂ} (hΦ : ∀ n, IsWaveOfPair M (t n) (fun P => flight hR hD M.c_pos (t n) (F P)) (Φ n)) {a₀ a₁ b₀ b₁ : ℝ}
    (two : ∀ {a b : ℝ → ℝ → ℕ → ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)}, (∀ φ₁ φ₂ m, PairFlight (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) (t m) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ m) (b φ₁ φ₂ m)) →
      (∀ φ₁ φ₂ m i, a φ₁ φ₂ m 0 i =ᵐ[volume] fun κ => ph (t m * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) *
        nearSelected p p' (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) (Φ m) i κ) →
      ∀ᶠ m in atTop, 2 * √2 - δ / 5000 < countCHSH (fun φ₁ φ₂ i j => countIn (bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) (b φ₁ φ₂ m ρ' (i, j))) a₀ a₁ b₀ b₁)
    {ψ : ℕ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (start : ∀ m i, ψ m i =ᵐ[volume] fun κ => ph (t m * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) *
      nearSelected p p' (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) (Φ m) i κ) {rest : ℕ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)}
    {R' : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} (hR' : Settles rest R' (bothIn (M.selected (Metric.closedBall P₀ w) (Metric.closedBall 0 η)))) {ε : ℝ} (ε0 : 0 < ε) :
    ∀ᶠ n in atTop, ∀ {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] {d₁ d₂ : ℝ → Ω → Drift}, (∀ φ₁ φ₂ ω, ((d₁ φ₁ ω).both (d₂ φ₂ ω)).Within (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) Y) →
      ∀ {a b : ℝ → ℝ → Ω → ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)},
      (∀ φ₁ φ₂ ω, SweptFlight (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) r₁ r₂ ((d₁ φ₁ ω).both (d₂ φ₂ ω)) (t n) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ ω) (b φ₁ φ₂ ω)) →
      (∀ φ₁ φ₂ ω, a φ₁ φ₂ ω 0 = extend (ψ n) + rest n) →
      (∀ φ₁ φ₂ i j, AEStronglyMeasurable (fun ω => countIn (bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) (b φ₁ φ₂ ω ρ' (rung₂ (i, j)))) ν) →
      ∀ ρ : Measure ℕ, meanPairs ρ ≠ 0 → meanPairs ρ ≠ ⊤ → ∀ {g : ℝ}, 0 ≤ g → meanOthers ρ ≤ ENNReal.ofReal g * meanPairs ρ → ∀ e₁ e₂ : ℝ≥0∞, e₁ ≠ 0 → e₁ ≠ ⊤ → e₂ ≠ 0 → e₂ ≠ ⊤ →
      2 * √2 - δ - ε - 10 * g * (alone₁ (Metric.closedBall (M.μ₁ • P₀) (M.μ₁ * w + η)) (extend (ψ n) + rest n) * alone₂ (Metric.closedBall (M.μ₂ • P₀) (M.μ₂ * w + η)) (extend (ψ n) + rest n)) /
          (sizeOf₂ (ψ n) ^ 2 * sizeOf₂ (extend (ψ n) + rest n) ^ 2) <
        trialS ν ρ e₁ e₂ (fun φ₁ φ₂ ω => pairLaw r₁ r₂ (b φ₁ φ₂ ω ρ')) (rungSet (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) a₀ a₁ b₀ b₁ := by
  have T0 : 0 ≤ σ := B.lasers.mirror₁.duration_nonneg.trans g₁
  have R0 : ρ₀ ≤ ρ' := by linarith [B.lasers.split₁.duration_nonneg]
  have mD := measurableSet_bothIn mE
  obtain ⟨R₁, R₂⟩ := recoil_pos B M (P₀ := P₀) (T₁ := T₁) (T₂ := T₂) hp
  have Q : Sequence (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) r₁ r₂ C X K Y σ ρ₀ ρ'
      (bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) :=
    ⟨⟨hp, fun h => hp (neg_injective h), fun κ => ⟨c₁.mirror_le κ, c₁.split_le κ, c₂.mirror_le κ, c₂.split_le κ⟩, g₁, g₂, j₁, j₂, g₃, g₄⟩, c₁, c₂, R₁, R₂, X0, X1, Y0, fun κ hκ => window_detuning B M hη2 hκ⟩
  have lim : Tendsto (fun n => ‖ψ n - freeStart (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) (t n) f‖) atTop (𝓝 0) := tendsto_start hR hD M hF hF2 hG B P₀ p p' T₁ T₂ mE ht hΦ (a₀ := ψ) start hf
  choose a₂ b₂ fly₂ first using fun φ₁ φ₂ m => exists_pairFlight (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) Q.time.beam (t m) T0 R0 φ₁ φ₂ (ψ m)
  have best := model_best Q.time mD offD f0 ht fly₂ (fun φ₁ φ₂ => by simpa only [first] using lim) (two fly₂ fun φ₁ φ₂ m i => by rw [first]; exact start m i)
  exact eventually_trials Q ⟨uB.mirror₁, uB.mirror₂, uB.split₁, uB.split₂⟩ mE (isCompact_selected M P₀ w η) (selected_mono M P₀ w η) (isCompact_closedBall _ _) (isCompact_closedBall _ _)
    ((selected_subset M P₀ w η).trans (prod_mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall)) offD f0 hδ hδ' off best ht lim hR' ε0

omit [DecidableEq ρ₁] [DecidableEq ρ₂] in
/-- **The rest of a colliding pair settles**: the atoms with other offsets `E'` from the two states, among them those that scattered in other directions or not at all. -/
theorem settles_rest (B : BraggBeams) (P₀ p p' : Space3) (T₁ T₂ : ℝ) {E' : Set (Space3 × Space3)} (mE' : MeasurableSet E') {k : Set (Both Space3 Space3)} (dis : Disjoint (bothIn E') k) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    {Φ : ℕ → Space3 → Space3 → ℂ} (hΦ : ∀ n, IsWaveOfPair M (t n) (fun P => flight hR hD M.c_pos (t n) (F P)) (Φ n)) {ψ : ℕ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)}
    (start : ∀ m i, ψ m i =ᵐ[volume] fun κ => ph (t m * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) * nearSelected p p' E' (Φ m) i κ) :
    ∃ f : Fin 2 × Fin 2 → Packet (Both Space3 Space3), Settles (fun m => extend (ρ₁ := ρ₁) (ρ₂ := ρ₂) (ψ m)) (extend f) k := by
  obtain ⟨f, hf⟩ : ∃ f : Fin 2 × Fin 2 → Packet (Both Space3 Space3), f = fun i => (memLp_near_final hR hD M hF2 hG p p' mE' i).toLp _ := ⟨_, rfl⟩
  have lim := tendsto_start hR hD M hF hF2 hG B P₀ p p' T₁ T₂ mE' ht hΦ (a₀ := ψ) start hf
  have mθ : ∀ n i, Measurable fun κ => -(t n * (pairMirror (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂)).energy i κ) := fun n i => by
    have c : Continuous ((pairMirror (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂)).energy i) :=
      (((B.flying₁ M P₀ p p' T₁).continuous_energy _).comp (by fun_prop)).add (((B.flying₂ M P₀ p p' T₂).continuous_energy _).comp (by fun_prop))
    exact (c.measurable.const_mul _).neg
  refine ⟨f, fun j => ?_, fun n j => j.1.elim (fun a => j.2.elim (fun b κ => -(t n * (pairMirror (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂)).energy (a, b) κ)) fun _ _ => 0) fun _ _ => 0, fun n j => ?_, ?_⟩
  · rcases extend_cases f j with ⟨i, rfl, e⟩ | ⟨-, e⟩
    · rw [e]
      have fG : f i =ᵐ[volume] nearSelected p p' E' G i := by rw [hf]; exact MemLp.coeFn_toLp _
      filter_upwards [fG] with κ h hκ
      rw [h]; exact near_of_notMem G i fun h' => disjoint_left.1 dis h' hκ
    · rw [e]
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (Both Space3 Space3))] with κ h _
      exact h
  · obtain ⟨a | q, b | q'⟩ := j
    · exact mθ n (a, b)
    all_goals exact measurable_const
  · refine squeeze_zero (fun _ => sizeOf₂_nonneg _) (fun n => ?_) (by simpa using lim.const_mul (4 : ℝ))
    have e : (extend (ρ₁ := ρ₁) (ρ₂ := ρ₂) (ψ n) - fun j => mult (fun κ => ph ((j.1.elim (fun a => j.2.elim (fun b κ => -(t n * (pairMirror (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂)).energy (a, b) κ)) fun _ _ => 0)
        fun _ _ => 0 : Both Space3 Space3 → ℝ) κ)) (extend f j)) = extend (ψ n - fun i => mult (fun κ => ph (-(t n * (pairMirror (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂)).energy i κ))) (f i)) := by
      funext j; obtain ⟨a | q, b | q'⟩ := j <;> simp [extend]
    rw [e, sizeOf₂_extend]
    refine (sizeOf₂_le_sum _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => norm_le_pi_norm _ i).trans_eq ?_)
    simp [Fintype.card_prod]

end LongTail

namespace SixTail

variable {L : LongTail} {D R κ₀ : ℝ} (H : SixTail L D R κ₀)
include H

/-- **Two Gaussian atoms reach `S > 2√2 - δ - ε - 10 g p₁ p₂ / p` from whole trials with real pulses.** Each trial holds any number of independent pairs, with the distribution `ρ`. All of them obey the equation of motion in the same laser beams, whose
phases wander, for each kind of atom in a way of its own that may differ from trial to trial (`ω`). The detectors register an atom with the probability `e₁` or `e₂`, and `S` comes from the mean numbers of coincidences, the accidental ones
between atoms of different pairs included. The pulses change the amplitudes by at most the part `offBy C X K Y`, whose square may be up to `δ/50`. The rest of a pair may be anywhere outside the selection.

The accidental coincidences cost at most `10 g p₁ p₂ / p`, when the mean of `n(n - 1)` is `g` times the mean of `n`. Here `p` is the chance that a pair is selected, and `p₁`, `p₂` are the chances that the first or the second atom alone
has an offset that a selected pair can have, all before the pulses. -/
theorem trials_two_gaussian_chsh_square (h0 : L.outerSin 0 ≠ 0) (ha : L.scatteringLength ≠ 0) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 5) :
    ∃ ε₀ > (0 : ℝ), ∃ k₀ > (0 : ℝ), ∀ k ∈ Ioo 0 k₀, ∀ (M : TwoMasses) {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (q₁ q₂ x₁ x₂ : Space3) (n₀ n n' : Direction) {w : ℝ},
      0 < w → 2 * w < ‖k • (n' : Space3) - k • (n : Space3)‖ → M.μ₂ • q₁ - M.μ₁ • q₂ = k • (n₀ : Space3) → n ≠ n₀ → n' ≠ n₀ → n ≠ n' → (x₁ ≠ x₂ → w < k) →
      ∃ D₀ > (0 : ℝ), ∃ l₀ > (0 : ℝ), ∀ {l : ℝ} (hl : 0 < l), l₀ < l → ∀ E : PulseErrors,
      E.cost (M.ħ * ‖k • (n' : Space3) - k • (n : Space3)‖ * w / M.total) ≤ ε₀ → E.mismatch ^ 2 ≤ ε₀ → ∀ (χ : ℝ) {r₀ : ℝ}, 0 < r₀ → ∀ T₁ T₂ : ℝ, |T₁ - T₂| < D₀ →
      ∃ η₀ > (0 : ℝ), ∀ η ∈ Ioo 0 η₀, ∃ α : ℝ, ∀ ε > (0 : ℝ), ∀ B : BraggBeams, B.Uniform →
        (B.sequence M).Fits E χ (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) (Metric.ball (q₁ + q₂) w) r₀ →
        ∀ {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂] {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {C X K Y : ℝ}, 0 ≤ X → X ≤ 1 → 0 ≤ Y → offBy C X K Y ^ 2 ≤ δ / 50 →
          (B.flying₁ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₁).Careful r₁ C X K → (B.flying₂ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₂).Careful r₂ C X K →
        ∀ {σ ρ₀ ρ' : ℝ}, B.lasers.mirror₁.duration ≤ σ → B.lasers.mirror₂.duration ≤ σ → ρ₀ ≤ B.lasers.mirror₁.duration + T₁ → ρ₀ ≤ B.lasers.mirror₂.duration + T₂ →
          B.lasers.mirror₁.duration + T₁ + B.lasers.split₁.duration ≤ ρ' → B.lasers.mirror₂.duration + T₂ + B.lasers.split₂.duration ≤ ρ' →
        ∀ {t : ℕ → ℝ}, Tendsto t atTop atTop → ∀ {Φ : ℕ → Space3 → Space3 → ℂ}, (∀ m, IsWaveOfPair M (t m) (fun P => LongTail.flight H.core_lt H.tail_le M.c_pos (t m)
            (((isPairWave_twoAtomsAt (mul_pos hl h₁) (mul_pos hl h₂) M.μ_add q₁ q₂ x₁ x₂).memLp P).toLp (twoAtomsAt (l * s₁) (l * s₂) M.μ₁ M.μ₂ q₁ q₂ x₁ x₂ P))) (Φ m)) →
        ∀ {ψ : ℕ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)}, (∀ m i, ψ m i =ᵐ[volume] fun κ =>
            ph (t m * (![0, (B.flying₁ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₁).freq] i.1 +
              ![0, (B.flying₂ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₂).freq] i.2)) *
            nearSelected (k • (n : Space3)) (k • (n' : Space3)) (M.selected (Metric.ball (q₁ + q₂) w) (Metric.ball 0 η)) (Φ m) i κ) →
        ∀ {rest : ℕ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} {R' : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)},
          Settles rest R' (bothIn (M.selected (Metric.closedBall (q₁ + q₂) w) (Metric.closedBall 0 η))) →
        ∀ᶠ m in atTop, ∀ {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] {d₁ d₂ : ℝ → Ω → Drift},
          (∀ φ₁ φ₂ ω, ((d₁ φ₁ ω).both (d₂ φ₂ ω)).Within (B.flying₁ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₁) (B.flying₂ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₂) Y) →
          ∀ {a b : ℝ → ℝ → Ω → ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)},
          (∀ φ₁ φ₂ ω, SweptFlight (B.flying₁ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₁) (B.flying₂ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₂) r₁ r₂
            ((d₁ φ₁ ω).both (d₂ φ₂ ω)) (t m) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ ω) (b φ₁ φ₂ ω)) → (∀ φ₁ φ₂ ω, a φ₁ φ₂ ω 0 = extend (ψ m) + rest m) →
          (∀ φ₁ φ₂ i j, AEStronglyMeasurable (fun ω => countIn (bothIn (M.selected (Metric.ball (q₁ + q₂) w) (Metric.ball 0 η))) (b φ₁ φ₂ ω ρ' (rung₂ (i, j)))) ν) →
          ∀ ρ : Measure ℕ, meanPairs ρ ≠ 0 → meanPairs ρ ≠ ⊤ → ∀ {g : ℝ}, 0 ≤ g → meanOthers ρ ≤ ENNReal.ofReal g * meanPairs ρ → ∀ e₁ e₂ : ℝ≥0∞, e₁ ≠ 0 → e₁ ≠ ⊤ → e₂ ≠ 0 → e₂ ≠ ⊤ →
          2 * √2 - δ - ε - 10 * g * (alone₁ (Metric.closedBall (M.μ₁ • (q₁ + q₂)) (M.μ₁ * w + η)) (extend (ψ m) + rest m) *
              alone₂ (Metric.closedBall (M.μ₂ • (q₁ + q₂)) (M.μ₂ * w + η)) (extend (ψ m) + rest m)) / (sizeOf₂ (ψ m) ^ 2 * sizeOf₂ (extend (ψ m) + rest m) ^ 2) <
            trialS ν ρ e₁ e₂ (fun φ₁ φ₂ ω => pairLaw r₁ r₂ (b φ₁ φ₂ ω ρ')) (rungSet (M.selected (Metric.ball (q₁ + q₂) w) (Metric.ball 0 η)))
            α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) := by
  obtain ⟨ε₀, hε₀, k₀, hk₀, hmain⟩ := H.motion_two_gaussian_chsh_cheap h0 ha (show 0 < δ / 5000 by positivity)
  refine ⟨ε₀, hε₀, k₀, hk₀, fun k hk M s₁ s₂ h₁ h₂ q₁ q₂ x₁ x₂ n₀ n n' w hw hw2 hq hn hn' hnn hwk => ?_⟩
  obtain ⟨D₀, hD₀, l₀, hl₀, h3⟩ := hmain k hk M h₁ h₂ q₁ q₂ x₁ x₂ n₀ n n' hw hq hn hn' hnn hwk
  refine ⟨D₀, hD₀, l₀, hl₀, fun {l} hl hlt E hE hE' χ r₀ hr₀ T₁ T₂ hT => ?_⟩
  obtain ⟨η₀, hη₀, h4⟩ := h3 hl hlt E hE hE' χ hr₀ T₁ T₂ hT
  refine ⟨min η₀ ((‖k • (n' : Space3) - k • (n : Space3)‖ - 2 * w) / 2), lt_min hη₀ (by linarith), fun η hη => ?_⟩
  obtain ⟨held, α, hα⟩ := h4 η ⟨hη.1, hη.2.trans_le (min_le_left _ _)⟩
  have hη2 : 2 * (w + η) ≤ ‖k • (n' : Space3) - k • (n : Space3)‖ := by have := hη.2.trans_le (min_le_right _ _); linarith
  have pw := isPairWave_twoAtomsAt (mul_pos hl h₁) (mul_pos hl h₂) M.μ_add q₁ q₂ x₁ x₂
  have hp : k • (n : Space3) ≠ k • (n' : Space3) := fun h => hnn (Subtype.ext (smul_right_injective Space3 hk.1.ne' h))
  have cF : Continuous fun P => (pw.memLp P).toLp (twoAtomsAt (l * s₁) (l * s₂) M.μ₁ M.μ₂ q₁ q₂ x₁ x₂ P) := pw.cont_toLp
  have F2 : Integrable fun P => ‖(pw.memLp P).toLp (twoAtomsAt (l * s₁) (l * s₂) M.μ₁ M.μ₂ q₁ q₂ x₁ x₂ P)‖ ^ 2 := by simpa only [norm_toLp_sq] using pw.sq
  obtain ⟨G, hG⟩ := LongTail.exists_isFinal H.core_lt H.tail_le M cF
  have mE := measurableSet_selected M (measurableSet_ball (x := q₁ + q₂) (ε := w)) (measurableSet_ball (x := (0 : Space3)) (ε := η))
  obtain ⟨f, hf, offD, f0⟩ := LongTail.exists_final H.core_lt H.tail_le M F2 hG (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) held mE
  refine ⟨α, fun ε hε B uB hB ρ₁ ρ₂ _ _ _ _ r₁ r₂ C X K Y X0 X1 Y0 off c₁ c₂ σ ρ₀ ρ' g₁ g₂ j₁ j₂ g₃ g₄ t ht Φ hΦ ψ start rest R' hR' => ?_⟩
  exact LongTail.trials_chsh H.core_lt H.tail_le M cF F2 hG B uB (q₁ + q₂) hp c₁ c₂ X0 X1 Y0 hδ hδ' off g₁ g₂ j₁ j₂ g₃ g₄ hη2 mE hf offD f0 ht hΦ
    (hα B hB (fun κ => ⟨c₁.mirror_le κ, c₁.split_le κ, c₂.mirror_le κ, c₂.split_le κ⟩) g₁ g₂ j₁ j₂ g₃ g₄ ht hΦ) start hR' hε

end SixTail

end PhyslibColdAtoms.Scattering
