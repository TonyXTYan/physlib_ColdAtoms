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

* `eventually_trials` : **what several pairs in a trial cost.** `S` loses at most `10 g a / p` more than with one pair, where `g` is the mean number of other pairs for each pair, `p` the chance that a pair is selected, and `a` the
  chance that two atoms of different pairs have offsets that fit together. The pairs in a trial may be many as long as accidental partners rarely fit.

`GaussianTrials` works out `a / p` for two Gaussian atoms.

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

/-- A part in `D` and a part outside of it: the whole is not smaller than the first part. -/
lemma sizeOf₂_le_whole {S ι : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] [Fintype ι] {D : Set S} {x y : ι → Packet S}
    (hx : ∀ j, ∀ᵐ κ, κ ∉ D → x j κ = 0) (hy : ∀ j, ∀ᵐ κ, κ ∈ D → y j κ = 0) : sizeOf₂ x ≤ sizeOf₂ (x + y) := by
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_sq_packet, norm_sq_packet]
  refine integral_mono_ae (integrable_norm_sq_packet _) (integrable_norm_sq_packet _) ?_
  filter_upwards [hx j, hy j, Lp.coeFn_add (x j) (y j)] with κ a1 a2 a3
  rw [Pi.add_apply, a3, Pi.add_apply]
  by_cases h : κ ∈ D
  · rw [a2 h, add_zero]
  · rw [a1 h, norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _

/-- The size of amplitudes that come close to others of one size. -/
lemma tendsto_sizeOf₂_sub {S ι : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] [Fintype ι] {x y : ℕ → ι → Packet S} {s : ℝ}
    (h : Tendsto (fun n => sizeOf₂ (x n - y n)) atTop (𝓝 0)) (hy : ∀ n, sizeOf₂ (y n) = s) : Tendsto (fun n => sizeOf₂ (x n)) atTop (𝓝 s) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h)
  rw [Real.norm_eq_abs, ← hy n, abs_le]
  have h1 := sizeOf₂_add_le (x n - y n) (y n)
  have h2 := sizeOf₂_add_le (y n - x n) (x n)
  rw [sub_add_cancel] at h1 h2
  have h3 : sizeOf₂ (y n - x n) = sizeOf₂ (x n - y n) := by
    rw [sizeOf₂, sizeOf₂]; congr 1; exact Finset.sum_congr rfl fun j _ => by rw [Pi.sub_apply, Pi.sub_apply, norm_sub_rev]
  constructor <;> linarith

variable {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂] {A₁ A₂ : FlyingAtom} {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {B X K Y : ℝ} {σ ρ₀ ρ' : ℝ} {E : Set (Space3 × Space3)}

/-- What long enough flights have in common, for one choice of the two laser phases: the whole pair and its selected part give close counts, and at least the part `T` of the selected atoms is counted. -/
def CountsNear (A₁ A₂ : FlyingAtom) (r₁ : ρ₁ → ℤ) (r₂ : ρ₂ → ℤ) (Y t σ ρ₀ ρ' φ₁ φ₂ : ℝ) (D : Set (Both Space3 Space3)) (x : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) (y : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)) (e T : ℝ) : Prop :=
  ∀ {d₁ d₂ : Drift} {a b a' b' : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)}, (d₁.both d₂).Within A₁ A₂ Y → SweptFlight A₁ A₂ r₁ r₂ (d₁.both d₂) t σ ρ₀ ρ' φ₁ φ₂ a b →
    SweptFlight A₁ A₂ r₁ r₂ (d₁.both d₂) t σ ρ₀ ρ' φ₁ φ₂ a' b' → a 0 = extend x + y → a' 0 = extend x →
    (∀ j, |countIn D (b ρ' j) - countIn D (b' ρ' j)| ≤ e) ∧ T ≤ ∑ i, countIn D (b' ρ' (rung₂ i))

/-- The accidental coincidences have at most the chance `α` during a flight. -/
def AccidentalBelow (A₁ A₂ : FlyingAtom) (r₁ : ρ₁ → ℤ) (r₂ : ρ₂ → ℤ) (t σ ρ₀ ρ' φ₁ φ₂ : ℝ) (k : Set (Space3 × Space3)) (s : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)) (α : ℝ) : Prop :=
  ∀ {W : Wander} {a b : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)}, SweptFlight A₁ A₂ r₁ r₂ W t σ ρ₀ ρ' φ₁ φ₂ a b → a 0 = s → accidental (b ρ') k ≤ α

/-- The cost of the accidental coincidences. `u` is the size of the selected part, `N` that of the whole pair, and `Z` that of the whole pair at the start of the pulses. -/
lemma accidental_cost_le {u ε x g Z N a e : ℝ} (u0 : 0 < u) (hx : x ≤ ε * u / 160) (ε0 : 0 < ε) (g0 : 0 ≤ g) (N0 : 0 < N) (hZ : 9 / 10 * N ≤ Z) (a0 : 0 ≤ a) (e0 : 0 ≤ e) (he : 20 * g * e ≤ ε * (u * N)) :
    8 * ((8 * x + g * Z * ((a + e) / Z ^ 2)) / (9 / 10 * u)) ≤ ε + 10 * g * a / (u * N) := by
  have Z0 : 0 < Z := lt_of_lt_of_le (by positivity) hZ
  have e1 : g * Z * ((a + e) / Z ^ 2) = g * (a + e) / Z := by field_simp
  have p1 : 8 * (8 * x / (9 / 10 * u)) ≤ ε / 2 := by rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith [mul_pos ε0 u0]
  have p2 : 8 * (g * (a + e) / Z / (9 / 10 * u)) ≤ 10 * g * (a + e) / (u * N) := by
    have q : 0 ≤ g * (a + e) := mul_nonneg g0 (add_nonneg a0 e0)
    calc _ ≤ 8 * (g * (a + e) / (9 / 10 * N) / (9 / 10 * u)) := by gcongr
      _ = 800 / 81 * (g * (a + e)) / (u * N) := by field_simp; ring
      _ ≤ 10 * (g * (a + e)) / (u * N) := by gcongr; norm_num
      _ = _ := by ring
  have p3 : 10 * g * e / (u * N) ≤ ε / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have p4 : 10 * g * (a + e) / (u * N) = 10 * g * a / (u * N) + 10 * g * e / (u * N) := by rw [mul_add, add_div]
  rw [e1, add_div, mul_add]
  linarith

/-- **What several pairs in each trial cost**, with real pulses. `f` is the selected part of the pair long after the collision and `R` the rest. When `g` times as many pairs of other pairs come as pairs, the accidental coincidences
cost `S` at most `10 g a / p`. Here `p` is the chance that a pair is selected, and `a` the chance that two atoms of different pairs have offsets that fit together, in the closed set `k` of the selected offsets. Both are those before the
pulses. -/
theorem eventually_trials (Q : Sequence A₁ A₂ r₁ r₂ B X K Y σ ρ₀ ρ' (bothIn E)) (u : UniformBeams A₁ A₂) (mE : MeasurableSet E) {k : Set (Space3 × Space3)} (ck : IsCompact k) (hk : E ⊆ k)
    {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (hf : ∀ i, ∀ᵐ κ, κ ∉ bothIn E → f i κ = 0) (f0 : 0 < sizeOf₂ f) {δ : ℝ} (δ0 : 0 < δ) (δ1 : δ ≤ 1 / 5) (off : offBy B X K Y ^ 2 ≤ δ / 50) {a₀ a₁ b₀ b₁ : ℝ}
    (best : 2 * √2 - δ / 5000 ≤ countCHSH (fun φ₁ φ₂ i j => ∫ κ, modelCount A₁ A₂ φ₁ φ₂ (fun n => f n) 0 i j κ) a₀ a₁ b₀ b₁) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    {ψ : ℕ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (hψ : Tendsto (fun n => ‖ψ n - freeStart A₁ A₂ (t n) f‖) atTop (𝓝 0)) {rest : ℕ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)}
    {R : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} (hR : Settles rest R (bothIn k)) {ε g : ℝ} (ε0 : 0 < ε) (g0 : 0 ≤ g) :
    ∀ᶠ n in atTop, ∀ {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] {d₁ d₂ : ℝ → Ω → Drift}, (∀ φ₁ φ₂ ω, ((d₁ φ₁ ω).both (d₂ φ₂ ω)).Within A₁ A₂ Y) →
      ∀ {a b : ℝ → ℝ → Ω → ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)},
      (∀ φ₁ φ₂ ω, SweptFlight A₁ A₂ r₁ r₂ ((d₁ φ₁ ω).both (d₂ φ₂ ω)) (t n) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ ω) (b φ₁ φ₂ ω)) → (∀ φ₁ φ₂ ω, a φ₁ φ₂ ω 0 = extend (ψ n) + rest n) →
      (∀ φ₁ φ₂ i j, AEStronglyMeasurable (fun ω => countIn (bothIn E) (b φ₁ φ₂ ω ρ' (rung₂ (i, j)))) ν) →
      ∀ ρ : Measure ℕ, meanPairs ρ ≠ 0 → meanPairs ρ ≠ ⊤ → meanOthers ρ ≤ ENNReal.ofReal g * meanPairs ρ → ∀ e₁ e₂ : ℝ≥0∞, e₁ ≠ 0 → e₁ ≠ ⊤ → e₂ ≠ 0 → e₂ ≠ ⊤ →
      2 * √2 - δ - ε - 10 * g * accidental (extend f + R) k / (sizeOf₂ f ^ 2 * sizeOf₂ (extend f + R) ^ 2) <
        trialS ν ρ e₁ e₂ (fun φ₁ φ₂ ω => pairLaw r₁ r₂ (b φ₁ φ₂ ω ρ')) (rungSet E) a₀ a₁ b₀ b₁ := by
  have T0 : 0 ≤ σ := A₁.mirror.duration_nonneg.trans Q.time.mirror₁
  have R0 : ρ₀ ≤ ρ' := by linarith [A₁.split.duration_nonneg, Q.time.before₁, Q.time.after₁]
  have mD := measurableSet_bothIn mE
  have o2 : offBy B X K Y ^ 2 < 1 / 20 := by linarith
  obtain ⟨F, hF⟩ : ∃ F, F = sizeOf₂ f := ⟨_, rfl⟩
  rw [← hF] at f0
  have hk' : bothIn E ⊆ bothIn k := fun _ h => hk h
  -- the whole pair
  obtain ⟨N, hN⟩ : ∃ N, N = sizeOf₂ (extend f + R) := ⟨_, rfl⟩
  have N0 : 0 < N := by
    refine lt_of_lt_of_le f0 ?_
    rw [hF, hN, ← sizeOf₂_extend (ρ₁ := ρ₁) (ρ₂ := ρ₂)]
    refine sizeOf₂_le_whole (D := bothIn E) (fun j => ?_) fun j => (hR.outside j).mono fun κ h hκ => h (hk' hκ)
    rcases extend_cases f j with ⟨i, -, h⟩ | ⟨-, h⟩
    · rw [h]; exact hf i
    · rw [h]; filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (Both Space3 Space3))] with κ h _; exact h
  obtain ⟨A₀, hA₀⟩ : ∃ A₀, A₀ = accidental (extend f + R) k := ⟨_, rfl⟩
  have A00 : 0 ≤ A₀ := by rw [hA₀]; exact accidental_nonneg _ _
  obtain ⟨e, he⟩ : ∃ e, e = ε * (F ^ 2 * N ^ 2) / (20 * g + 1) := ⟨_, rfl⟩
  have e0 : 0 < e := by rw [he]; positivity
  have e1 : 20 * g * e ≤ ε * (F ^ 2 * N ^ 2) := by
    have : (20 * g + 1) * e = ε * (F ^ 2 * N ^ 2) := by rw [he]; field_simp
    linarith
  obtain ⟨x, hx⟩ : ∃ x, x = min (F ^ 2 / 16) (ε * F ^ 2 / 160) := ⟨_, rfl⟩
  have x0 : 0 < x := by rw [hx]; positivity
  have x1 : x ≤ F ^ 2 / 16 := by rw [hx]; exact min_le_left _ _
  have x2 : x ≤ ε * F ^ 2 / 160 := by rw [hx]; exact min_le_right _ _
  have size := tendsto_sizeOf₂ hψ fun n => sizeOf₂_freeStart (t n) f
  rw [← hF] at size
  obtain ⟨θ, mθ, hθ⟩ := hR.phases
  have cn : ∀ φ₁ φ₂, ∀ᶠ n in atTop, CountsNear A₁ A₂ r₁ r₂ Y (t n) σ ρ₀ ρ' φ₁ φ₂ (bothIn E) (ψ n) (rest n) x (9 / 10 * F ^ 2) := fun φ₁ φ₂ => by
    filter_upwards [eventually_counts_near Q u (isCompact_bothIn ck) hk' mD hR.outside ht mθ hθ ((size.eventually (gt_mem_nhds (lt_add_one F))).mono fun _ h => h.le) φ₁ φ₂ x0,
      eventually_counts_ge Q mD hf (hF ▸ f0) o2 ht hψ φ₁ φ₂] with n h1 h2 d₁ d₂ a b a' b' hW fly fly' s s'
    exact ⟨h1 hW fly fly' s s', by rw [hF]; exact h2 hW fly' s'⟩
  obtain ⟨θ', mθ', hθ'⟩ := exists_whole_phases (A₁ := A₁) (A₂ := A₂) mD hf (fun j => (hR.outside j).mono fun κ h hκ => h (hk' hκ)) hψ mθ hθ
  have ak : ∀ φ₁ φ₂, ∀ᶠ n in atTop, AccidentalBelow A₁ A₂ r₁ r₂ (t n) σ ρ₀ ρ' φ₁ φ₂ k (extend (ψ n) + rest n) (A₀ + e) := fun φ₁ φ₂ => by
    filter_upwards [eventually_accidental_le Q.first Q.second u T0 R0 ck ht mθ' hθ' φ₁ φ₂ e0] with n h W a b fly s
    exact (h fly s).trans_eq (by rw [hA₀])
  have size' : Tendsto (fun n => sizeOf₂ (extend (ψ n) + rest n) ^ 2) atTop (𝓝 (N ^ 2)) := by
    exact (tendsto_sizeOf₂_sub hθ' fun n => (sizeOf₂_phase (mθ' n) _).trans hN.symm).pow 2
  have sq := eventually_square Q mD hf (hF ▸ f0) δ0 δ1 off best ht hψ
  filter_upwards [cn a₀ b₀, cn a₀ b₁, cn a₁ b₀, cn a₁ b₁, ak a₀ b₀, ak a₀ b₁, ak a₁ b₀, ak a₁ b₁, sq, size'.eventually (lt_mem_nhds (show 9 / 10 * N ^ 2 < N ^ 2 from by linarith [sq_pos_of_pos N0]))]
    with n k1 k2 k3 k4 l1 l2 l3 l4 sq s1 Ω _ ν _ d₁ d₂ hd a b fly begins meas ρ hm0 hm ho e₁ e₂ h₁ h₁' h₂ h₂'
  have settings : ∀ φ₁ ∈ ({a₀, a₁} : Set ℝ), ∀ φ₂ ∈ ({b₀, b₁} : Set ℝ), CountsNear A₁ A₂ r₁ r₂ Y (t n) σ ρ₀ ρ' φ₁ φ₂ (bothIn E) (ψ n) (rest n) x (9 / 10 * F ^ 2) := by
    rintro φ₁ (rfl | rfl) φ₂ (rfl | rfl) <;> assumption
  have kept : ∀ φ₁ ∈ ({a₀, a₁} : Set ℝ), ∀ φ₂ ∈ ({b₀, b₁} : Set ℝ), AccidentalBelow A₁ A₂ r₁ r₂ (t n) σ ρ₀ ρ' φ₁ φ₂ k (extend (ψ n) + rest n) (A₀ + e) := by
    rintro φ₁ (rfl | rfl) φ₂ (rfl | rfl) <;> assumption
  -- the selected part alone
  choose a' b' fly' first using fun φ₁ φ₂ ω => exists_sweptFlight Q.first Q.second (hd φ₁ φ₂ ω) (t n) T0 R0 φ₁ φ₂ (extend (ψ n))
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = sizeOf₂ (extend (ψ n) + rest n) ^ 2 := ⟨_, rfl⟩
  have sb : ∀ φ₁ φ₂ ω, sizeOf₂ (b φ₁ φ₂ ω ρ') ^ 2 = Z := fun φ₁ φ₂ ω => by
    have cont := (hd φ₁ φ₂ ω).cont
    obtain ⟨_, m₁, n₁⟩ := swept_oneAtom Q.first φ₁ cont.1 cont.2.2.1
    obtain ⟨_, m₂, n₂⟩ := swept_oneAtom Q.second φ₂ cont.2.1 cont.2.2.2
    rw [(fly φ₁ φ₂ ω).pulses.size_eq m₁ n₁ m₂ n₂ T0 R0, begins, hZ]
  have split : ∀ c : Fin 2 × Fin 2 → ℝ, ∑ i, c i = c (0, 0) + c (0, 1) + c (1, 0) + c (1, 1) := fun c => by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; ring
  have Zle : 9 / 10 * N ^ 2 ≤ Z := by rw [hZ]; exact s1.le
  have Z0 : 0 < Z := lt_of_lt_of_le (by positivity) Zle
  have α0 : 0 ≤ (A₀ + e) / Z ^ 2 := by positivity
  have sb0 : ∀ φ₁ φ₂ ω, 0 < sizeOf₂ (b φ₁ φ₂ ω ρ') := fun φ₁ φ₂ ω => (sizeOf₂_nonneg _).lt_of_ne' fun h => by
    have := sb φ₁ φ₂ ω
    rw [h] at this; norm_num at this; linarith
  have key := trialS_gt (ν := ν) (ρ := ρ) hm0 hm g0 ho h₁ h₁' h₂ h₂' (μ := fun φ₁ φ₂ ω => pairLaw r₁ r₂ (b φ₁ φ₂ ω ρ')) (O := rungSet E) (measurableSet_rungSet mE) (a₀ := a₀) (a₁ := a₁) (b₀ := b₀) (b₁ := b₁)
    (c := fun φ₁ φ₂ ω i j => countIn (bothIn E) (b φ₁ φ₂ ω ρ' (rung₂ (i, j)))) (p := fun φ₁ φ₂ ω i j => countIn (bothIn E) (b' φ₁ φ₂ ω ρ' (rung₂ (i, j)))) (Z := Z) (T := 9 / 10 * F ^ 2) (r := (8 * x + g * Z * ((A₀ + e) / Z ^ 2)) / (9 / 10 * F ^ 2)) (x := x)
    (S := 2 * √2 - δ) Z0 (by positivity) x0 (fun φ₁ φ₂ ω => isProbabilityMeasure_pairLaw (sb0 _ _ _))
    (fun φ₁ φ₂ ω i j => by rw [pairLaw_outcome (rungs_injective Q.first.inj Q.first.ne) (rungs_injective Q.second.inj Q.second.ne) (sb0 _ _ _) mE, sb]) (fun _ _ _ _ _ => countIn_nonneg _ _) (fun φ₁ φ₂ ω i j => ?_) meas
    (fun φ₁ m₁ φ₂ m₂ ω i j => (settings φ₁ m₁ φ₂ m₂ (hd _ _ ω) (fly _ _ ω) (fly' _ _ ω) (begins _ _ _) (first _ _ _)).1 _)
    (fun φ₁ m₁ φ₂ m₂ ω => (settings φ₁ m₁ φ₂ m₂ (hd _ _ ω) (fly _ _ ω) (fly' _ _ ω) (begins _ _ _) (first _ _ _)).2.trans_eq (split _))
    (fun {ι} _ ν' _ z all => sq ν' (d₁ := fun φ i => d₁ φ (z i)) (d₂ := fun φ i => d₂ φ (z i)) (fun φ₁ φ₂ i => hd φ₁ φ₂ (z i)) (a := fun φ₁ φ₂ i => a' φ₁ φ₂ (z i)) (b := fun φ₁ φ₂ i => b' φ₁ φ₂ (z i))
      (fun φ₁ φ₂ i => fly' φ₁ φ₂ (z i)) (fun φ₁ φ₂ i => first φ₁ φ₂ (z i)) fun φ₁ φ₂ i j => (show Measurable _ from fun s _ => all _).aestronglyMeasurable)
    (α := (A₀ + e) / Z ^ 2) α0 (fun φ₁ m₁ φ₂ m₂ ω => ?_) (div_mul_cancel₀ _ (by positivity)).ge
  · refine lt_of_le_of_lt ?_ key
    have cost := accidental_cost_le (u := F ^ 2) (N := N ^ 2) (by positivity) x2 ε0 g0 (by positivity) Zle A00 e0.le e1
    rw [← hA₀, ← hF, ← hN]
    linarith
  · have q := sum_counts_le (b φ₁ φ₂ ω ρ') mD
    rw [sb] at q
    have n1 := fun i j => countIn_nonneg (bothIn E) (b φ₁ φ₂ ω ρ' (rung₂ (i, j)))
    have a := n1 0 0; have b := n1 0 1; have c := n1 1 0; have d := n1 1 1
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith
  · refine (sum_accidental_le (sb0 φ₁ φ₂ ω) mE).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [sb]
    refine div_le_div_of_nonneg_right (le_trans ?_ (kept φ₁ m₁ φ₂ m₂ (fly φ₁ φ₂ ω) (begins _ _ _))) (sq_nonneg _)
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hk)

/-! ## The colliding pair -/

/-- The closed set of the selected offsets is compact. -/
lemma isCompact_selected (M : TwoMasses) (P₀ : Space3) (w η : ℝ) : IsCompact (M.selected (Metric.closedBall P₀ w) (Metric.closedBall 0 η)) := by
  have k := ((isCompact_closedBall P₀ w).prod (isCompact_closedBall (0 : Space3) η)).image (f := M.split) (by unfold TwoMasses.split; fun_prop)
  have h3 : M.μ₂ = 1 - M.μ₁ := by linarith [M.μ_add]
  convert k using 1
  ext κ
  constructor
  · intro h
    refine ⟨(κ.1 + κ.2, M.μ₂ • κ.1 - M.μ₁ • κ.2), h, ?_⟩
    have e1 : M.μ₁ • (κ.1 + κ.2) + (M.μ₂ • κ.1 - M.μ₁ • κ.2) = κ.1 := by rw [h3]; module
    have e2 : M.μ₂ • (κ.1 + κ.2) - (M.μ₂ • κ.1 - M.μ₁ • κ.2) = κ.2 := by rw [h3]; module
    simp only [TwoMasses.split, e1, e2]
  · rintro ⟨y, hy, rfl⟩
    exact (split_mem M _ _ y).2 hy

lemma selected_mono (M : TwoMasses) (P₀ : Space3) (w η : ℝ) : M.selected (Metric.ball P₀ w) (Metric.ball 0 η) ⊆ M.selected (Metric.closedBall P₀ w) (Metric.closedBall 0 η) :=
  fun _ h => ⟨Metric.ball_subset_closedBall h.1, Metric.ball_subset_closedBall h.2⟩

/-- The four laser beams are uniformly continuous. -/
structure BraggBeams.Uniform (B : BraggBeams) : Prop where
  mirror₁ : UniformContinuous B.mirror₁.strength
  mirror₂ : UniformContinuous B.mirror₂.strength
  split₁ : UniformContinuous B.split₁.strength
  split₂ : UniformContinuous B.split₂.strength

end PhyslibColdAtoms.Scattering
