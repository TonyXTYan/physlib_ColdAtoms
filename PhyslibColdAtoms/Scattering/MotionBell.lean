/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.DerivedBell
import PhyslibColdAtoms.Scattering.PulseSolutions

/-!
# `S > 2√2 - δ` from the equation of motion in the laser beams

## Overview

The bounds on `S` in `CrossedGaussianBell` are for a model of a long flight: each path of an atom sees the beam at its own place, and what a mirror pulse misses doesn't interfere with
the rest. This file derives both from the equation of motion of the two atoms in their beams. The place of an atom is an operator in that equation, and nothing is assumed about it.

## Key results

* `LongTail.tendsto_derived_chsh` : **`S` from the equation of motion settles to the one of the model**, for any laser phases, beams, pulse shapes and masses.
* `LongTail.exists_motion` : every colliding pair has a flight through the beams. It has only one, by `PairFlight.unique`.
* `SixTail.motion_two_gaussian_chsh_near_max` : **two Gaussian atoms that collide and then obey the equation of motion in the beams reach `S > 2√2 - δ`.** `motion_two_gaussian_chsh_cheap` has it
  for any pulses that cost little.

## Hypotheses

The beams are bounded and as wide as a fixed part of the flight distance. Two momentum states per atom and pulse, which `LadderBell` drops, a constant laser frequency during a pulse, which `SweptBell` drops, mirror pulses that are symmetric in time, the
same pulse shape and laser phase everywhere in a beam, and no force between the atoms during the pulses. Between the collision and the pulses the wave is the exact one of the two atoms. This is a limit for long flights, with no rate
for `S`. The input `nearSelected` sets amplitudes outside the selected momenta to zero before
the pulses. The limit uses one pair per trial and positive asymptotic selected weight. It does
not bound leakage into the selection from an unrestricted input.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate ENNReal

namespace LongTail

variable {L : LongTail} {D R : ℝ} (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6) (M : TwoMasses)
  {F : Space3 → SquareIntegrable} (hF : Continuous F) (hF2 : Integrable fun P => ‖F P‖ ^ 2) {G : Space3 → Space3 → ℂ} (hG : IsFinal hR hD M F G)
include hF hF2 hG

omit hF hF2 hG in
/-- From the frame at rest to the one that turns with the lasers. -/
lemma tendsto_frame (A₁ A₂ : FlyingAtom) {t : ℕ → ℝ} {a₀ ψ : ℕ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)} {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)}
    (h : ∀ n i, a₀ n i = ph (t n * (![0, A₁.freq] i.1 + ![0, A₂.freq] i.2)) • ψ n i) (near : Tendsto (fun n => ‖ψ n - fun i => mult (pairPhase A₁ A₂ (t n) i) (f i)‖) atTop (𝓝 0)) :
    Tendsto (fun n => ‖a₀ n - fun i => mult (fun κ => ph (-(t n * (pairMirror A₁ A₂).energy i κ))) (f i)‖) atTop (𝓝 0) := by
  refine near.congr fun n => ?_
  have e : ∀ i, ‖(a₀ n - fun i => mult (fun κ => ph (-(t n * (pairMirror A₁ A₂).energy i κ))) (f i)) i‖ = ‖(ψ n - fun i => mult (pairPhase A₁ A₂ (t n) i) (f i)) i‖ := fun i => by
    rw [Pi.sub_apply, Pi.sub_apply, mult_energy, h, ← smul_sub, norm_smul, norm_ph, one_mul]
  rw [Pi.norm_def, Pi.norm_def]
  congr 2
  funext i
  exact NNReal.eq (e i).symm

omit hF hF2 hG in
/-- A wave with a phase that depends only on the state. -/
lemma unphase {c : ℂ} (hc : ‖c‖ = 1) {x : Packet (Both Space3 Space3)} {g : Both Space3 Space3 → ℂ} (h : x =ᵐ[volume] fun κ => c * g κ) : x = c • (conj c • x) ∧ (conj c • x : Packet (Both Space3 Space3)) =ᵐ[volume] g := by
  have cc : conj c * c = 1 := by rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hc]; norm_num
  refine ⟨by rw [smul_smul, mul_comm, cc, one_smul], ?_⟩
  filter_upwards [h, Lp.coeFn_smul (conj c) x] with κ s1 s2
  rw [s2, Pi.smul_apply, s1, smul_eq_mul, ← mul_assoc, cc, one_mul]

/-- **The start of a pair settles** to fixed momenta, in the frame that turns with the lasers. -/
theorem tendsto_start (B : BraggBeams) (P₀ p p' : Space3) (T₁ T₂ : ℝ) {E : Fin 2 × Fin 2 → Set (Space3 × Space3)} (mE : ∀ i, MeasurableSet (E i)) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    {Φ : ℕ → Space3 → Space3 → ℂ} (hΦ : ∀ n, IsWaveOfPair M (t n) (fun P => flight hR hD M.c_pos (t n) (F P)) (Φ n)) {a₀ : ℕ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)}
    (start : ∀ n i, a₀ n i =ᵐ[volume] fun κ => ph (t n * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) *
      nearSelected p p' (E i) (Φ n) i κ) {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (hf : f = fun i => (memLp_near_final hR hD M hF2 hG p p' (mE i) i).toLp _) :
    Tendsto (fun n => ‖a₀ n - fun i => mult (fun κ => ph (-(t n * (pairMirror (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂)).energy i κ))) (f i)‖) atTop (𝓝 0) := by
  have k := fun n i => unphase (norm_ph _) (start n i)
  refine tendsto_frame _ _ (fun n i => (k n i).1) ?_
  subst hf
  exact tendsto_near hR hD M hF hF2 hG B P₀ p p' T₁ T₂ mE ht hΦ (fun n i => (k n i).2)

/-- **`S` of two atoms that obey the equation of motion in the laser beams is the one of the model**, long after the collision. `Φ n` is the wave of the colliding pair at the time `t n`, when the
mirror pulses start. `a` and `b` are the amplitudes during the mirror pulses and during the splitting pulses for each choice of the two laser phases, and they start as the part of the wave
with the selected momenta, in the frame that turns with the lasers. -/
theorem tendsto_derived_chsh (B : BraggBeams) {C : ℝ} (hC : ∀ κ, B.mirror₁.strength κ ≤ C ∧ B.split₁.strength κ ≤ C ∧ B.mirror₂.strength κ ≤ C ∧ B.split₂.strength κ ≤ C)
    (P₀ : Space3) {p p' : Space3} (hp : p ≠ p') {T₁ T₂ σ ρ₀ ρ₁ : ℝ} (h₁ : B.lasers.mirror₁.duration ≤ σ) (h₂ : B.lasers.mirror₂.duration ≤ σ)
    (j₁ : ρ₀ ≤ B.lasers.mirror₁.duration + T₁) (j₂ : ρ₀ ≤ B.lasers.mirror₂.duration + T₂) (k₁ : B.lasers.mirror₁.duration + T₁ + B.lasers.split₁.duration ≤ ρ₁)
    (k₂ : B.lasers.mirror₂.duration + T₂ + B.lasers.split₂.duration ≤ ρ₁) {W V : Set Space3} (hW : MeasurableSet W) (hV : MeasurableSet V)
    (held : 0 < ∫ P in W, selWeight p p' V (scatteringOperator hR hD (F P))) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    {Φ : ℕ → Space3 → Space3 → ℂ} (hΦ : ∀ n, IsWaveOfPair M (t n) (fun P => flight hR hD M.c_pos (t n) (F P)) (Φ n))
    {a b : ℝ → ℝ → ℕ → ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)}
    (fly : ∀ φ₁ φ₂ n, PairFlight (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) (t n) σ ρ₀ ρ₁ φ₁ φ₂ (a φ₁ φ₂ n) (b φ₁ φ₂ n))
    (start : ∀ φ₁ φ₂ n i, a φ₁ φ₂ n 0 i =ᵐ[volume] fun κ => ph (t n * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) *
      nearSelected p p' (M.selected W V) (Φ n) i κ) (a₀ a₁ b₀ b₁ : ℝ) :
    Tendsto (fun n => countCHSH (fun φ₁ φ₂ i j => countIn (bothIn (M.selected W V)) (b φ₁ φ₂ n ρ₁ (i, j))) a₀ a₁ b₀ b₁ -
      windowCHSH M (B.sequence M) W P₀ (t n) T₁ T₂ (fun P => flight hR hD M.c_pos (t n) (F P)) p p' V a₀ a₁ b₀ b₁) atTop (𝓝 0) := by
  obtain ⟨A₁, hA₁⟩ : ∃ A, A = B.flying₁ M P₀ p p' T₁ := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A, A = B.flying₂ M P₀ p p' T₂ := ⟨_, rfl⟩
  have mE := measurableSet_selected M hW hV
  have mD := measurableSet_bothIn mE
  obtain ⟨f, hf⟩ : ∃ f : Fin 2 × Fin 2 → Packet (Both Space3 Space3), f = fun i => (memLp_near_final hR hD M hF2 hG p p' mE i).toLp _ := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ → Fin 2 × Fin 2 → ℂ, c = fun n i => ph (t n * (![0, A₁.freq] i.1 + ![0, A₂.freq] i.2)) := ⟨_, rfl⟩
  have nc : ∀ n i, ‖c n i‖ = 1 := fun n i => by rw [hc]; exact norm_ph _
  have cc : ∀ n i, conj (c n i) * c n i = 1 := fun n i => by rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, nc]; norm_num
  -- the wave in the frame at rest
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ → ℝ → ℕ → Fin 2 × Fin 2 → Packet (Both Space3 Space3), ψ = fun φ₁ φ₂ n i => conj (c n i) • a φ₁ φ₂ n 0 i := ⟨_, rfl⟩
  have aψ : ∀ φ₁ φ₂ n i, a φ₁ φ₂ n 0 i = c n i • ψ φ₁ φ₂ n i := fun φ₁ φ₂ n i => by rw [hψ, smul_smul, mul_comm, cc, one_smul]
  have ψΦ : ∀ φ₁ φ₂ n i, ψ φ₁ φ₂ n i =ᵐ[volume] nearSelected p p' (M.selected W V) (Φ n) i := fun φ₁ φ₂ n i => by
    have s := start φ₁ φ₂ n i
    rw [← hA₁, ← hA₂] at s
    filter_upwards [s, Lp.coeFn_smul (conj (c n i)) (a φ₁ φ₂ n 0 i)] with κ s1 s2
    have e : c n i = ph (t n * (![0, A₁.freq] i.1 + ![0, A₂.freq] i.2)) := by rw [hc]
    rw [hψ, s2, Pi.smul_apply, s1, ← e, smul_eq_mul, ← mul_assoc, cc, one_mul]
  obtain ⟨g, hg⟩ : ∃ g : ℕ → Fin 2 × Fin 2 → Packet (Both Space3 Space3), g = fun n i => mult (pairPhase A₁ A₂ (t n) i) (f i) := ⟨_, rfl⟩
  have near : ∀ φ₁ φ₂, Tendsto (fun n => ‖ψ φ₁ φ₂ n - g n‖) atTop (𝓝 0) := fun φ₁ φ₂ => by
    rw [hg, hf, hA₁, hA₂]; exact tendsto_near hR hD M hF hF2 hG B P₀ p p' T₁ T₂ (fun _ => mE) ht hΦ (ψΦ φ₁ φ₂)
  -- the limit
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℝ → ℝ → Fin 2 → Fin 2 → ℝ, N₀ = fun φ₁ φ₂ i j => ∫ κ in bothIn (M.selected W V), modelCount A₁ A₂ φ₁ φ₂ (fun n => f n) 0 i j κ := ⟨_, rfl⟩
  have counts : ∀ φ₁ φ₂ i j τ, Tendsto (fun n => countIn (bothIn (M.selected W V)) (b φ₁ φ₂ n ρ₁ (i, j))) atTop
      (𝓝 (∫ κ in bothIn (M.selected W V), modelCount A₁ A₂ φ₁ φ₂ (fun n => f n) τ i j κ)) := fun φ₁ φ₂ i j τ => by
    refine tendsto_pair_counts (A₁ := A₁) (A₂ := A₂) (by rw [hA₁]; exact hp) (by rw [hA₂]; exact fun h => hp (neg_injective h)) (B := C) (by rw [hA₁, hA₂]; exact hC) (σ := σ) (ρ₀ := ρ₀)
      (by rw [hA₁]; exact h₁) (by rw [hA₂]; exact h₂) (by rw [hA₁]; exact j₁) (by rw [hA₂]; exact j₂) (by rw [hA₁]; exact k₁) (by rw [hA₂]; exact k₂) f ht
      (a := a φ₁ φ₂) (b := b φ₁ φ₂) (by rw [hA₁, hA₂]; exact fly φ₁ φ₂) ?_ mD i j τ
    rw [hf, hA₁, hA₂]
    exact tendsto_start hR hD M hF hF2 hG B P₀ p p' T₁ T₂ (fun _ => mE) ht hΦ (start φ₁ φ₂) rfl
  have same : ∀ φ₁ φ₂ i j τ, ∫ κ in bothIn (M.selected W V), modelCount A₁ A₂ φ₁ φ₂ (fun n => f n) τ i j κ = N₀ φ₁ φ₂ i j := fun φ₁ φ₂ i j τ => by
    rw [hN₀]; exact tendsto_nhds_unique (counts φ₁ φ₂ i j τ) (counts φ₁ φ₂ i j 0)
  have exact_counts : ∀ φ₁ φ₂ i j, Tendsto (fun n => countIn (bothIn (M.selected W V)) (b φ₁ φ₂ n ρ₁ (i, j))) atTop (𝓝 (N₀ φ₁ φ₂ i j)) := fun φ₁ φ₂ i j => by
    rw [hN₀]; exact counts φ₁ φ₂ i j 0
  have model_counts : ∀ φ₁ φ₂ i j, Tendsto (fun n => ∫ κ in bothIn (M.selected W V), modelWave A₁ A₂ φ₁ φ₂ (t n) (fun i => ψ 0 0 n i) i j κ) atTop (𝓝 (N₀ φ₁ φ₂ i j)) :=
    fun φ₁ φ₂ i j => by
    have e : ∀ n, ∫ κ in bothIn (M.selected W V), modelWave A₁ A₂ φ₁ φ₂ (t n) (fun i => g n i) i j κ = N₀ φ₁ φ₂ i j := fun n => by
      rw [← same φ₁ φ₂ i j (t n)]
      rw [hg]; exact integral_modelWave_free A₁ A₂ φ₁ φ₂ (t n) _ f i j
    have ng : ∀ n, ‖g n‖ ≤ ‖f‖ := fun n => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
      rw [hg]
      refine (norm_mult_le (tame_pairPhase A₁ A₂ (t n) i).1 (C := 1) (fun κ => (norm_pairPhase A₁ A₂ (t n) i κ).le) (f i)).trans ?_
      rw [one_mul]; exact norm_le_pi_norm f i
    have z : Tendsto (fun n => 144 * (‖ψ 0 0 n - g n‖ * (‖ψ 0 0 n - g n‖ + 2 * ‖f‖))) atTop (𝓝 0) := by
      simpa using ((near 0 0).mul ((near 0 0).add_const (2 * ‖f‖))).const_mul 144
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) z)
    rw [← e n, Real.norm_eq_abs]
    refine (abs_modelWave_sub_le A₁ A₂ φ₁ φ₂ (t n) mD _ _ i j).trans ?_
    have h1 : ‖ψ 0 0 n‖ ≤ ‖ψ 0 0 n - g n‖ + ‖g n‖ := by simpa using norm_add_le (ψ 0 0 n - g n) (g n)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith [ng n]) (norm_nonneg _)) (by norm_num)
  have pos : ∀ φ₁ φ₂, N₀ φ₁ φ₂ 0 0 + N₀ φ₁ φ₂ 0 1 + N₀ φ₁ φ₂ 1 0 + N₀ φ₁ φ₂ 1 1 ≠ 0 := fun φ₁ φ₂ h => by
    simp only [hN₀] at h
    rw [sum_modelCount] at h
    have fG : ∀ᵐ κ, ∀ i, f i κ = nearSelected p p' (M.selected W V) G i κ := ae_all_iff.2 fun i => by rw [hf]; exact MemLp.coeFn_toLp _
    refine near_final_ne_zero hR hD M hG p p' hW hV held ?_
    filter_upwards [ae_zero_of_sum mD f h, fG] with κ s1 s2 i
    by_cases hκ : κ ∈ bothIn (M.selected W V)
    · rw [← s2 i]; exact s1 hκ i
    · exact near_of_notMem G i hκ
  have k1 := tendsto_countCHSH exact_counts pos a₀ a₁ b₀ b₁
  have k2 := tendsto_countCHSH model_counts pos a₀ a₁ b₀ b₁
  have k3 := k1.sub k2
  rw [sub_self] at k3
  refine k3.congr fun n => ?_
  rw [windowCHSH_eq_countCHSH B P₀ p p' (t n) T₁ T₂ hW hV (hΦ n) (ψΦ 0 0 n), hA₁, hA₂]

omit hF hG in
/-- **The wave of every colliding pair has a flight through the beams**, for all laser phases. By `PairFlight.unique` it has only one. -/
theorem exists_motion (B : BraggBeams) {C : ℝ} (hC : ∀ κ, B.mirror₁.strength κ ≤ C ∧ B.split₁.strength κ ≤ C ∧ B.mirror₂.strength κ ≤ C ∧ B.split₂.strength κ ≤ C)
    (P₀ p p' : Space3) (T₁ T₂ : ℝ) {σ ρ₀ ρ₁ : ℝ} (hσ : 0 ≤ σ) (hρ : ρ₀ ≤ ρ₁) {E : Set (Space3 × Space3)} (mE : MeasurableSet E) {t : ℕ → ℝ}
    {Φ : ℕ → Space3 → Space3 → ℂ} (hΦ : ∀ n, IsWaveOfPair M (t n) (fun P => flight hR hD M.c_pos (t n) (F P)) (Φ n)) :
    ∃ a b : ℝ → ℝ → ℕ → ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3),
      (∀ φ₁ φ₂ n, PairFlight (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) (t n) σ ρ₀ ρ₁ φ₁ φ₂ (a φ₁ φ₂ n) (b φ₁ φ₂ n)) ∧
      ∀ φ₁ φ₂ n i, a φ₁ φ₂ n 0 i =ᵐ[volume] fun κ => ph (t n * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) *
        nearSelected p p' E (Φ n) i κ := by
  have mem : ∀ n i, MemLp (nearSelected p p' E (Φ n) i) 2 := fun n i => by
    have m := measurable_near p p' mE (hΦ n).measurable i
    refine (memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable).2 ⟨(m.norm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)]
    simp only [← enorm_sq_eq]
    refine (lintegral_near_le M p p' E (hΦ n).measurable i).trans_lt ?_
    have e := (measurePreserving_split M).lintegral_comp (f := fun y : Space3 × Space3 => density (Φ n) y.1 y.2)
      ((show Measurable fun y : Space3 × Space3 => Φ n y.1 y.2 from (hΦ n).measurable).eNorm.pow_const 2)
    simp only [density] at e
    rw [e]
    exact (lintegral_wave hR hD M hF2 (hΦ n)).trans_lt ENNReal.ofReal_lt_top
  choose a b h h0 using fun φ₁ φ₂ n => exists_pairFlight (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) hC (t n) hσ hρ φ₁ φ₂
    (fun i => ph (t n * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) • (mem n i).toLp _)
  refine ⟨a, b, h, fun φ₁ φ₂ n i => ?_⟩
  rw [h0]
  filter_upwards [Lp.coeFn_smul (ph (t n * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2))) ((mem n i).toLp _), (mem n i).coeFn_toLp] with κ s1 s2
  rw [s1, Pi.smul_apply, s2, smul_eq_mul]

end LongTail

namespace SixTail

variable {L : LongTail} {D R κ₀ : ℝ} (H : SixTail L D R κ₀)
include H

/-- **The same as `motion_two_gaussian_chsh_near_max` for any pulses that cost little.** The bound `ε₀` for the cost depends only on `δ`. It also says that some pairs have the selected momenta. -/
theorem motion_two_gaussian_chsh_cheap (h0 : L.outerSin 0 ≠ 0) (ha : L.scatteringLength ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε₀ > (0 : ℝ), ∃ k₀ > (0 : ℝ), ∀ k ∈ Ioo 0 k₀, ∀ (M : TwoMasses) {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (q₁ q₂ x₁ x₂ : Space3) (n₀ n n' : Direction) {w : ℝ},
      0 < w → M.μ₂ • q₁ - M.μ₁ • q₂ = k • (n₀ : Space3) → n ≠ n₀ → n' ≠ n₀ → n ≠ n' → (x₁ ≠ x₂ → w < k) →
      ∃ D₀ > (0 : ℝ), ∃ l₀ > (0 : ℝ), ∀ {l : ℝ} (hl : 0 < l), l₀ < l → ∀ E : PulseErrors,
      E.cost (M.ħ * ‖k • (n' : Space3) - k • (n : Space3)‖ * w / M.total) ≤ ε₀ → E.mismatch ^ 2 ≤ ε₀ → ∀ (χ : ℝ) {r₀ : ℝ}, 0 < r₀ → ∀ T₁ T₂ : ℝ, |T₁ - T₂| < D₀ →
      ∃ η₀ > (0 : ℝ), ∀ η ∈ Ioo 0 η₀,
      0 < (∫ P in Metric.ball (q₁ + q₂) w, selWeight (k • (n : Space3)) (k • (n' : Space3)) (Metric.ball 0 η) (LongTail.scatteringOperator H.core_lt H.tail_le
        (((isPairWave_twoAtomsAt (mul_pos hl h₁) (mul_pos hl h₂) M.μ_add q₁ q₂ x₁ x₂).memLp P).toLp (twoAtomsAt (l * s₁) (l * s₂) M.μ₁ M.μ₂ q₁ q₂ x₁ x₂ P)))) ∧ ∃ α : ℝ, ∀ B : BraggBeams,
        (B.sequence M).Fits E χ (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) (Metric.ball (q₁ + q₂) w) r₀ →
        ∀ {C : ℝ}, (∀ κ, B.mirror₁.strength κ ≤ C ∧ B.split₁.strength κ ≤ C ∧ B.mirror₂.strength κ ≤ C ∧ B.split₂.strength κ ≤ C) →
        ∀ {σ ρ₀ ρ₁ : ℝ}, B.lasers.mirror₁.duration ≤ σ → B.lasers.mirror₂.duration ≤ σ → ρ₀ ≤ B.lasers.mirror₁.duration + T₁ → ρ₀ ≤ B.lasers.mirror₂.duration + T₂ →
          B.lasers.mirror₁.duration + T₁ + B.lasers.split₁.duration ≤ ρ₁ → B.lasers.mirror₂.duration + T₂ + B.lasers.split₂.duration ≤ ρ₁ →
        ∀ {t : ℕ → ℝ}, Tendsto t atTop atTop → ∀ {Φ : ℕ → Space3 → Space3 → ℂ}, (∀ m, IsWaveOfPair M (t m) (fun P => LongTail.flight H.core_lt H.tail_le M.c_pos (t m)
            (((isPairWave_twoAtomsAt (mul_pos hl h₁) (mul_pos hl h₂) M.μ_add q₁ q₂ x₁ x₂).memLp P).toLp (twoAtomsAt (l * s₁) (l * s₂) M.μ₁ M.μ₂ q₁ q₂ x₁ x₂ P))) (Φ m)) →
        ∀ {a b : ℝ → ℝ → ℕ → ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)},
          (∀ φ₁ φ₂ m, PairFlight (B.flying₁ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₁) (B.flying₂ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₂)
            (t m) σ ρ₀ ρ₁ φ₁ φ₂ (a φ₁ φ₂ m) (b φ₁ φ₂ m)) →
          (∀ φ₁ φ₂ m i, a φ₁ φ₂ m 0 i =ᵐ[volume] fun κ =>
            ph (t m * (![0, (B.flying₁ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₁).freq] i.1 +
              ![0, (B.flying₂ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₂).freq] i.2)) *
            nearSelected (k • (n : Space3)) (k • (n' : Space3)) (M.selected (Metric.ball (q₁ + q₂) w) (Metric.ball 0 η)) (Φ m) i κ) →
          ∀ᶠ m in atTop, 2 * Real.sqrt 2 - δ < countCHSH (fun φ₁ φ₂ i j => countIn (bothIn (M.selected (Metric.ball (q₁ + q₂) w) (Metric.ball 0 η))) (b φ₁ φ₂ m ρ₁ (i, j)))
            α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) := by
  obtain ⟨ε₀, hε₀, k₀, hk₀, hmain⟩ := H.window_two_gaussian_chsh_cheap h0 ha (half_pos hδ)
  refine ⟨ε₀, hε₀, k₀, hk₀, fun k hk M s₁ s₂ h₁ h₂ q₁ q₂ x₁ x₂ n₀ n n' w hw hq hn hn' hnn hwk => ?_⟩
  obtain ⟨D₀, hD₀, l₀, hl₀, h3⟩ := hmain k hk M h₁ h₂ q₁ q₂ x₁ x₂ n₀ n n' hw hq hn hn' hnn hwk
  refine ⟨D₀, hD₀, l₀, hl₀, fun {l} hl hlt E hE hE' χ r₀ hr₀ T₁ T₂ hT => ?_⟩
  obtain ⟨η₀, hη₀, h5⟩ := h3 hl hlt E hE hE' χ hr₀ T₁ T₂ hT
  refine ⟨η₀, hη₀, fun η hη => ?_⟩
  obtain ⟨held, α, hα⟩ := h5 η hη
  have pw := isPairWave_twoAtomsAt (mul_pos hl h₁) (mul_pos hl h₂) M.μ_add q₁ q₂ x₁ x₂
  have eS : ∀ P, selWeight (k • (n : Space3)) (k • (n' : Space3)) (Metric.ball 0 η) (LongTail.scatteringOperator H.core_lt H.tail_le ((pw.memLp P).toLp
      (twoAtomsAt (l * s₁) (l * s₂) M.μ₁ M.μ₂ q₁ q₂ x₁ x₂ P))) = selWeight (k • (n : Space3)) (k • (n' : Space3)) (Metric.ball 0 η)
        (L.outMomenta (twoAtomsAt (l * s₁) (l * s₂) M.μ₁ M.μ₂ q₁ q₂ x₁ x₂ P)) := fun P =>
    (sel_congr _ _ _ (LongTail.scatteringOperator_continuous H.core_lt H.tail_le (LongTail.continuous_slice pw P) (pw.memLp P))).2
  refine ⟨by simp only [eS]; exact held, α, fun B hB C hC σ ρ₀ ρ₁ g₁ g₂ j₁ j₂ g₃ g₄ t ht Φ hΦ a b fly start => ?_⟩
  have hp : k • (n : Space3) ≠ k • (n' : Space3) := fun h => hnn (Subtype.ext (smul_right_injective Space3 hk.1.ne' h))
  have cF : Continuous fun P => (pw.memLp P).toLp (twoAtomsAt (l * s₁) (l * s₂) M.μ₁ M.μ₂ q₁ q₂ x₁ x₂ P) := pw.cont_toLp
  have F2 : Integrable fun P => ‖(pw.memLp P).toLp (twoAtomsAt (l * s₁) (l * s₂) M.μ₁ M.μ₂ q₁ q₂ x₁ x₂ P)‖ ^ 2 := by simpa only [norm_toLp_sq] using pw.sq
  obtain ⟨G, hG⟩ := LongTail.exists_isFinal H.core_lt H.tail_le M cF
  have key := LongTail.tendsto_derived_chsh H.core_lt H.tail_le M cF F2 hG B hC (q₁ + q₂) hp g₁ g₂ j₁ j₂ g₃ g₄ (W := Metric.ball (q₁ + q₂) w) (V := Metric.ball 0 η)
    measurableSet_ball measurableSet_ball (by simp only [eS]; exact held) ht hΦ fly start α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4)
  filter_upwards [ht.eventually hα, key.eventually (lt_mem_nhds (show -(δ / 2) < 0 by linarith))] with m e1 e2
  have e3 := e1 (B.sequence M) hB
  linarith

/-- **Two Gaussian atoms that collide and then obey the equation of motion in the laser beams reach `2√2`.** For any `δ > 0`, any masses, any beam direction away from two different
selected directions, and total momenta in a window of any radius `w > 0`: a slow enough pair with narrow enough beams, good enough pulses and small enough selections gives
`S > 2√2 - δ` for every long enough time `t n` between the collision and the mirror pulses. `S` comes from the numbers of pairs with the selected momenta and each outcome after the last pulse,
for the amplitudes `b` that solve the equation of motion. That each path of an atom sees the beam at its own place, and that what the mirror pulses miss doesn't interfere, is not
assumed. -/
theorem motion_two_gaussian_chsh_near_max (h0 : L.outerSin 0 ≠ 0) (ha : L.scatteringLength ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k₀ > (0 : ℝ), ∀ k ∈ Ioo 0 k₀, ∀ (M : TwoMasses) {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (q₁ q₂ x₁ x₂ : Space3) (n₀ n n' : Direction) {w : ℝ},
      0 < w → M.μ₂ • q₁ - M.μ₁ • q₂ = k • (n₀ : Space3) → n ≠ n₀ → n' ≠ n₀ → n ≠ n' → (x₁ ≠ x₂ → w < k) →
      ∃ D₀ > (0 : ℝ), ∃ l₀ > (0 : ℝ), ∀ {l : ℝ} (hl : 0 < l), l₀ < l → ∃ V₀ ∈ Ioo (0 : ℝ) (3 / 20), ∀ (u χ : ℝ) {r₀ : ℝ}, 0 < r₀ → ∀ T₁ T₂ : ℝ, |T₁ - T₂| < D₀ →
      ∃ η₀ > (0 : ℝ), ∀ η ∈ Ioo 0 η₀, ∃ α : ℝ, ∀ B : BraggBeams,
        (B.sequence M).Fits (.small u V₀) χ (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) (Metric.ball (q₁ + q₂) w) r₀ →
        ∀ {C : ℝ}, (∀ κ, B.mirror₁.strength κ ≤ C ∧ B.split₁.strength κ ≤ C ∧ B.mirror₂.strength κ ≤ C ∧ B.split₂.strength κ ≤ C) →
        ∀ {σ ρ₀ ρ₁ : ℝ}, B.lasers.mirror₁.duration ≤ σ → B.lasers.mirror₂.duration ≤ σ → ρ₀ ≤ B.lasers.mirror₁.duration + T₁ → ρ₀ ≤ B.lasers.mirror₂.duration + T₂ →
          B.lasers.mirror₁.duration + T₁ + B.lasers.split₁.duration ≤ ρ₁ → B.lasers.mirror₂.duration + T₂ + B.lasers.split₂.duration ≤ ρ₁ →
        ∀ {t : ℕ → ℝ}, Tendsto t atTop atTop → ∀ {Φ : ℕ → Space3 → Space3 → ℂ}, (∀ m, IsWaveOfPair M (t m) (fun P => LongTail.flight H.core_lt H.tail_le M.c_pos (t m)
            (((isPairWave_twoAtomsAt (mul_pos hl h₁) (mul_pos hl h₂) M.μ_add q₁ q₂ x₁ x₂).memLp P).toLp (twoAtomsAt (l * s₁) (l * s₂) M.μ₁ M.μ₂ q₁ q₂ x₁ x₂ P))) (Φ m)) →
        ∀ {a b : ℝ → ℝ → ℕ → ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)},
          (∀ φ₁ φ₂ m, PairFlight (B.flying₁ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₁) (B.flying₂ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₂)
            (t m) σ ρ₀ ρ₁ φ₁ φ₂ (a φ₁ φ₂ m) (b φ₁ φ₂ m)) →
          (∀ φ₁ φ₂ m i, a φ₁ φ₂ m 0 i =ᵐ[volume] fun κ =>
            ph (t m * (![0, (B.flying₁ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₁).freq] i.1 +
              ![0, (B.flying₂ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₂).freq] i.2)) *
            nearSelected (k • (n : Space3)) (k • (n' : Space3)) (M.selected (Metric.ball (q₁ + q₂) w) (Metric.ball 0 η)) (Φ m) i κ) →
          ∀ᶠ m in atTop, 2 * Real.sqrt 2 - δ < countCHSH (fun φ₁ φ₂ i j => countIn (bothIn (M.selected (Metric.ball (q₁ + q₂) w) (Metric.ball 0 η))) (b φ₁ φ₂ m ρ₁ (i, j)))
            α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) := by
  obtain ⟨ε₀, hε₀, k₀, hk₀, hmain⟩ := H.motion_two_gaussian_chsh_cheap h0 ha hδ
  refine ⟨k₀, hk₀, fun k hk M s₁ s₂ h₁ h₂ q₁ q₂ x₁ x₂ n₀ n n' w hw hq hn hn' hnn hwk => ?_⟩
  obtain ⟨D₀, hD₀, l₀, hl₀, h3⟩ := hmain k hk M h₁ h₂ q₁ q₂ x₁ x₂ n₀ n n' hw hq hn hn' hnn hwk
  have d0 : 0 ≤ M.ħ * ‖k • (n' : Space3) - k • (n : Space3)‖ * w / M.total := by have := M.ħ_pos; have := M.total_pos; positivity
  obtain ⟨V₀, hV₀, cheap⟩ := BraggLasers.exists_cheap_errors (F := 1) hε₀ zero_le_one d0
  refine ⟨D₀, hD₀, l₀, hl₀, fun {l} hl hlt => ⟨V₀, hV₀, fun u χ r₀ hr₀ T₁ T₂ hT => ?_⟩⟩
  obtain ⟨c, c'⟩ := cheap u
  obtain ⟨η₀, hη₀, h4⟩ := h3 hl hlt (.small u V₀) (by rwa [one_mul] at c) c' χ hr₀ T₁ T₂ hT
  exact ⟨η₀, hη₀, fun η hη => (h4 η hη).2⟩

end SixTail

end PhyslibColdAtoms.Scattering
