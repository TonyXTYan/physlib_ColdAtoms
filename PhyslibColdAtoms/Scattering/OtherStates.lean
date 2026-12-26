/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.SquareBell

/-!
# Pairs in other states that the detectors count as well

## Overview

A detector sees the momentum of an atom and not whether the atom has emitted a photon, is still excited or sits on another rung of the momentum ladder. Some of these atoms may have the momentum of a selected one. This file shows that `S`
stays near `2√2` whatever outcomes the detectors give to pairs in other states, because lasers that are near ideal leave only a few of them.

## Key results

* `otherPairs` : the pairs with an atom outside the two states of its pulse.
* `AtomLasers.eventually_others_le` : they are a part of the order `z²`.
* `LongTail.lasers_square_chsh_all` : **`S > 2√2 - δ` with these pairs counted in any way.**

## Hypotheses

Those of `SquareBell`.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate

/-! ## A. More counts -/

/-- **Further counts change a correlation by at most twice their share.** -/
lemma abs_corr_add_le {N e : Fin 2 → Fin 2 → ℝ} {y : ℝ} (hN : ∀ i j, 0 ≤ N i j) (he : ∀ i j, 0 ≤ e i j) (pos : 0 < total N) (h : total e ≤ y * total N) :
    |corr (fun i j => N i j + e i j) / total (fun i j => N i j + e i j) - corr N / total N| ≤ 2 * y := by
  obtain ⟨s, hs⟩ : ∃ s, s = total N := ⟨_, rfl⟩
  obtain ⟨s', hs'⟩ : ∃ s', s' = total e := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = corr N := ⟨_, rfl⟩
  obtain ⟨c', hc'⟩ : ∃ c', c' = corr e := ⟨_, rfl⟩
  have s0 : 0 ≤ s' := by rw [hs', total]; linarith [he 0 0, he 0 1, he 1 0, he 1 1]
  have a1 : |c| ≤ s := by rw [hc, hs, corr, total, abs_le]; constructor <;> linarith [hN 0 0, hN 0 1, hN 1 0, hN 1 1]
  have a2 : |c'| ≤ s' := by rw [hc', hs', corr, total, abs_le]; constructor <;> linarith [he 0 0, he 0 1, he 1 0, he 1 1]
  have e1 : corr (fun i j => N i j + e i j) = c + c' := by rw [hc, hc', corr, corr, corr]; ring
  have e2 : total (fun i j => N i j + e i j) = s + s' := by rw [hs, hs', total, total, total]; ring
  rw [← hs] at pos h
  rw [← hs'] at h
  rw [e1, e2, ← hs, ← hc, show (c + c') / (s + s') - c / s = (c' * s - c * s') / ((s + s') * s) by field_simp; ring, abs_div, abs_of_pos (show 0 < (s + s') * s by positivity), div_le_iff₀ (by positivity)]
  calc _ ≤ |c'| * s + |c| * s' := by
        refine (abs_sub _ _).trans (le_of_eq ?_)
        rw [abs_mul, abs_mul, abs_of_pos pos, abs_of_nonneg s0]
    _ ≤ s' * s + s * s' := by gcongr
    _ = 2 * s' * s := by ring
    _ ≤ 2 * (y * s) * s := by gcongr
    _ ≤ 2 * (y * s) * (s + s') := by
        have : 0 ≤ y * s := s0.trans h
        gcongr; linarith
    _ = _ := by ring

variable {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂]

/-- **The pairs with an atom in another state** than the two of its pulse, with any momenta. -/
noncomputable def otherPairs (x : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)) : ℝ := sizeOf₂ x ^ 2 - ∑ i, ‖x (rung₂ i)‖ ^ 2

/-! ## B. Few pairs are in other states -/

/-- **Lasers that are near ideal leave few pairs in other states.** -/
theorem AtomLasers.eventually_others_le {A₁ A₂ : FlyingAtom} {C₁ C₂ : Type} {B B₁ B₂ : ℝ} {k₁ : AtomLasers A₁ ρ₁ C₁ B₁} {k₂ : AtomLasers A₂ ρ₂ C₂ B₂} {D : Set (Both Space3 Space3)} {σ ρ₀ ρ' z : ℝ} (N : k₁.Near k₂ D σ ρ₀ ρ' z) (z0 : 0 ≤ z)
    (I : InTime A₁ A₂ B σ ρ₀ ρ') {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) {φ₁ φ₂ : ℝ} (mD : MeasurableSet D) {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (hf : ∀ i, ∀ᵐ κ, κ ∉ D → f i κ = 0) (f0 : 0 < sizeOf₂ f)
    {δ : ℝ} (δ0 : 0 < δ) (δ1 : δ ≤ 1 / 5) (off : z ^ 2 ≤ δ / 60) {ψ : ℕ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (hψ : Tendsto (fun n => ‖ψ n - freeStart A₁ A₂ (t n) f‖) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ {c₁ : C₁} {c₂ : C₂} {a b : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)}, k₁.Flight k₂ c₁ c₂ (t n) σ ρ₀ ρ' φ₁ φ₂ a b → a 0 = extend (ψ n) →
      9 / 10 * sizeOf₂ f ^ 2 ≤ ∑ i, countIn D (b ρ' (rung₂ i)) ∧ otherPairs (b ρ') ≤ δ / 48 * ∑ i, countIn D (b ρ' (rung₂ i)) := by
  have T0 : 0 ≤ σ := A₁.mirror.duration_nonneg.trans I.mirror₁
  have R0 : ρ₀ ≤ ρ' := by linarith [A₁.split.duration_nonneg, I.before₁, I.after₁]
  choose a₂ b₂ fly₂ first using fun m => exists_pairFlight A₁ A₂ I.beam (t m) T0 R0 φ₁ φ₂ (ψ m)
  obtain ⟨T, hT⟩ : ∃ T, T = sizeOf₂ f ^ 2 := ⟨_, rfl⟩
  have Tp : 0 < T := by rw [hT]; positivity
  have hZ : z < √(δ / 55) := by
    refine Real.lt_sqrt_of_sq_lt (off.trans_lt ?_)
    linarith
  have start : Tendsto (fun n => ‖a₂ n 0 - freeStart A₁ A₂ (t n) f‖) atTop (𝓝 0) := by simpa only [first] using hψ
  have k1 := AtomLasers.eventually_few_lost N z0 I ht mD hf f0 hZ fly₂ start
  have k2 := ((tendsto_sizeOf₂ hψ fun n => sizeOf₂_freeStart (t n) f).pow 2).eventually (gt_mem_nhds (show sizeOf₂ f ^ 2 < T * (1 + δ / 1000) by rw [← hT]; nlinarith))
  filter_upwards [k1, k2] with n h1 h2 c₁ c₂ a b hs h0
  obtain ⟨M₁, m₁, n₁⟩ := k₁.one c₁ φ₁
  obtain ⟨M₂, m₂, n₂⟩ := k₂.one c₂ φ₂
  have same := hs.size_eq m₁ n₁ m₂ n₂ T0 R0
  rw [h0, sizeOf₂_extend] at same
  obtain ⟨l1, l2⟩ := h1 hs (by rw [h0, first])
  rw [Real.sq_sqrt (by positivity), ← hT] at l1 l2
  have parts : ∑ i, countIn D (b ρ' (rung₂ i)) = ∑ i, ‖b ρ' (rung₂ i)‖ ^ 2 - ∑ i, countIn Dᶜ (b ρ' (rung₂ i)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [countIn, countIn, norm_sq_packet, ← integral_add_compl mD (integrable_norm_sq_packet _)]
    ring
  have low : T * (1 - 2 * (δ / 55)) ≤ ∑ i, countIn D (b ρ' (rung₂ i)) := by rw [parts]; linarith
  refine ⟨le_trans (by rw [← hT]; nlinarith) low, ?_⟩
  rw [otherPairs, same]
  have goal : T * (1 + δ / 1000) - T * (1 - δ / 55) ≤ δ / 48 * (T * (1 - 2 * (δ / 55))) := by
    have : 0 ≤ T * δ * (1 / 48 * (1 - 2 * (δ / 55)) - (1 / 1000 + 1 / 55)) := mul_nonneg (by positivity) (by linarith)
    linarith
  have := mul_le_mul_of_nonneg_left low (show 0 ≤ δ / 48 by positivity)
  linarith

/-! ## C. `S` with these pairs -/

namespace LongTail

variable {L : LongTail} {D R : ℝ} (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6) (M : TwoMasses)
  {F : Space3 → SquareIntegrable} (hF : Continuous F) (hF2 : Integrable fun P => ‖F P‖ ^ 2) {G : Space3 → Space3 → ℂ} (hG : IsFinal hR hD M F G)
include hF hF2 hG

/-- **`S` of a colliding pair with lasers that are near ideal, when the detectors also count pairs in other states.** `e` are the counts that these pairs add to the four outcomes, in whatever way. When all flights of the two states alone end
with almost `S = 2√2` (`two`), the real lasers give `S > 2√2 - δ`, if they change the amplitudes by at most the part `z` and its square is at most `δ/60`. -/
theorem lasers_square_chsh_all (B : BraggBeams) {C B₁ B₂ z : ℝ} (P₀ : Space3) {p p' : Space3} (hp : p ≠ p') {T₁ T₂ σ ρ₀ ρ' : ℝ} {C₁ C₂ : Type} {k₁ : AtomLasers (B.flying₁ M P₀ p p' T₁) ρ₁ C₁ B₁} {k₂ : AtomLasers (B.flying₂ M P₀ p p' T₂) ρ₂ C₂ B₂} (z0 : 0 ≤ z)
    (hC : ∀ κ, (B.flying₁ M P₀ p p' T₁).mirrorBeam.strength κ ≤ C ∧ (B.flying₁ M P₀ p p' T₁).splitBeam.strength κ ≤ C ∧ (B.flying₂ M P₀ p p' T₂).mirrorBeam.strength κ ≤ C ∧
      (B.flying₂ M P₀ p p' T₂).splitBeam.strength κ ≤ C) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 5) (off : z ^ 2 ≤ δ / 60)
    (g₁ : B.lasers.mirror₁.duration ≤ σ) (g₂ : B.lasers.mirror₂.duration ≤ σ)
    (j₁ : ρ₀ ≤ B.lasers.mirror₁.duration + T₁) (j₂ : ρ₀ ≤ B.lasers.mirror₂.duration + T₂) (g₃ : B.lasers.mirror₁.duration + T₁ + B.lasers.split₁.duration ≤ ρ')
    (g₄ : B.lasers.mirror₂.duration + T₂ + B.lasers.split₂.duration ≤ ρ') {w η : ℝ} (N : k₁.Near k₂ (bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) σ ρ₀ ρ' z)
    (held : 0 < ∫ P in Metric.ball P₀ w, selWeight p p' (Metric.ball 0 η) (scatteringOperator hR hD (F P))) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    {Φ : ℕ → Space3 → Space3 → ℂ} (hΦ : ∀ n, IsWaveOfPair M (t n) (fun P => flight hR hD M.c_pos (t n) (F P)) (Φ n)) {a₀ a₁ b₀ b₁ : ℝ}
    (two : ∀ {a b : ℝ → ℝ → ℕ → ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)}, (∀ φ₁ φ₂ m, PairFlight (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) (t m) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ m) (b φ₁ φ₂ m)) →
      (∀ φ₁ φ₂ m i, a φ₁ φ₂ m 0 i =ᵐ[volume] fun κ => ph (t m * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) *
        nearSelected p p' (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) (Φ m) i κ) →
      ∀ᶠ m in atTop, 2 * √2 - δ / 6000 < countCHSH (fun φ₁ φ₂ i j => countIn (bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) (b φ₁ φ₂ m ρ' (i, j))) a₀ a₁ b₀ b₁)
    {c₁ : C₁} {c₂ : C₂} {a b : ℝ → ℝ → ℕ → ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} (fly : ∀ φ₁ φ₂ m, k₁.Flight k₂ c₁ c₂ (t m) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ m) (b φ₁ φ₂ m))
    (start : ∀ φ₁ φ₂ m i, a φ₁ φ₂ m 0 (rung₂ i) =ᵐ[volume] fun κ => ph (t m * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) *
      nearSelected p p' (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) (Φ m) i κ) (empty : ∀ φ₁ φ₂ m j, (∀ i, j ≠ rung₂ i) → a φ₁ φ₂ m 0 j = 0) :
    ∀ᶠ m in atTop, ∀ e : ℝ → ℝ → Fin 2 → Fin 2 → ℝ, (∀ φ₁ φ₂ i j, 0 ≤ e φ₁ φ₂ i j) → (∀ φ₁ φ₂, total (e φ₁ φ₂) ≤ otherPairs (b φ₁ φ₂ m ρ')) →
      2 * √2 - δ < countCHSH (fun φ₁ φ₂ i j => countIn (bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) (b φ₁ φ₂ m ρ' (rung₂ (i, j))) + e φ₁ φ₂ i j) a₀ a₁ b₀ b₁ := by
  have mE := measurableSet_selected M (measurableSet_ball (x := P₀) (ε := w)) (measurableSet_ball (x := (0 : Space3)) (ε := η))
  have mD := measurableSet_bothIn mE
  have I : InTime (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) C σ ρ₀ ρ' := ⟨hp, fun h => hp (neg_injective h), hC, g₁, g₂, j₁, j₂, g₃, g₄⟩
  have key := lasers_square_chsh hR hD M hF hF2 hG B P₀ hp z0 hC (δ := 5 / 6 * δ) (by positivity) (by linarith) (by linarith) g₁ g₂ j₁ j₂ g₃ g₄ N held ht hΦ (a₀ := a₀) (a₁ := a₁) (b₀ := b₀) (b₁ := b₁)
    (by rw [show 5 / 6 * δ / 5000 = δ / 6000 by ring]; exact two) (Measure.dirac ()) (d₁ := fun _ _ _ => c₁) (d₂ := fun _ _ _ => c₂) (a := fun φ₁ φ₂ m _ => a φ₁ φ₂ m) (b := fun φ₁ φ₂ m _ => b φ₁ φ₂ m) (fun φ₁ φ₂ m _ => fly φ₁ φ₂ m)
    (fun φ₁ φ₂ m _ => start φ₁ φ₂ m) (fun φ₁ φ₂ m _ => empty φ₁ φ₂ m) fun _ _ _ _ _ => aestronglyMeasurable_const
  simp only [integral_const, probReal_univ, one_smul] at key
  -- the start
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℕ → Fin 2 × Fin 2 → Packet (Both Space3 Space3), ψ = fun m i => a 0 0 m 0 (rung₂ i) := ⟨_, rfl⟩
  have begins : ∀ φ₁ φ₂ m, a φ₁ φ₂ m 0 = extend (ψ m) := fun φ₁ φ₂ m => funext fun j => by
    rcases extend_cases (ψ m) j with ⟨i, rfl, e⟩ | ⟨hj, e⟩
    · rw [e, hψ]; exact Lp.ext ((start φ₁ φ₂ m i).trans (start 0 0 m i).symm)
    · rw [e]; exact empty φ₁ φ₂ m j hj
  obtain ⟨f, hf, offD, f0⟩ := exists_final hR hD M hF2 hG P₀ p p' held mE
  have lim := tendsto_start hR hD M hF hF2 hG B P₀ p p' T₁ T₂ (fun _ => mE) ht hΦ (a₀ := ψ) (fun m i => by rw [hψ]; exact start 0 0 m i) hf
  have few := fun φ₁ φ₂ => AtomLasers.eventually_others_le N z0 I ht (φ₁ := φ₁) (φ₂ := φ₂) mD offD f0 hδ hδ' off lim
  filter_upwards [key, few a₀ b₀, few a₀ b₁, few a₁ b₀, few a₁ b₁] with m hm f1 f2 f3 f4 e e0 he
  have tot : ∀ φ₁ φ₂, ∑ i, countIn (bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) (b φ₁ φ₂ m ρ' (rung₂ i)) =
      total fun i j => countIn (bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) (b φ₁ φ₂ m ρ' (rung₂ (i, j))) := fun φ₁ φ₂ => by
    rw [Fintype.sum_prod_type]; simp only [Fin.sum_univ_two, total]; ring
  have one : ∀ φ₁ φ₂, (∀ {c₁ : C₁} {c₂ : C₂} {a b : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)}, k₁.Flight k₂ c₁ c₂ (t m) σ ρ₀ ρ' φ₁ φ₂ a b → a 0 = extend (ψ m) →
      9 / 10 * sizeOf₂ f ^ 2 ≤ ∑ i, countIn (bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) (b ρ' (rung₂ i)) ∧
        otherPairs (b ρ') ≤ δ / 48 * ∑ i, countIn (bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) (b ρ' (rung₂ i))) →
      |corr (fun i j => countIn (bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) (b φ₁ φ₂ m ρ' (rung₂ (i, j))) + e φ₁ φ₂ i j) /
          total (fun i j => countIn (bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) (b φ₁ φ₂ m ρ' (rung₂ (i, j))) + e φ₁ φ₂ i j) -
        corr (fun i j => countIn (bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) (b φ₁ φ₂ m ρ' (rung₂ (i, j)))) /
          total (fun i j => countIn (bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) (b φ₁ φ₂ m ρ' (rung₂ (i, j))))| ≤ 2 * (δ / 48) := fun φ₁ φ₂ h => by
    obtain ⟨q1, q2⟩ := h (fly φ₁ φ₂ m) (begins φ₁ φ₂ m)
    rw [tot] at q1 q2
    exact abs_corr_add_le (fun _ _ => countIn_nonneg _ _) (e0 φ₁ φ₂) ((by positivity : 0 < 9 / 10 * sizeOf₂ f ^ 2).trans_le q1) ((he φ₁ φ₂).trans q2)
  have close := abs_countCHSH_sub_le (x := δ / 48) (a₀ := a₀) (a₁ := a₁) (b₀ := b₀) (b₁ := b₁) (N := fun φ₁ φ₂ i j => countIn (bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) (b φ₁ φ₂ m ρ' (rung₂ (i, j))) + e φ₁ φ₂ i j)
    (N' := fun φ₁ φ₂ i j => countIn (bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) (b φ₁ φ₂ m ρ' (rung₂ (i, j)))) (by
      rintro φ₁ (rfl | rfl) φ₂ (rfl | rfl)
      exacts [one _ _ f1, one _ _ f2, one _ _ f3, one _ _ f4])
  linarith [(abs_le.1 close).1]

end LongTail

end PhyslibColdAtoms.Scattering
