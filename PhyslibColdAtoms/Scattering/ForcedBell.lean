/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.PairForce
import PhyslibColdAtoms.Scattering.PathBounds

/-!
# `S > 2√2 - δ` with a force between the atoms at all times

## Overview

`PairForce` shows that a long flight with a force between the atoms ends as without it. So the counts come as close as we like to those without the force, and `S` with them.

## Key results

* `sum_abs_sq_sub_le` : how far the counts of two flights can be apart.
* `abs_corr_sub_le_of_counts` : how far their correlations then are.
* `LongTail.forced_square_chsh_all` : **`S > 2√2 - δ` with a force between the atoms**, during the pulses and on the way between them.

## Hypotheses

Those of `SquareBell` and `PairForce`.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate

/-! ## A. Counts of flights that end close to each other -/

section Counts

variable {S ι : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] [Fintype ι]

/-- **The counts of two flights that end close to each other.** -/
lemma sum_abs_sq_sub_le {D : Set S} (mD : MeasurableSet D) (x y : ι → Packet S) : ∑ j, |countIn D (x j) - countIn D (y j)| ≤ sizeOf₂ (x - y) * (sizeOf₂ (x - y) + 2 * sizeOf₂ y) := by
  classical
  obtain ⟨P, hP⟩ : ∃ P : Packet S →L[ℂ] Packet S, P = mult (D.indicator fun _ => (1 : ℂ)) := ⟨_, rfl⟩
  have eP : ∀ g, countIn D g = ‖P g‖ ^ 2 := fun g => by rw [hP, countIn_eq mD]
  have nP : ∀ g, ‖P g‖ ≤ ‖g‖ := fun g => by
    rw [hP]
    exact (norm_mult_le (measurable_const.indicator mD) (C := 1) (fun x => by by_cases h : x ∈ D <;> simp [h]) g).trans_eq (one_mul _)
  have one : ∀ j, |countIn D (x j) - countIn D (y j)| ≤ ‖(x - y) j‖ ^ 2 + 2 * (‖(x - y) j‖ * ‖y j‖) := fun j => by
    rw [eP, eP, sq_sub_sq, abs_mul]
    have a1 : |‖P (x j)‖ - ‖P (y j)‖| ≤ ‖(x - y) j‖ := (abs_norm_sub_norm_le _ _).trans (by rw [← map_sub]; exact nP _)
    have a2 : |‖P (x j)‖ + ‖P (y j)‖| ≤ ‖(x - y) j‖ + 2 * ‖y j‖ := by
      rw [abs_of_nonneg (by positivity)]
      have := norm_add_le ((x - y) j) (y j)
      rw [Pi.sub_apply, sub_add_cancel] at this
      rw [Pi.sub_apply]
      linarith [nP (x j), nP (y j)]
    calc _ ≤ (‖(x - y) j‖ + 2 * ‖y j‖) * ‖(x - y) j‖ := mul_le_mul a2 a1 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  refine (Finset.sum_le_sum fun j _ => one j).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← sizeOf₂_sq]
  have cs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j => ‖(x - y) j‖) fun j => ‖y j‖
  change _ ≤ sizeOf₂ (x - y) * sizeOf₂ y at cs
  linarith

end Counts

/-- **Counts that differ by a part `y` have correlations that differ by at most `2y`.** -/
lemma abs_corr_sub_le_of_counts {N N' : Fin 2 → Fin 2 → ℝ} {y : ℝ} (hN : ∀ i j, 0 ≤ N i j) (pos : 0 < total N') (h : ∑ i, ∑ j, |N i j - N' i j| ≤ y * total N') : |corr N / total N - corr N' / total N'| ≤ 2 * y := by
  have b1 : |corr N - corr N'| ≤ y * total N' := by
    refine le_trans ?_ h
    simp only [Fin.sum_univ_two, corr]
    rw [abs_le]
    constructor <;> linarith [le_abs_self (N 0 0 - N' 0 0), neg_abs_le (N 0 0 - N' 0 0), le_abs_self (N 0 1 - N' 0 1), neg_abs_le (N 0 1 - N' 0 1), le_abs_self (N 1 0 - N' 1 0), neg_abs_le (N 1 0 - N' 1 0), le_abs_self (N 1 1 - N' 1 1),
      neg_abs_le (N 1 1 - N' 1 1)]
  have b2 : |total N' - total N| ≤ y * total N' := by
    refine le_trans ?_ h
    simp only [Fin.sum_univ_two, total]
    rw [abs_le]
    constructor <;> linarith [le_abs_self (N 0 0 - N' 0 0), neg_abs_le (N 0 0 - N' 0 0), le_abs_self (N 0 1 - N' 0 1), neg_abs_le (N 0 1 - N' 0 1), le_abs_self (N 1 0 - N' 1 0), neg_abs_le (N 1 0 - N' 1 0), le_abs_self (N 1 1 - N' 1 1),
      neg_abs_le (N 1 1 - N' 1 1)]
  have s0 : 0 ≤ total N := by rw [total]; linarith [hN 0 0, hN 0 1, hN 1 0, hN 1 1]
  have b3 : |corr N / total N| ≤ 1 := by
    rw [abs_div, abs_of_nonneg s0]
    refine div_le_one_of_le₀ ?_ s0
    rw [corr, total, abs_le]; constructor <;> linarith [hN 0 0, hN 0 1, hN 1 0, hN 1 1]
  have e : corr N / total N - corr N' / total N' = (corr N - corr N') / total N' + corr N / total N * ((total N' - total N) / total N') := by
    rcases s0.eq_or_lt with z | z
    · have c0 : corr N = 0 := by
        rw [total] at z
        rw [corr]; linarith [hN 0 0, hN 0 1, hN 1 0, hN 1 1]
      rw [c0, ← z]; ring
    · have := pos.ne'
      have := z.ne'
      field_simp; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have c1 : |(corr N - corr N') / total N'| ≤ y := by rwa [abs_div, abs_of_pos pos, div_le_iff₀ pos]
  have c2 : |(total N' - total N) / total N'| ≤ y := by rwa [abs_div, abs_of_pos pos, div_le_iff₀ pos]
  rw [abs_mul]
  have := mul_le_mul b3 c2 (abs_nonneg _) zero_le_one
  linarith

variable {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂]

/-- The four outcomes among all pairs of states. -/
lemma sum_rung₂_le {g : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → ℝ} (h : ∀ j, 0 ≤ g j) : ∑ i, g (rung₂ i) ≤ ∑ j, g j := by
  classical
  rw [← Finset.sum_image (f := g) (s := Finset.univ) (g := fun i => rung₂ (ρ₁ := ρ₁) (ρ₂ := ρ₂) i) fun i _ i' _ h => rung₂_inj h]
  exact Finset.sum_le_univ_sum_of_nonneg h

/-- The pairs in other states, for two flights that end close to each other. -/
lemma otherPairs_le (x y : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)) : otherPairs x ≤ otherPairs y + 2 * (sizeOf₂ (x - y) * (sizeOf₂ (x - y) + 2 * sizeOf₂ y)) := by
  have a := sum_abs_sq_sub_le (D := univ) MeasurableSet.univ x y
  have eq : ∀ g : Packet (Both Space3 Space3), countIn univ g = ‖g‖ ^ 2 := fun g => by rw [countIn, setIntegral_univ, norm_sq_packet]
  simp only [eq] at a
  have b := (sum_rung₂_le (fun j => abs_nonneg (‖x j‖ ^ 2 - ‖y j‖ ^ 2))).trans a
  have c1 : sizeOf₂ x ^ 2 - sizeOf₂ y ^ 2 ≤ ∑ j, |‖x j‖ ^ 2 - ‖y j‖ ^ 2| := by
    rw [sizeOf₂_sq, sizeOf₂_sq, ← Finset.sum_sub_distrib]; exact Finset.sum_le_sum fun j _ => le_abs_self _
  have c2 : ∑ i, ‖y (rung₂ i)‖ ^ 2 - ∑ i, ‖x (rung₂ i)‖ ^ 2 ≤ ∑ i, |‖x (rung₂ i)‖ ^ 2 - ‖y (rung₂ i)‖ ^ 2| := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_le_sum fun j _ => by rw [abs_sub_comm]; exact le_abs_self _
  rw [otherPairs, otherPairs]
  linarith

/-! ## B. Flights through the lasers -/

section Flights

variable {A₁ A₂ : FlyingAtom} {C₁ C₂ : Type} {B₁ B₂ : ℝ} (k₁ : AtomLasers A₁ ρ₁ C₁ B₁) (k₂ : AtomLasers A₂ ρ₂ C₂ B₂)

/-- The flight of a pair through the lasers of its two atoms, with the force `F` between them at all times. -/
abbrev AtomLasers.ForcedFlight (F : PairForce (Fin 2 ⊕ ρ₁) (Fin 2 ⊕ ρ₂)) (c₁ : C₁) (c₂ : C₂) (t σ ρ₀ ρ' φ₁ φ₂ : ℝ) (a c b : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)) : Prop :=
  ForcedPulses F (k₁.mirror c₁) (k₁.split c₁ φ₁) (k₂.mirror c₂) (k₂.split c₂ φ₂) t (2 * t) σ ρ₀ ρ' a c b

variable {k₁ k₂}

/-- **A long flight through the lasers with the force ends as without it.** The start has the two states of each atom alone, and they settle to `f`. -/
theorem AtomLasers.tendsto_forced_flight (F : PairForce (Fin 2 ⊕ ρ₁) (Fin 2 ⊕ ρ₂)) {α₁ α₂ : ℝ} (a0 : 0 < α₁) (kin₁ : ∀ i, FlyingAtom.Kinetic₁ α₁ (k₁.energy i)) (kin₂ : ∀ i, FlyingAtom.Kinetic₁ α₂ (k₂.energy i)) {σ ρ₀ ρ' : ℝ}
    (hσ : 0 ≤ σ) (hρ : ρ₀ ≤ ρ') {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) {φ₁ φ₂ : ℝ} {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} {ψ : ℕ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)}
    (hψ : Tendsto (fun n => ‖ψ n - freeStart A₁ A₂ (t n) f‖) atTop (𝓝 0)) {c₁ : C₁} {c₂ : C₂} {a' b' a c b : ℕ → ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)}
    (plain : ∀ n, k₁.Flight k₂ c₁ c₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a' n) (b' n)) (forced : ∀ n, k₁.ForcedFlight k₂ F c₁ c₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a n) (c n) (b n)) (h' : ∀ n, a' n 0 = extend (ψ n)) (h : ∀ n, a n 0 = extend (ψ n)) :
    Tendsto (fun n => sizeOf₂ (b n ρ' - b' n ρ')) atTop (𝓝 0) := by
  obtain ⟨M, m₁, n₁⟩ := k₁.one c₁ φ₁
  obtain ⟨M', m₂, n₂⟩ := k₂.one c₂ φ₂
  have eM₁ := k₁.mirror_energy c₁
  have eM₂ := k₂.mirror_energy c₂
  exact tendsto_forced F m₁ n₁ m₂ n₂ ((k₁.split_energy c₁ φ₁).trans eM₁.symm) ((k₂.split_energy c₂ φ₂).trans eM₂.symm) (fun j => by
    simp only [pairLasers, eM₁, eM₂]; exact (kin₁ j.1).pair (kin₂ j.2)) a0 ht hσ hρ (extend f) plain (by
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hψ
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
      rw [Pi.sub_apply, h']
      rcases extend_cases (ψ n) j with ⟨i, rfl, e⟩ | ⟨hj, e⟩
      · refine le_trans (le_of_eq ?_) (norm_le_pi_norm _ i)
        rw [e, Pi.sub_apply, freeStart]
        have en : (pairLasers (k₁.mirror c₁) (k₂.mirror c₂)).energy (rung₂ i) = (pairMirror A₁ A₂).energy i := funext fun κ => by
          simp only [pairLasers, pairMirror, rung₂, eM₁, eM₂, k₁.energy_two, k₂.energy_two]; rfl
        rw [en]; rfl
      · rw [e]
        rcases extend_cases f j with ⟨i, hi, -⟩ | ⟨-, e'⟩
        · exact absurd hi (hj i)
        · rw [e', map_zero, sub_zero, norm_zero]; exact norm_nonneg _) forced (fun n => (h n).trans (h' n).symm)

/-- **After long flights the counts are those without the force**, up to any small part `ε` of the pairs, and no more pairs are in other states. -/
theorem AtomLasers.eventually_forced (F : PairForce (Fin 2 ⊕ ρ₁) (Fin 2 ⊕ ρ₂)) {α₁ α₂ : ℝ} (a0 : 0 < α₁) (kin₁ : ∀ i, FlyingAtom.Kinetic₁ α₁ (k₁.energy i)) (kin₂ : ∀ i, FlyingAtom.Kinetic₁ α₂ (k₂.energy i)) {σ ρ₀ ρ' : ℝ} (hσ : 0 ≤ σ)
    (hρ : ρ₀ ≤ ρ') {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) {φ₁ φ₂ : ℝ} {D : Set (Both Space3 Space3)} (mD : MeasurableSet D) {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} {ψ : ℕ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)}
    (hψ : Tendsto (fun n => ‖ψ n - freeStart A₁ A₂ (t n) f‖) atTop (𝓝 0)) {c₁ : C₁} {c₂ : C₂} {a' b' a c b : ℕ → ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)}
    (plain : ∀ n, k₁.Flight k₂ c₁ c₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a' n) (b' n)) (forced : ∀ n, k₁.ForcedFlight k₂ F c₁ c₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a n) (c n) (b n)) (h' : ∀ n, a' n 0 = extend (ψ n)) (h : ∀ n, a n 0 = extend (ψ n)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∑ i, |countIn D (b n ρ' (rung₂ i)) - countIn D (b' n ρ' (rung₂ i))| ≤ ε ∧ otherPairs (b n ρ') ≤ otherPairs (b' n ρ') + ε := by
  obtain ⟨M, m₁, n₁⟩ := k₁.one c₁ φ₁
  obtain ⟨M', m₂, n₂⟩ := k₂.one c₂ φ₂
  have near := AtomLasers.tendsto_forced_flight F a0 kin₁ kin₂ hσ hρ ht hψ plain forced h' h
  have size : ∀ n, sizeOf₂ (b' n ρ') = sizeOf₂ (ψ n) := fun n => by
    have := (plain n).size_eq m₁ n₁ m₂ n₂ hσ hρ
    rwa [h', sizeOf₂_extend] at this
  have s1 := tendsto_sizeOf₂ hψ fun n => sizeOf₂_freeStart (t n) f
  have lim : Tendsto (fun n => sizeOf₂ (b n ρ' - b' n ρ') * (sizeOf₂ (b n ρ' - b' n ρ') + 2 * sizeOf₂ (b' n ρ'))) atTop (𝓝 0) := by
    simp only [size]
    simpa using near.mul (near.add (s1.const_mul 2))
  filter_upwards [lim.eventually (gt_mem_nhds (half_pos hε))] with n hn
  refine ⟨(sum_rung₂_le (g := fun j => |countIn D (b n ρ' j) - countIn D (b' n ρ' j)|) fun j => abs_nonneg _).trans ((sum_abs_sq_sub_le mD _ _).trans (by linarith)), ?_⟩
  linarith [otherPairs_le (b n ρ') (b' n ρ')]

end Flights

/-! ## C. `S` with the force -/

namespace LongTail

variable {L : LongTail} {D R : ℝ} (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6) (M : TwoMasses)
  {F : Space3 → SquareIntegrable} (hF : Continuous F) (hF2 : Integrable fun P => ‖F P‖ ^ 2) {G : Space3 → Space3 → ℂ} (hG : IsFinal hR hD M F G)
include hF hF2 hG

/-- **`S` of a colliding pair with a force between its atoms at all times.** The lasers are near ideal, and the detectors may also count pairs in other states, `e`, in whatever way. When all flights of the two states alone end with almost
`S = 2√2` (`two`), the real lasers with the force give `S > 2√2 - δ`, if the lasers change the amplitudes by at most the part `z` and its square is at most `δ/72`. The force costs nothing in the limit of long flights. -/
theorem forced_square_chsh_all (B : BraggBeams) {C B₁ B₂ z : ℝ} (P₀ : Space3) {p p' : Space3} (hp : p ≠ p') {T₁ T₂ σ ρ₀ ρ' : ℝ} {C₁ C₂ : Type} {k₁ : AtomLasers (B.flying₁ M P₀ p p' T₁) ρ₁ C₁ B₁} {k₂ : AtomLasers (B.flying₂ M P₀ p p' T₂) ρ₂ C₂ B₂} (z0 : 0 ≤ z)
    (W : PairForce (Fin 2 ⊕ ρ₁) (Fin 2 ⊕ ρ₂)) {α₁ α₂ : ℝ} (a0 : 0 < α₁) (kin₁ : ∀ i, FlyingAtom.Kinetic₁ α₁ (k₁.energy i)) (kin₂ : ∀ i, FlyingAtom.Kinetic₁ α₂ (k₂.energy i))
    (hC : ∀ κ, (B.flying₁ M P₀ p p' T₁).mirrorBeam.strength κ ≤ C ∧ (B.flying₁ M P₀ p p' T₁).splitBeam.strength κ ≤ C ∧ (B.flying₂ M P₀ p p' T₂).mirrorBeam.strength κ ≤ C ∧
      (B.flying₂ M P₀ p p' T₂).splitBeam.strength κ ≤ C) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 5) (off : z ^ 2 ≤ δ / 72)
    (g₁ : B.lasers.mirror₁.duration ≤ σ) (g₂ : B.lasers.mirror₂.duration ≤ σ)
    (j₁ : ρ₀ ≤ B.lasers.mirror₁.duration + T₁) (j₂ : ρ₀ ≤ B.lasers.mirror₂.duration + T₂) (g₃ : B.lasers.mirror₁.duration + T₁ + B.lasers.split₁.duration ≤ ρ')
    (g₄ : B.lasers.mirror₂.duration + T₂ + B.lasers.split₂.duration ≤ ρ') {w η : ℝ} (N : k₁.Near k₂ (bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) σ ρ₀ ρ' z)
    (held : 0 < ∫ P in Metric.ball P₀ w, selWeight p p' (Metric.ball 0 η) (scatteringOperator hR hD (F P))) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    {Φ : ℕ → Space3 → Space3 → ℂ} (hΦ : ∀ n, IsWaveOfPair M (t n) (fun P => flight hR hD M.c_pos (t n) (F P)) (Φ n)) {a₀ a₁ b₀ b₁ : ℝ}
    (two : ∀ {a b : ℝ → ℝ → ℕ → ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)}, (∀ φ₁ φ₂ m, PairFlight (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) (t m) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ m) (b φ₁ φ₂ m)) →
      (∀ φ₁ φ₂ m i, a φ₁ φ₂ m 0 i =ᵐ[volume] fun κ => ph (t m * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) *
        nearSelected p p' (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) (Φ m) i κ) →
      ∀ᶠ m in atTop, 2 * √2 - δ / 7200 < countCHSH (fun φ₁ φ₂ i j => countIn (bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) (b φ₁ φ₂ m ρ' (i, j))) a₀ a₁ b₀ b₁)
    {c₁ : C₁} {c₂ : C₂} {a c b : ℝ → ℝ → ℕ → ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} (fly : ∀ φ₁ φ₂ m, k₁.ForcedFlight k₂ W c₁ c₂ (t m) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ m) (c φ₁ φ₂ m) (b φ₁ φ₂ m))
    (start : ∀ φ₁ φ₂ m i, a φ₁ φ₂ m 0 (rung₂ i) =ᵐ[volume] fun κ => ph (t m * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) *
      nearSelected p p' (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) (Φ m) i κ) (empty : ∀ φ₁ φ₂ m j, (∀ i, j ≠ rung₂ i) → a φ₁ φ₂ m 0 j = 0) :
    ∀ᶠ m in atTop, ∀ e : ℝ → ℝ → Fin 2 → Fin 2 → ℝ, (∀ φ₁ φ₂ i j, 0 ≤ e φ₁ φ₂ i j) → (∀ φ₁ φ₂, total (e φ₁ φ₂) ≤ otherPairs (b φ₁ φ₂ m ρ')) →
      2 * √2 - δ < countCHSH (fun φ₁ φ₂ i j => countIn (bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) (b φ₁ φ₂ m ρ' (rung₂ (i, j))) + e φ₁ φ₂ i j) a₀ a₁ b₀ b₁ := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) := ⟨_, rfl⟩
  have mE := measurableSet_selected M (measurableSet_ball (x := P₀) (ε := w)) (measurableSet_ball (x := (0 : Space3)) (ε := η))
  have mD : MeasurableSet Q := by rw [hQ]; exact measurableSet_bothIn mE
  have I : InTime (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) C σ ρ₀ ρ' := ⟨hp, fun h => hp (neg_injective h), hC, g₁, g₂, j₁, j₂, g₃, g₄⟩
  have hσ : 0 ≤ σ := (B.flying₁ M P₀ p p' T₁).mirror.duration_nonneg.trans I.mirror₁
  have hρ : ρ₀ ≤ ρ' := by linarith [(B.flying₁ M P₀ p p' T₁).split.duration_nonneg, I.before₁, I.after₁]
  -- the same without the force
  choose a' b' plain first using fun φ₁ φ₂ m => k₁.exists_flight k₂ c₁ c₂ (t m) hσ hρ φ₁ φ₂ (a φ₁ φ₂ m 0)
  have key := lasers_square_chsh_all hR hD M hF hF2 hG B P₀ hp z0 hC (δ := 5 / 6 * δ) (by positivity) (by linarith) (by linarith) g₁ g₂ j₁ j₂ g₃ g₄ N held ht hΦ (a₀ := a₀) (a₁ := a₁) (b₀ := b₀) (b₁ := b₁)
    (by rw [show 5 / 6 * δ / 6000 = δ / 7200 by ring]; exact two) plain (fun φ₁ φ₂ m i => by rw [first]; exact start φ₁ φ₂ m i) fun φ₁ φ₂ m j hj => by rw [first]; exact empty φ₁ φ₂ m j hj
  -- the start
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℕ → Fin 2 × Fin 2 → Packet (Both Space3 Space3), ψ = fun m i => a 0 0 m 0 (rung₂ i) := ⟨_, rfl⟩
  have begins : ∀ φ₁ φ₂ m, a φ₁ φ₂ m 0 = extend (ψ m) := fun φ₁ φ₂ m => funext fun j => by
    rcases extend_cases (ψ m) j with ⟨i, rfl, e⟩ | ⟨hj, e⟩
    · rw [e, hψ]; exact Lp.ext ((start φ₁ φ₂ m i).trans (start 0 0 m i).symm)
    · rw [e]; exact empty φ₁ φ₂ m j hj
  obtain ⟨f, hf, offD, f0⟩ := exists_final hR hD M hF2 hG P₀ p p' held mE
  have lim := tendsto_start hR hD M hF hF2 hG B P₀ p p' T₁ T₂ (fun _ => mE) ht hΦ (a₀ := ψ) (fun m i => by rw [hψ]; exact start 0 0 m i) hf
  rw [← hQ] at offD N
  have few := fun φ₁ φ₂ => AtomLasers.eventually_others_le N z0 I ht (φ₁ := φ₁) (φ₂ := φ₂) mD offD f0 (δ := 5 / 6 * δ) (by positivity) (by linarith) (by linarith) lim
  have near := fun φ₁ φ₂ => AtomLasers.eventually_forced W a0 kin₁ kin₂ hσ hρ ht mD lim (plain φ₁ φ₂) (fly φ₁ φ₂) (fun n => (first φ₁ φ₂ n).trans (begins φ₁ φ₂ n)) (begins φ₁ φ₂) (ε := δ / 576 * (9 / 10 * sizeOf₂ f ^ 2)) (by positivity)
  have both := fun φ₁ φ₂ => (few φ₁ φ₂).and (near φ₁ φ₂)
  filter_upwards [key, both a₀ b₀, both a₀ b₁, both a₁ b₀, both a₁ b₁] with m hm f1 f2 f3 f4 e e0 he
  rw [← hQ]
  obtain ⟨u, hu⟩ : ∃ u, u = 9 / 10 * sizeOf₂ f ^ 2 := ⟨_, rfl⟩
  have u0 : 0 < u := by rw [hu]; positivity
  rw [← hu] at f1 f2 f3 f4
  have tot : ∀ x : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3), ∑ i, countIn Q (x (rung₂ i)) = total fun i j => countIn Q (x (rung₂ (i, j))) := fun x => by
    rw [Fintype.sum_prod_type]; simp only [Fin.sum_univ_two, total]; ring
  have one : ∀ φ₁ φ₂, u ≤ ∑ i, countIn Q (b' φ₁ φ₂ m ρ' (rung₂ i)) → otherPairs (b' φ₁ φ₂ m ρ') ≤ 5 / 6 * δ / 48 * ∑ i, countIn Q (b' φ₁ φ₂ m ρ' (rung₂ i)) →
      ∑ i, |countIn Q (b φ₁ φ₂ m ρ' (rung₂ i)) - countIn Q (b' φ₁ φ₂ m ρ' (rung₂ i))| ≤ δ / 576 * u → otherPairs (b φ₁ φ₂ m ρ') ≤ otherPairs (b' φ₁ φ₂ m ρ') + δ / 576 * u →
      |corr (fun i j => countIn Q (b φ₁ φ₂ m ρ' (rung₂ (i, j))) + e φ₁ φ₂ i j) / total (fun i j => countIn Q (b φ₁ φ₂ m ρ' (rung₂ (i, j))) + e φ₁ φ₂ i j) -
        corr (fun i j => countIn Q (b' φ₁ φ₂ m ρ' (rung₂ (i, j)))) / total (fun i j => countIn Q (b' φ₁ φ₂ m ρ' (rung₂ (i, j))))| ≤ 2 * (δ / 48) := fun φ₁ φ₂ q1 q2 q3 q4 => by
    rw [tot] at q1 q2
    refine abs_corr_sub_le_of_counts (fun i j => add_nonneg (countIn_nonneg _ _) (e0 φ₁ φ₂ i j)) (u0.trans_le q1) ?_
    have s1 : ∑ i, ∑ j, |countIn Q (b φ₁ φ₂ m ρ' (rung₂ (i, j))) + e φ₁ φ₂ i j - countIn Q (b' φ₁ φ₂ m ρ' (rung₂ (i, j)))| ≤ ∑ i, ∑ j, |countIn Q (b φ₁ φ₂ m ρ' (rung₂ (i, j))) - countIn Q (b' φ₁ φ₂ m ρ' (rung₂ (i, j)))| + total (e φ₁ φ₂) := by
      have : total (e φ₁ φ₂) = ∑ i, ∑ j, e φ₁ φ₂ i j := by simp only [Fin.sum_univ_two, total]; ring
      rw [this, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [add_sub_right_comm]
      exact (abs_add_le _ _).trans (by rw [abs_of_nonneg (e0 φ₁ φ₂ i j)])
    rw [Fintype.sum_prod_type] at q3
    have q5 := mul_le_mul_of_nonneg_left q1 (show 0 ≤ δ / 576 by positivity)
    linarith [he φ₁ φ₂]
  rw [← hQ] at hm
  have hm' := hm (fun _ _ _ _ => 0) (fun _ _ _ _ => le_rfl) fun φ₁ φ₂ => by
    have : 0 ≤ otherPairs (b' φ₁ φ₂ m ρ') := by
      have := sum_rung₂_le (g := fun j => ‖b' φ₁ φ₂ m ρ' j‖ ^ 2) fun j => sq_nonneg _
      rw [otherPairs, sizeOf₂_sq]; linarith
    simpa [total] using this
  simp only [add_zero] at hm'
  have all : ∀ φ₁ φ₂, ((∀ {c₁ : C₁} {c₂ : C₂} {a b : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)}, k₁.Flight k₂ c₁ c₂ (t m) σ ρ₀ ρ' φ₁ φ₂ a b → a 0 = extend (ψ m) →
      u ≤ ∑ i, countIn Q (b ρ' (rung₂ i)) ∧ otherPairs (b ρ') ≤ 5 / 6 * δ / 48 * ∑ i, countIn Q (b ρ' (rung₂ i))) ∧
      ∑ i, |countIn Q (b φ₁ φ₂ m ρ' (rung₂ i)) - countIn Q (b' φ₁ φ₂ m ρ' (rung₂ i))| ≤ δ / 576 * u ∧ otherPairs (b φ₁ φ₂ m ρ') ≤ otherPairs (b' φ₁ φ₂ m ρ') + δ / 576 * u) → _ := fun φ₁ φ₂ h =>
    one φ₁ φ₂ (h.1 (plain φ₁ φ₂ m) ((first φ₁ φ₂ m).trans (begins φ₁ φ₂ m))).1 (h.1 (plain φ₁ φ₂ m) ((first φ₁ φ₂ m).trans (begins φ₁ φ₂ m))).2 h.2.1 h.2.2
  have close := abs_countCHSH_sub_le (x := δ / 48) (a₀ := a₀) (a₁ := a₁) (b₀ := b₀) (b₁ := b₁) (N := fun φ₁ φ₂ i j => countIn Q (b φ₁ φ₂ m ρ' (rung₂ (i, j))) + e φ₁ φ₂ i j) (N' := fun φ₁ φ₂ i j => countIn Q (b' φ₁ φ₂ m ρ' (rung₂ (i, j)))) (by
    rintro φ₁ (rfl | rfl) φ₂ (rfl | rfl)
    exacts [all _ _ f1, all _ _ f2, all _ _ f3, all _ _ f4])
  linarith [(abs_le.1 close).1]

end LongTail

end PhyslibColdAtoms.Scattering
