/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.SquareFlight

/-!
# `S` of real pulses over many trials

## Overview

In each trial the four correlations are scalar products of vectors at the start of the flight, two for each atom (`PairPulses.exists_outcome₁`). They are close to those of ideal pulses (`SquareFlight`), and near the
maximum `S` loses only the square of what they are off by (`SquareLoss`). This file puts the parts together.

## Key results

* `eventually_square` : **`S > 2√2 - δ` when the amplitudes are off by at most the part `Z` with `Z² ≤ δ/50`**, for `S` from the mean counts over all trials.

## Hypotheses

Those of `SquareFlight`, and counts that have a mean.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate

variable {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂]

/-- The outcome of an atom on its ladder: `1` and `-1` for its two states, and `0` for the other rungs. -/
def outcome {ρ : Type} : Fin 2 ⊕ ρ → ℂ := Sum.elim (fun i => (sign i : ℂ)) 0

lemma norm_outcome_le {ρ : Type} (j : Fin 2 ⊕ ρ) : ‖outcome j‖ ≤ 1 := by
  rcases j with i | q
  · fin_cases i <;> simp [outcome, sign]
  · simp [outcome]

section Trial

omit [DecidableEq ρ₁] [DecidableEq ρ₂]

variable (b : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3))

/-- The scalar product of the two outcomes is their correlation. -/
lemma inner_outcomes : ⟪asVector fun j => outcome j.1 • b j, asVector fun j => outcome j.2 • b j⟫_ℝ = ∑ i : Fin 2 × Fin 2, sign i.1 * sign i.2 * ‖b (rung₂ i)‖ ^ 2 := by
  have e : ∀ j, ⟪outcome j.1 • b j, outcome j.2 • b j⟫_ℂ = conj (outcome j.1) * outcome j.2 * ((‖b j‖ ^ 2 : ℝ) : ℂ) := fun j => by
    have h : ⟪b j, b j⟫_ℂ = ((‖b j‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [inner_smul_left, inner_smul_right, h]; ring
  rw [inner_asVector_eq, Complex.re_sum]
  simp only [e, Fintype.sum_prod_type, Fintype.sum_sum_type]
  simp [outcome, rung₂, ← Complex.ofReal_mul, -Complex.ofReal_pow]

lemma sum_two_le_first : ∑ i : Fin 2 × Fin 2, ‖b (rung₂ i)‖ ^ 2 ≤ sizeOf₂ (fun j => outcome j.1 • b j) ^ 2 := by
  have k := pow_le_pow_left₀ (sizeOf₂_nonneg _) (sizeOf₂_two_le fun j => outcome j.1 • b j) 2
  rw [sizeOf₂_sq] at k
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) k
  obtain ⟨i, j⟩ := i
  fin_cases i <;> simp [rung₂, outcome, sign]

lemma sum_two_le_second : ∑ i : Fin 2 × Fin 2, ‖b (rung₂ i)‖ ^ 2 ≤ sizeOf₂ (fun j => outcome j.2 • b j) ^ 2 := by
  have k := pow_le_pow_left₀ (sizeOf₂_nonneg _) (sizeOf₂_two_le fun j => outcome j.2 • b j) 2
  rw [sizeOf₂_sq] at k
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) k
  obtain ⟨i, j⟩ := i
  fin_cases j <;> simp [rung₂, outcome, sign]

lemma countIn_compl {D : Set (Both Space3 Space3)} (mD : MeasurableSet D) (g : Packet (Both Space3 Space3)) : countIn D g + countIn Dᶜ g = ‖g‖ ^ 2 := by
  rw [countIn, countIn, integral_add_compl mD (integrable_norm_sq_packet g), norm_sq_packet]

/-- The correlation of the counts in `D` is almost the scalar product. -/
lemma abs_corr_sub_inner_le {D : Set (Both Space3 Space3)} (mD : MeasurableSet D) :
    |corr (fun i j => countIn D (b (rung₂ (i, j)))) - ⟪asVector fun j => outcome j.1 • b j, asVector fun j => outcome j.2 • b j⟫_ℝ| ≤ ∑ i, countIn Dᶜ (b (rung₂ i)) := by
  have n := fun i => countIn_nonneg Dᶜ (b (rung₂ i))
  have n1 := n (0, 0); have n2 := n (0, 1); have n3 := n (1, 0); have n4 := n (1, 1)
  rw [inner_outcomes]
  simp only [← countIn_compl mD, Fintype.sum_prod_type, Fin.sum_univ_two, corr, sign]
  simp only [ite_true, one_ne_zero, ite_false, Fin.isValue]
  rw [abs_le]; constructor <;> linarith

lemma sum_counts_le {D : Set (Both Space3 Space3)} (mD : MeasurableSet D) : countIn D (b (rung₂ (0, 0))) + countIn D (b (rung₂ (0, 1))) + countIn D (b (rung₂ (1, 0))) + countIn D (b (rung₂ (1, 1))) ≤
    sizeOf₂ b ^ 2 := by
  have k := pow_le_pow_left₀ (sizeOf₂_nonneg _) (sizeOf₂_two_le b) 2
  have n := fun i => countIn_nonneg Dᶜ (b (rung₂ i))
  have n1 := n (0, 0); have n2 := n (0, 1); have n3 := n (1, 0); have n4 := n (1, 1)
  rw [sizeOf₂_sq] at k
  simp only [← countIn_compl mD, Fintype.sum_prod_type, Fin.sum_univ_two] at k
  linarith

end Trial

section Main

variable {A₁ A₂ : FlyingAtom} {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {B X K Y : ℝ} {σ ρ₀ ρ' : ℝ} {D : Set (Both Space3 Space3)}

/-- **The vectors of one trial.** `u` stands for the outcome of the first atom and depends only on its own laser phase, and `v` stands for that of the second atom. -/
theorem exists_trial_vectors (Q : Sequence A₁ A₂ r₁ r₂ B X K Y σ ρ₀ ρ' D) {t : ℝ} {d₁ d₂ : ℝ → Drift} (hd : ∀ φ₁ φ₂, ((d₁ φ₁).both (d₂ φ₂)).Within A₁ A₂ Y)
    (x : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)) {a b : ℝ → ℝ → ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)}
    (fly : ∀ φ₁ φ₂, SweptFlight A₁ A₂ r₁ r₂ ((d₁ φ₁).both (d₂ φ₂)) t σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂) (b φ₁ φ₂)) (start : ∀ φ₁ φ₂, a φ₁ φ₂ 0 = x) :
    ∃ u v : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3), ∀ φ₁ φ₂,
      (∃ a' b', SweptFlight A₁ A₂ r₁ r₂ ((d₁ φ₁).both (d₂ φ₂)) t σ ρ₀ ρ' φ₁ φ₂ a' b' ∧ a' 0 = u φ₁ ∧ ∀ j, b' ρ' j = outcome j.1 • b φ₁ φ₂ ρ' j) ∧
      (∃ a' b', SweptFlight A₁ A₂ r₁ r₂ ((d₁ φ₁).both (d₂ φ₂)) t σ ρ₀ ρ' φ₁ φ₂ a' b' ∧ a' 0 = v φ₂ ∧ ∀ j, b' ρ' j = outcome j.2 • b φ₁ φ₂ ρ' j) := by
  have T0 : 0 ≤ σ := A₁.mirror.duration_nonneg.trans Q.time.mirror₁
  have R0 : ρ₀ ≤ ρ' := by linarith [A₁.split.duration_nonneg, Q.time.before₁, Q.time.after₁]
  have c₁ := fun φ => (hd φ 0).cont
  have c₂ := fun φ => (hd 0 φ).cont
  have o₁ := fun φ => swept_oneAtom Q.first φ (c₁ φ).1 (c₁ φ).2.2.1
  have o₂ := fun φ => swept_oneAtom Q.second φ (c₂ φ).2.1 (c₂ φ).2.2.2
  choose M₁ m₁ n₁ using o₁
  choose M₂ m₂ n₂ using o₂
  choose u hu using fun φ => PairPulses.exists_outcome₁ (m₁ φ) (n₁ φ) rfl (E := A₂.rungEnergy r₂) (A₂.continuous_rungEnergy r₂) (t := t) (t' := 2 * t) T0 R0 outcome x
  choose v hv using fun φ => PairPulses.exists_outcome₂ (m₂ φ) (n₂ φ) rfl (E := A₁.rungEnergy r₁) (A₁.continuous_rungEnergy r₁) (t := t) (t' := 2 * t) T0 R0 outcome x
  refine ⟨u, v, fun φ₁ φ₂ => ⟨?_, ?_⟩⟩
  · obtain ⟨a', b', h, h0⟩ := exists_sweptFlight Q.first Q.second (hd φ₁ φ₂) t T0 R0 φ₁ φ₂ (u φ₁)
    exact ⟨a', b', h, h0, hu φ₁ (m₂ φ₂) (n₂ φ₂) rfl rfl (fly φ₁ φ₂).pulses h.pulses (start φ₁ φ₂) h0⟩
  · obtain ⟨a', b', h, h0⟩ := exists_sweptFlight Q.first Q.second (hd φ₁ φ₂) t T0 R0 φ₁ φ₂ (v φ₂)
    exact ⟨a', b', h, h0, hv φ₂ (m₁ φ₁) (n₁ φ₁) rfl rfl (fly φ₁ φ₂).pulses h.pulses (start φ₁ φ₂) h0⟩

/-- A start that ends as the pair with the numbers `c` for its outcomes is near the start `q`, up to `E`, for any wander of the laser phases. -/
def NearStart (A₁ A₂ : FlyingAtom) (r₁ : ρ₁ → ℤ) (r₂ : ρ₂ → ℤ) (Y t σ ρ₀ ρ' φ₁ φ₂ : ℝ) (c : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → ℂ) (x q : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) (E : ℝ) : Prop :=
  ∀ (d₁ d₂ : Drift) (a b a' b' : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)), (d₁.both d₂).Within A₁ A₂ Y → SweptFlight A₁ A₂ r₁ r₂ (d₁.both d₂) t σ ρ₀ ρ' φ₁ φ₂ a b →
    SweptFlight A₁ A₂ r₁ r₂ (d₁.both d₂) t σ ρ₀ ρ' φ₁ φ₂ a' b' → a 0 = extend x → (∀ j, b' ρ' j = c j • b ρ' j) → ‖asVector (a' 0) - startVector A₁ A₂ ρ₁ ρ₂ t q‖ ≤ E

/-- Most pairs stay in the two states and keep the selected momenta, up to `E`. -/
def FewLost (A₁ A₂ : FlyingAtom) (r₁ : ρ₁ → ℤ) (r₂ : ρ₂ → ℤ) (Y t σ ρ₀ ρ' φ₁ φ₂ : ℝ) (D : Set (Both Space3 Space3)) (x : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) (T E : ℝ) : Prop :=
  ∀ (d₁ d₂ : Drift) (a b : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)), (d₁.both d₂).Within A₁ A₂ Y → SweptFlight A₁ A₂ r₁ r₂ (d₁.both d₂) t σ ρ₀ ρ' φ₁ φ₂ a b →
    a 0 = extend x → T - ∑ i, ‖b ρ' (rung₂ i)‖ ^ 2 ≤ E ∧ ∑ i, countIn Dᶜ (b ρ' (rung₂ i)) ≤ E

section OneTrial

variable {t : ℝ} {d₁ d₂ : ℝ → Drift} {x : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} {a b : ℝ → ℝ → ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)}
  {u v : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)}

/-- What the two vectors of a trial have to do with the pair after its pulses. -/
theorem trial_sizes (Q : Sequence A₁ A₂ r₁ r₂ B X K Y σ ρ₀ ρ' D) (hd : ∀ φ₁ φ₂, ((d₁ φ₁).both (d₂ φ₂)).Within A₁ A₂ Y)
    (fly : ∀ φ₁ φ₂, SweptFlight A₁ A₂ r₁ r₂ ((d₁ φ₁).both (d₂ φ₂)) t σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂) (b φ₁ φ₂)) (begins : ∀ φ₁ φ₂, a φ₁ φ₂ 0 = extend x)
    (huv : ∀ φ₁ φ₂, (∃ a' b', SweptFlight A₁ A₂ r₁ r₂ ((d₁ φ₁).both (d₂ φ₂)) t σ ρ₀ ρ' φ₁ φ₂ a' b' ∧ a' 0 = u φ₁ ∧ ∀ j, b' ρ' j = outcome j.1 • b φ₁ φ₂ ρ' j) ∧
      (∃ a' b', SweptFlight A₁ A₂ r₁ r₂ ((d₁ φ₁).both (d₂ φ₂)) t σ ρ₀ ρ' φ₁ φ₂ a' b' ∧ a' 0 = v φ₂ ∧ ∀ j, b' ρ' j = outcome j.2 • b φ₁ φ₂ ρ' j)) (φ₁ φ₂ : ℝ) :
    (sizeOf₂ (b φ₁ φ₂ ρ') = sizeOf₂ x ∧ sizeOf₂ (u φ₁) = sizeOf₂ fun j => outcome j.1 • b φ₁ φ₂ ρ' j) ∧ (sizeOf₂ (v φ₂) = sizeOf₂ fun j => outcome j.2 • b φ₁ φ₂ ρ' j) ∧
      ⟪asVector (u φ₁), asVector (v φ₂)⟫_ℝ = ⟪asVector fun j => outcome j.1 • b φ₁ φ₂ ρ' j, asVector fun j => outcome j.2 • b φ₁ φ₂ ρ' j⟫_ℝ := by
  have T0 : 0 ≤ σ := A₁.mirror.duration_nonneg.trans Q.time.mirror₁
  have R0 : ρ₀ ≤ ρ' := by linarith [A₁.split.duration_nonneg, Q.time.before₁, Q.time.after₁]
  have cont := (hd φ₁ φ₂).cont
  obtain ⟨_, m₁, n₁⟩ := swept_oneAtom Q.first φ₁ cont.1 cont.2.2.1
  obtain ⟨_, m₂, n₂⟩ := swept_oneAtom Q.second φ₂ cont.2.1 cont.2.2.2
  obtain ⟨⟨a', b', h, h0, e⟩, a'', b'', h', h0', e'⟩ := huv φ₁ φ₂
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [(fly φ₁ φ₂).pulses.size_eq m₁ n₁ m₂ n₂ T0 R0, begins, sizeOf₂_extend]
  · rw [← h0, ← h.pulses.size_eq m₁ n₁ m₂ n₂ T0 R0, funext e]
  · rw [← h0', ← h'.pulses.size_eq m₁ n₁ m₂ n₂ T0 R0, funext e']
  · rw [← h0, ← h0', ← h.pulses.inner_eq m₁ n₁ m₂ n₂ T0 R0 h'.pulses, funext e, funext e']

/-- **`S` of the vectors of one trial.** -/
theorem trial_best (Q : Sequence A₁ A₂ r₁ r₂ B X K Y σ ρ₀ ρ' D) (hd : ∀ φ₁ φ₂, ((d₁ φ₁).both (d₂ φ₂)).Within A₁ A₂ Y)
    (fly : ∀ φ₁ φ₂, SweptFlight A₁ A₂ r₁ r₂ ((d₁ φ₁).both (d₂ φ₂)) t σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂) (b φ₁ φ₂)) (begins : ∀ φ₁ φ₂, a φ₁ φ₂ 0 = extend x)
    (huv : ∀ φ₁ φ₂, (∃ a' b', SweptFlight A₁ A₂ r₁ r₂ ((d₁ φ₁).both (d₂ φ₂)) t σ ρ₀ ρ' φ₁ φ₂ a' b' ∧ a' 0 = u φ₁ ∧ ∀ j, b' ρ' j = outcome j.1 • b φ₁ φ₂ ρ' j) ∧
      (∃ a' b', SweptFlight A₁ A₂ r₁ r₂ ((d₁ φ₁).both (d₂ φ₂)) t σ ρ₀ ρ' φ₁ φ₂ a' b' ∧ a' 0 = v φ₂ ∧ ∀ j, b' ρ' j = outcome j.2 • b φ₁ φ₂ ρ' j))
    {T Z δ : ℝ} (f0 : 0 < T) (Z0 : 0 ≤ Z) (ZZ : Z ^ 2 = δ / 48) {q r : ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)} {a₀ a₁ b₀ b₁ : ℝ}
    (best : (2 * √2 - δ / 5000) * T ^ 2 ≤ vectorCHSH (asVector (q a₀)) (asVector (q a₁)) (asVector (r b₀)) (asVector (r b₁)))
    (nq : ∀ φ, sizeOf₂ (q φ) ^ 2 ≤ T ^ 2) (nr : ∀ φ, sizeOf₂ (r φ) ^ 2 ≤ T ^ 2)
    (f1 : FewLost A₁ A₂ r₁ r₂ Y t σ ρ₀ ρ' a₀ b₀ D x (T ^ 2) (Z ^ 2 * T ^ 2)) (f2 : FewLost A₁ A₂ r₁ r₂ Y t σ ρ₀ ρ' a₀ b₁ D x (T ^ 2) (Z ^ 2 * T ^ 2))
    (f3 : FewLost A₁ A₂ r₁ r₂ Y t σ ρ₀ ρ' a₁ b₀ D x (T ^ 2) (Z ^ 2 * T ^ 2))
    (u1 : NearStart A₁ A₂ r₁ r₂ Y t σ ρ₀ ρ' a₀ b₀ (fun j => outcome j.1) x (q a₀) (√(T ^ 2 - sizeOf₂ (q a₀) ^ 2) + 2 * Z * T))
    (u2 : NearStart A₁ A₂ r₁ r₂ Y t σ ρ₀ ρ' a₁ b₀ (fun j => outcome j.1) x (q a₁) (√(T ^ 2 - sizeOf₂ (q a₁) ^ 2) + 2 * Z * T))
    (v1 : NearStart A₁ A₂ r₁ r₂ Y t σ ρ₀ ρ' a₀ b₀ (fun j => outcome j.2) x (r b₀) (√(T ^ 2 - sizeOf₂ (r b₀) ^ 2) + 2 * Z * T))
    (v2 : NearStart A₁ A₂ r₁ r₂ Y t σ ρ₀ ρ' a₀ b₁ (fun j => outcome j.2) x (r b₁) (√(T ^ 2 - sizeOf₂ (r b₁) ^ 2) + 2 * Z * T)) :
    (2 * √2 - 7 / 8 * δ) * T ^ 2 ≤ vectorCHSH (asVector (u a₀)) (asVector (u a₁)) (asVector (v b₀)) (asVector (v b₁)) := by
  have near₁ : ∀ φ, NearStart A₁ A₂ r₁ r₂ Y t σ ρ₀ ρ' φ b₀ (fun j => outcome j.1) x (q φ) (√(T ^ 2 - sizeOf₂ (q φ) ^ 2) + 2 * Z * T) →
      ‖asVector (u φ) - startVector A₁ A₂ ρ₁ ρ₂ t (q φ)‖ ≤ √(T ^ 2 - ‖startVector A₁ A₂ ρ₁ ρ₂ t (q φ)‖ ^ 2) + 2 * Z * √(T ^ 2) := fun φ h => by
    obtain ⟨a', b', k, k0, e⟩ := (huv φ b₀).1
    rw [← k0, norm_startVector, Real.sqrt_sq f0.le]
    exact h _ _ _ _ _ _ (hd φ b₀) (fly φ b₀) k (begins _ _) e
  have near₂ : ∀ φ, NearStart A₁ A₂ r₁ r₂ Y t σ ρ₀ ρ' a₀ φ (fun j => outcome j.2) x (r φ) (√(T ^ 2 - sizeOf₂ (r φ) ^ 2) + 2 * Z * T) →
      ‖asVector (v φ) - startVector A₁ A₂ ρ₁ ρ₂ t (r φ)‖ ≤ √(T ^ 2 - ‖startVector A₁ A₂ ρ₁ ρ₂ t (r φ)‖ ^ 2) + 2 * Z * √(T ^ 2) := fun φ h => by
    obtain ⟨a', b', k, k0, e⟩ := (huv a₀ φ).2
    rw [← k0, norm_startVector, Real.sqrt_sq f0.le]
    exact h _ _ _ _ _ _ (hd a₀ φ) (fly a₀ φ) k (begins _ _) e
  have sizes := trial_sizes Q hd fly begins huv
  have l₁ : ∀ φ₁ φ₂, FewLost A₁ A₂ r₁ r₂ Y t σ ρ₀ ρ' φ₁ φ₂ D x (T ^ 2) (Z ^ 2 * T ^ 2) → T ^ 2 - ‖asVector (u φ₁)‖ ^ 2 ≤ Z ^ 2 * T ^ 2 := fun φ₁ φ₂ h => by
    have h' := (h _ _ _ _ (hd φ₁ φ₂) (fly φ₁ φ₂) (begins _ _)).1
    have := sum_two_le_first (b φ₁ φ₂ ρ')
    rw [norm_asVector, (sizes φ₁ φ₂).1.2]; linarith
  have l₂ : ∀ φ₁ φ₂, FewLost A₁ A₂ r₁ r₂ Y t σ ρ₀ ρ' φ₁ φ₂ D x (T ^ 2) (Z ^ 2 * T ^ 2) → T ^ 2 - ‖asVector (v φ₂)‖ ^ 2 ≤ Z ^ 2 * T ^ 2 := fun φ₁ φ₂ h => by
    have h' := (h _ _ _ _ (hd φ₁ φ₂) (fly φ₁ φ₂) (begins _ _)).1
    have := sum_two_le_second (b φ₁ φ₂ ρ')
    rw [norm_asVector, (sizes φ₁ φ₂).2.1]; linarith
  refine vectorCHSH_loss_le (Z := Z) (η := δ / 5000) (sq_nonneg T) Z0 ZZ.le le_rfl (g₀ := startVector A₁ A₂ ρ₁ ρ₂ t (q a₀)) (g₁ := startVector A₁ A₂ ρ₁ ρ₂ t (q a₁))
    (h₀ := startVector A₁ A₂ ρ₁ ρ₂ t (r b₀)) (h₁ := startVector A₁ A₂ ρ₁ ρ₂ t (r b₁)) (by simpa only [vectorCHSH, inner_startVector] using best)
    (by rw [norm_startVector]; exact nq _) (by rw [norm_startVector]; exact nq _) (by rw [norm_startVector]; exact nr _) (by rw [norm_startVector]; exact nr _)
    (near₁ a₀ u1) (near₁ a₁ u2) (near₂ b₀ v1) (near₂ b₁ v2) (l₁ a₀ b₀ f1) (l₁ a₁ b₀ f3) (l₂ a₀ b₀ f1) (l₂ a₀ b₁ f2)

end OneTrial

/-- **Pulse errors cost `S` only their square.** `f` is the pair long after the collision, with momenta in `D`, and ideal pulses give it almost `S = 2√2`. The real pulses reach any number of other rungs, and the laser
phases wander, for each atom in a way of its own that may differ from trial to trial (`ω`). The amplitudes are off by at most the part `offBy B X K Y` of the whole. When the square of this part is at most `δ/50`, long
enough flights have `S > 2√2 - δ`. -/
theorem eventually_square (Q : Sequence A₁ A₂ r₁ r₂ B X K Y σ ρ₀ ρ' D) (mD : MeasurableSet D) {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (hf : ∀ i, ∀ᵐ κ, κ ∉ D → f i κ = 0) (f0 : 0 < sizeOf₂ f)
    {δ : ℝ} (δ0 : 0 < δ) (δ1 : δ ≤ 1 / 5) (off : offBy B X K Y ^ 2 ≤ δ / 50) {a₀ a₁ b₀ b₁ : ℝ}
    (best : 2 * √2 - δ / 5000 ≤ countCHSH (fun φ₁ φ₂ i j => ∫ κ, modelCount A₁ A₂ φ₁ φ₂ (fun n => f n) 0 i j κ) a₀ a₁ b₀ b₁) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    {ψ : ℕ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (hψ : Tendsto (fun n => ‖ψ n - freeStart A₁ A₂ (t n) f‖) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] {d₁ d₂ : ℝ → Ω → Drift}, (∀ φ₁ φ₂ ω, ((d₁ φ₁ ω).both (d₂ φ₂ ω)).Within A₁ A₂ Y) →
      ∀ {a b : ℝ → ℝ → Ω → ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)},
      (∀ φ₁ φ₂ ω, SweptFlight A₁ A₂ r₁ r₂ ((d₁ φ₁ ω).both (d₂ φ₂ ω)) (t n) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ ω) (b φ₁ φ₂ ω)) → (∀ φ₁ φ₂ ω, a φ₁ φ₂ ω 0 = extend (ψ n)) →
      (∀ φ₁ φ₂ i j, AEStronglyMeasurable (fun ω => countIn D (b φ₁ φ₂ ω ρ' (rung₂ (i, j)))) ν) →
      2 * √2 - δ < countCHSH (fun φ₁ φ₂ i j => ∫ ω, countIn D (b φ₁ φ₂ ω ρ' (rung₂ (i, j))) ∂ν) a₀ a₁ b₀ b₁ := by
  have T0 : 0 ≤ σ := A₁.mirror.duration_nonneg.trans Q.time.mirror₁
  have R0 : ρ₀ ≤ ρ' := by linarith [A₁.split.duration_nonneg, Q.time.before₁, Q.time.after₁]
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = √(δ / 48) := ⟨_, rfl⟩
  have Z0 : 0 ≤ Z := by rw [hZ]; exact Real.sqrt_nonneg _
  have ZZ : Z ^ 2 = δ / 48 := by rw [hZ]; exact Real.sq_sqrt (by linarith)
  have oZ : offBy B X K Y < Z := by rw [hZ]; exact Real.lt_sqrt_of_sq_lt (by linarith)
  -- the vectors of ideal pulses
  obtain ⟨q, hq⟩ : ∃ q : ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3), q = fun φ => matFirst (A₁.readout φ sign) f := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3), r = fun φ => matSecond (A₂.readout φ sign) f := ⟨_, rfl⟩
  have qD : ∀ φ i, ∀ᵐ κ, κ ∉ D → q φ i κ = 0 := fun φ i => by rw [hq]; exact matFirst_off (A₁.tame_readout φ sign) hf i
  have rD : ∀ φ i, ∀ᵐ κ, κ ∉ D → r φ i κ = 0 := fun φ i => by rw [hr]; exact matSecond_off (A₂.tame_readout φ sign) hf i
  have fT : 0 < sizeOf₂ f ^ 2 := by positivity
  have best' : (2 * √2 - δ / 5000) * sizeOf₂ f ^ 2 ≤ vectorCHSH (asVector (q a₀)) (asVector (q a₁)) (asVector (r b₀)) (asVector (r b₁)) := by
    rw [model_chsh_eq, le_div_iff₀ fT] at best
    rw [hq, hr]; exact best
  -- flights of the two states
  choose a₂ b₂ g g0 using fun φ₁ φ₂ n => exists_pairFlight A₁ A₂ Q.time.beam (t n) T0 R0 φ₁ φ₂ (ψ n)
  choose a₃ b₃ g' g0' using fun φ₁ φ₂ n => exists_pairFlight A₁ A₂ Q.time.beam (t n) T0 R0 φ₁ φ₂ (freeStart A₁ A₂ (t n) (q φ₁))
  choose a₄ b₄ g'' g0'' using fun φ₁ φ₂ n => exists_pairFlight A₁ A₂ Q.time.beam (t n) T0 R0 φ₁ φ₂ (freeStart A₁ A₂ (t n) (r φ₂))
  have start : ∀ φ₁ φ₂, Tendsto (fun n => ‖a₂ φ₁ φ₂ n 0 - freeStart A₁ A₂ (t n) f‖) atTop (𝓝 0) := fun φ₁ φ₂ => by simpa only [g0] using hψ
  have few : ∀ φ₁ φ₂, ∀ᶠ n in atTop, FewLost A₁ A₂ r₁ r₂ Y (t n) σ ρ₀ ρ' φ₁ φ₂ D (ψ n) (sizeOf₂ f ^ 2) (Z ^ 2 * sizeOf₂ f ^ 2) := fun φ₁ φ₂ => by
    filter_upwards [eventually_few_lost Q ht mD hf f0 oZ (g φ₁ φ₂) (start φ₁ φ₂)] with n h d₁ d₂ a b w s x
    exact h w s (by rw [x, g0])
  have first : ∀ φ₁ φ₂, sizeOf₂ (q φ₁) ^ 2 ≤ sizeOf₂ f ^ 2 ∧
      ∀ᶠ n in atTop, NearStart A₁ A₂ r₁ r₂ Y (t n) σ ρ₀ ρ' φ₁ φ₂ (fun j => outcome j.1) (ψ n) (q φ₁) (√(sizeOf₂ f ^ 2 - sizeOf₂ (q φ₁) ^ 2) + 2 * Z * sizeOf₂ f) := fun φ₁ φ₂ => by
    have k := eventually_start_close Q ht hf (qD φ₁) f0 oZ (g φ₁ φ₂) (start φ₁ φ₂) (g' φ₁ φ₂) (g0' φ₁ φ₂) (c := fun j => outcome j.1) (fun j => norm_outcome_le _)
      (s := fun i => (sign i.1 : ℂ)) (fun i => rfl) (by
        have k := tendsto_outcome_first Q.time ht (g φ₁ φ₂) (start φ₁ φ₂) (g' φ₁ φ₂) (by simp [g0', hq])
        rw [hq]; exact k)
    refine ⟨k.1, ?_⟩
    filter_upwards [k.2] with n h d₁ d₂ a b a' b' w s s' x e
    exact h w s s' (by rw [x, g0]) e
  have second : ∀ φ₁ φ₂, sizeOf₂ (r φ₂) ^ 2 ≤ sizeOf₂ f ^ 2 ∧
      ∀ᶠ n in atTop, NearStart A₁ A₂ r₁ r₂ Y (t n) σ ρ₀ ρ' φ₁ φ₂ (fun j => outcome j.2) (ψ n) (r φ₂) (√(sizeOf₂ f ^ 2 - sizeOf₂ (r φ₂) ^ 2) + 2 * Z * sizeOf₂ f) := fun φ₁ φ₂ => by
    have k := eventually_start_close Q ht hf (rD φ₂) f0 oZ (g φ₁ φ₂) (start φ₁ φ₂) (g'' φ₁ φ₂) (g0'' φ₁ φ₂) (c := fun j => outcome j.2) (fun j => norm_outcome_le _)
      (s := fun i => (sign i.2 : ℂ)) (fun i => rfl) (by
        have k := tendsto_outcome_second Q.time ht (g φ₁ φ₂) (start φ₁ φ₂) (g'' φ₁ φ₂) (by simp [g0'', hr])
        rw [hr]; exact k)
    refine ⟨k.1, ?_⟩
    filter_upwards [k.2] with n h d₁ d₂ a b a' b' w s s' x e
    exact h w s s' (by rw [x, g0]) e
  have size := (tendsto_sizeOf₂ hψ fun n => sizeOf₂_freeStart (t n) f).pow 2
  filter_upwards [few a₀ b₀, few a₀ b₁, few a₁ b₀, few a₁ b₁, (first a₀ b₀).2, (first a₁ b₀).2, (second a₀ b₀).2, (second a₀ b₁).2,
    size.eventually (lt_mem_nhds fT), size.eventually (gt_mem_nhds (show sizeOf₂ f ^ 2 < (1 + δ / 100) * sizeOf₂ f ^ 2 by linarith [mul_pos δ0 fT]))]
    with n f1 f2 f3 f4 u1 u2 v1 v2 s1 s2 Ω _ ν _ d₁ d₂ hd a b fly begins meas
  choose u v huv using fun ω => exists_trial_vectors Q (fun φ₁ φ₂ => hd φ₁ φ₂ ω) (extend (ψ n)) (fun φ₁ φ₂ => fly φ₁ φ₂ ω) (fun φ₁ φ₂ => begins φ₁ φ₂ ω)
  have sizes := fun ω => trial_sizes Q (fun φ₁ φ₂ => hd φ₁ φ₂ ω) (fun φ₁ φ₂ => fly φ₁ φ₂ ω) (fun φ₁ φ₂ => begins φ₁ φ₂ ω) (huv ω)
  refine mean_chsh_gt ν (N := fun φ₁ φ₂ ω i j => countIn D (b φ₁ φ₂ ω ρ' (rung₂ (i, j)))) (u := fun φ ω => asVector (u ω φ)) (v := fun φ ω => asVector (v ω φ)) fT δ0 δ1 s1 s2.le
    (fun _ _ _ _ _ => countIn_nonneg _ _) (fun φ₁ φ₂ ω => (sum_counts_le _ mD).trans_eq (by rw [(sizes ω φ₁ φ₂).1.1])) meas (fun φ ω => ?_) (fun φ ω => ?_) ?_ fun ω => ?_
  · rw [norm_asVector, (sizes ω φ 0).1.2, ← (sizes ω φ 0).1.1]
    exact pow_le_pow_left₀ (sizeOf₂_nonneg _) (sizeOf₂_smul_le (fun j => norm_outcome_le _) _) 2
  · rw [norm_asVector, (sizes ω 0 φ).2.1, ← (sizes ω 0 φ).1.1]
    exact pow_le_pow_left₀ (sizeOf₂_nonneg _) (sizeOf₂_smul_le (fun j => norm_outcome_le _) _) 2
  · intro φ₁ h₁ φ₂ h₂ ω
    beta_reduce
    rw [(sizes ω φ₁ φ₂).2.2]
    refine (abs_corr_sub_inner_le _ mD).trans ?_
    rw [← ZZ]
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
    · exact (f1 _ _ _ _ (hd _ _ ω) (fly _ _ ω) (begins _ _ ω)).2
    · exact (f2 _ _ _ _ (hd _ _ ω) (fly _ _ ω) (begins _ _ ω)).2
    · exact (f3 _ _ _ _ (hd _ _ ω) (fly _ _ ω) (begins _ _ ω)).2
    · exact (f4 _ _ _ _ (hd _ _ ω) (fly _ _ ω) (begins _ _ ω)).2
  · exact trial_best Q (fun φ₁ φ₂ => hd φ₁ φ₂ ω) (fun φ₁ φ₂ => fly φ₁ φ₂ ω) (fun φ₁ φ₂ => begins φ₁ φ₂ ω) (huv ω) f0 Z0 ZZ best' (fun φ => (first φ 0).1) (fun φ => (second 0 φ).1) f1 f2 f3 u1 u2 v1 v2

end Main

end PhyslibColdAtoms.Scattering
