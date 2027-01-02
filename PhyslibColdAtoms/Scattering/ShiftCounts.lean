/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.ShiftPulses
import PhyslibColdAtoms.Scattering.FieldFlightBell

/-!
# The counts of a pair whose energies are shifted

## Overview

Two paths of an atom that meet at one place have been in the same two states, one on the first flight and one on the second, in either order. When the field acts on both flights for the same time, both paths get the same phase, and it drops out of the counts. When the times differ by `h`, then a phase of at most about `l h` is left. So small
shifts `l` change the counts little, however long the flights are.

This is why the field has to act on both flights. With the field on the second flight only, the two paths to one place would differ by the phase `t (s₀ - s₁)` for the shifts `s₀` and `s₁` of the two states, and that grows with `t`.

## Key results

* `shift_meet`, `pairShift_meet` : **two paths that meet have the same sum of shifts.**
* `abs_countIn_place_le` : the counts at one place, with and without the phases.
* `abs_count_paths_le` : **the counts of all sixteen paths of a pair**, against those of the model.

## Hypotheses

Shifts of the energies that are at most `l` and have at most the slope `l`, and a wave as in `FlightTime`.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate

/-! ## A. One place -/

/-- A phase doesn't change a count. -/
lemma countIn_phase {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {D : Set S} (mD : MeasurableSet D) {θ : S → ℝ} (mθ : Measurable θ) (f : Packet S) :
    countIn D (mult (fun κ => ph (-θ κ)) f) = countIn D f := by
  rw [countIn_eq mD, countIn_eq mD, ← mult_ph_comm mθ (show Tame (D.indicator fun _ => (1 : ℂ)) from tame_chosen mD), norm_mult_ph (θ := fun κ => -θ κ) mθ.neg]

/-- **Two paths of an atom that meet have been in the same states**, one on the first flight and one on the second. So they get the same phase, when both flights take equally long. -/
lemma shift_meet (s : Fin 2 → Space3 → ℝ) {c c' : Fin 2 × Fin 2} (h : meet c = meet c') (κ : Space3) : s c.1 κ + s c.2 κ = s c'.1 κ + s c'.2 κ := by
  obtain ⟨i, j⟩ := c
  obtain ⟨i', j'⟩ := c'
  fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;> simp_all [meet, add_comm]

lemma pairShift_meet (s₁ s₂ : Fin 2 → Space3 → ℝ) {c c' : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)} (h : pairMeet c = pairMeet c') (κ : Both Space3 Space3) :
    pairShift s₁ s₂ c.1 κ + pairShift s₁ s₂ c.2 κ = pairShift s₁ s₂ c'.1 κ + pairShift s₁ s₂ c'.2 κ := by
  have h1 := shift_meet s₁ (Prod.ext_iff.1 h).1 κ.fst
  have h2 := shift_meet s₂ (Prod.ext_iff.1 h).2 κ.snd
  simp only [pairShift]
  linarith

/-- **The parts of a pair that meet at one place**, with the phases of the shifts. What counts is only by how much the two flights differ from the time `t`, and not how long they are. -/
lemma abs_countIn_place_le {s₁ s₂ : Fin 2 → Space3 → ℝ} {l t t₁ Δ h N : ℝ} (q₁ : SmallShift s₁ l) (q₂ : SmallShift s₂ l) (near : |t₁ - t| + |Δ - t| ≤ h) {D : Set (Both Space3 Space3)} (mD : MeasurableSet D)
    {X : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) → Packet (Both Space3 Space3)} (hX : ∀ c, ‖X c‖ ≤ N) (place : Fin 3 × Fin 3) :
    |countIn D (∑ c with pairMeet c = place, mult (fun κ => ph (-(t₁ * pairShift s₁ s₂ c.1 κ + Δ * pairShift s₁ s₂ c.2 κ))) (X c)) - countIn D (∑ c with pairMeet c = place, X c)| ≤
      ((Finset.univ.filter fun c => pairMeet c = place).card : ℝ) ^ 2 * (4 * l * h * N ^ 2) := by
  have N0 : 0 ≤ N := (norm_nonneg _).trans (hX 0)
  have l0 := q₁.nonneg
  have h0 : 0 ≤ h := (by positivity : 0 ≤ |t₁ - t| + |Δ - t|).trans near
  have mP := q₁.pair_measurable q₂
  obtain ⟨U, hU⟩ : ∃ U : Finset ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)), U = Finset.univ.filter fun c => pairMeet c = place := ⟨_, rfl⟩
  rw [← hU]
  rcases U.eq_empty_or_nonempty with e | ⟨c₀, h₀⟩
  · rw [e]; simp
  have m₀ : pairMeet c₀ = place := by rw [hU] at h₀; exact (Finset.mem_filter.1 h₀).2
  obtain ⟨ρ, hρ⟩ : ∃ ρ : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) → Both Space3 Space3 → ℝ, ρ = fun c κ => (t₁ - t) * pairShift s₁ s₂ c.1 κ + (Δ - t) * pairShift s₁ s₂ c.2 κ := ⟨_, rfl⟩
  have mρ : ∀ c, Measurable (ρ c) := fun c => by rw [hρ]; exact ((mP c.1).const_mul _).add ((mP c.2).const_mul _)
  have mQ : Measurable fun κ => t * (pairShift s₁ s₂ c₀.1 κ + pairShift s₁ s₂ c₀.2 κ) := ((mP c₀.1).add (mP c₀.2)).const_mul t
  have eq : ∑ c ∈ U, mult (fun κ => ph (-(t₁ * pairShift s₁ s₂ c.1 κ + Δ * pairShift s₁ s₂ c.2 κ))) (X c) = mult (fun κ => ph (-(t * (pairShift s₁ s₂ c₀.1 κ + pairShift s₁ s₂ c₀.2 κ)))) (∑ c ∈ U, mult (fun κ => ph (-ρ c κ)) (X c)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [mult_mult (tame_ph_neg mQ) (tame_ph_neg (mρ c))]
    congr 2
    funext κ
    have k := pairShift_meet s₁ s₂ (c := c) (c' := c₀) (by rw [m₀]; rw [hU] at hc; exact (Finset.mem_filter.1 hc).2) κ
    rw [← ph_add, ← k, hρ]; congr 1; ring
  have small : ∀ c, ‖mult (fun κ => ph (-ρ c κ)) (X c) - X c‖ ≤ 2 * l * h * N := fun c => by
    have e : mult (fun κ => ph (-ρ c κ)) (X c) - X c = mult (fun κ => ph (-ρ c κ) - 1) (X c) := by
      rw [← mult_sub_mult (tame_ph_neg (mρ c)) (tame_const 1), mult_const, one_smul]
    rw [e]
    refine (norm_mult_le ((tame_ph_neg (mρ c)).sub (tame_const 1)).meas (C := 2 * l * h) (fun κ => ?_) _).trans (mul_le_mul_of_nonneg_left (hX c) (by positivity))
    have k := norm_ph_sub_le (-ρ c κ) 0
    rw [ph_zero, sub_zero, abs_neg] at k
    refine k.trans ?_
    rw [hρ]
    have a1 := q₁.pair_size q₂ c.1 κ
    have a2 := q₁.pair_size q₂ c.2 κ
    calc _ ≤ |t₁ - t| * |pairShift s₁ s₂ c.1 κ| + |Δ - t| * |pairShift s₁ s₂ c.2 κ| := by rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ |t₁ - t| * (2 * l) + |Δ - t| * (2 * l) := by gcongr
      _ = 2 * l * (|t₁ - t| + |Δ - t|) := by ring
      _ ≤ _ := by gcongr
  rw [eq, countIn_phase mD mQ]
  refine (abs_countIn_sub_le mD _ _).trans ?_
  have n1 : ‖∑ c ∈ U, mult (fun κ => ph (-ρ c κ)) (X c) - ∑ c ∈ U, X c‖ ≤ U.card * (2 * l * h * N) := by
    rw [← Finset.sum_sub_distrib]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun c _ => small c).trans_eq (by rw [nsmul_eq_mul]))
  have n2 : ‖∑ c ∈ U, mult (fun κ => ph (-ρ c κ)) (X c)‖ ≤ U.card * N :=
    (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun c _ => (norm_mult_ph (θ := fun κ => -ρ c κ) (mρ c).neg (X c)).trans_le (hX c)).trans_eq (by rw [nsmul_eq_mul]))
  have n3 : ‖∑ c ∈ U, X c‖ ≤ U.card * N := (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun c _ => hX c).trans_eq (by rw [nsmul_eq_mul]))
  calc _ ≤ U.card * (2 * l * h * N) * (U.card * N + U.card * N) := mul_le_mul n1 (add_le_add n2 n3) (by positivity) (by positivity)
    _ = _ := by ring

/-! ## B. All places -/

section Count

variable {A₁ A₂ : FlyingAtom} {F : FlightNumbers} (b₁ : F.Bound A₁) (b₂ : F.Bound A₂) (o : F.Ordered)
include b₁ b₂ o

/-- **The sixteen paths of a pair with the phases of the shifts**, counted place by place. The phases that all paths to one place share drop out of the counts. -/
theorem abs_count_paths_le {t t₁ Δ h lam e l : ℝ} (ht : 0 < t) (t0 : 0 ≤ t₁) (Δ0 : 0 ≤ Δ) (near : |t₁ - t| + |Δ - t| ≤ h) {s₁ s₂ : Fin 2 → Space3 → ℝ} (q₁ : SmallShift s₁ l) (q₂ : SmallShift s₂ l) {D : Set (Both Space3 Space3)} (mD : MeasurableSet D)
    {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (hf : F.Wave A₁ A₂ D t lam e f) (φ₁ φ₂ : ℝ) (i j : Fin 2) (θ : ℝ) :
    |countIn D (∑ c : (Fin 2 × Fin 2) × (Fin 2 × Fin 2), mult (fun κ => ph (-(t * ((pairMirror A₁ A₂).energy c.1 κ + (pairMirror A₁ A₂).energy c.2 κ)))) (mult (fun κ => ph (-(t₁ * pairShift s₁ s₂ c.1 κ + Δ * pairShift s₁ s₂ c.2 κ)))
        (pathPart (fun j => pairMirrorTurn A₁ A₂ j F.σ) (fun c => pairSplitTurn A₁ A₂ φ₁ φ₂ c F.ρ₁) f (i, j) c))) - ∫ κ in D, modelCount A₁ A₂ φ₁ φ₂ (fun n => f n) θ i j κ| ≤
      F.overlap t (F.withShift lam l (t₁ + Δ) t) e + 144 * l * h * F.N ^ 2 := by
  have σ0 : 0 ≤ F.σ := A₁.mirror.duration_nonneg.trans b₁.mirror_end
  have l0 := q₁.nonneg
  have mP := q₁.pair_measurable q₂
  obtain ⟨X, hX⟩ : ∃ X, X = pathPart (fun j => pairMirrorTurn A₁ A₂ j F.σ) (fun c => pairSplitTurn A₁ A₂ φ₁ φ₂ c F.ρ₁) f (i, j) := ⟨_, rfl⟩
  have pX : ∀ c, ‖X c‖ ≤ F.N ∧ Steady t (lam + F.slope * F.N / t) (X c) ∧ Edge D t e (X c) := fun c => by rw [hX]; exact hf.path b₁ b₂ o ht mD φ₁ φ₂ (i, j) c
  obtain ⟨θ', hθ'⟩ : ∃ θ' : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) → Both Space3 Space3 → ℝ, θ' = fun c κ => t₁ * pairShift s₁ s₂ c.1 κ + Δ * pairShift s₁ s₂ c.2 κ := ⟨_, rfl⟩
  have mθ : ∀ c, Measurable (θ' c) := fun c => by rw [hθ']; exact ((mP c.1).const_mul _).add ((mP c.2).const_mul _)
  obtain ⟨Y, hY⟩ : ∃ Y : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) → Packet (Both Space3 Space3), Y = fun c => mult (fun κ => ph (-θ' c κ)) (X c) := ⟨_, rfl⟩
  have pY : ∀ c, ‖Y c‖ ≤ F.N ∧ Steady t (F.withShift lam l (t₁ + Δ) t + F.slope * F.N / t) (Y c) ∧ Edge D t e (Y c) := fun c => by
    rw [hY]
    refine ⟨(norm_mult_ph (θ := fun κ => -θ' c κ) (mθ c).neg (X c)).trans_le (pX c).1, ?_, (pX c).2.2.mono mD ?_⟩
    · refine ((pX c).2.1.phase (ℓ := (t₁ + Δ) * (2 * l)) ht (by positivity) (mθ c) fun κ κ' => ?_).mono ?_
      · have a1 := q₁.pair_slope q₂ c.1 κ κ'
        have a2 := q₁.pair_slope q₂ c.2 κ κ'
        have eq : θ' c κ - θ' c κ' = t₁ * (pairShift s₁ s₂ c.1 κ - pairShift s₁ s₂ c.1 κ') + Δ * (pairShift s₁ s₂ c.2 κ - pairShift s₁ s₂ c.2 κ') := by rw [hθ']; ring
        rw [eq]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg t0, abs_of_nonneg Δ0]
        calc _ ≤ t₁ * (2 * l * ‖κ - κ'‖) + Δ * (2 * l * ‖κ - κ'‖) := by gcongr
          _ = _ := by ring
      · rw [FlightNumbers.withShift]
        have : (t₁ + Δ) * (2 * l) * ‖X c‖ / t ≤ (t₁ + Δ) * (2 * l) * F.N / t := by have := (pX c).1; gcongr
        linarith
    · filter_upwards [coeFn_mult (tame_ph_neg (mθ c)) (X c)] with κ k
      rw [k, norm_mul, norm_ph, one_mul]
  have s1 := abs_countIn_parts_le (θ := placePhase A₁ A₂) (t := t) measurable_placePhase o.w_pos (places_apart b₁.part b₂.part) mD ht (H := fun place => ∑ c with pairMeet c = place, Y c)
    (c := fun place => (Finset.univ.filter fun c => pairMeet c = place).card * (F.withShift lam l (t₁ + Δ) t + F.slope * F.N / t))
    (d := fun place => ((Finset.univ.filter fun c => pairMeet c = place).card : ℝ) ^ 2 * e) (N := fun place => (Finset.univ.filter fun c => pairMeet c = place).card * F.N)
    (fun place => Steady.sum _ fun c _ => (pY c).2.1) (fun place => Edge.sum mD _ fun c _ => (pY c).2.2)
    (fun place => (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun c _ => (pY c).1).trans_eq (by rw [nsmul_eq_mul])))
  have s2 : |∑ place, countIn D (∑ c with pairMeet c = place, Y c) - ∑ place, countIn D (∑ c with pairMeet c = place, X c)| ≤ 144 * l * h * F.N ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun place => ((Finset.univ.filter fun c => pairMeet c = place).card : ℝ) ^ 2 * (4 * l * h * F.N ^ 2)) fun place _ => ?_).trans_eq ?_)
    · rw [hY, hθ']; exact abs_countIn_place_le q₁ q₂ near mD (fun c => (pX c).1) place
    · rw [← Finset.sum_mul, card_places.2]; ring
  obtain ⟨r1, r2⟩ := card_places
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, r1, r2] at s1
  have all := sum_countIn_places φ₁ φ₂ σ0 o.ρ_le b₁.mirror_end b₂.mirror_end b₁.split_end b₂.split_end f mD i j θ
  rw [← hX] at all ⊢
  have shape : (∑ c : (Fin 2 × Fin 2) × (Fin 2 × Fin 2), mult (fun κ => ph (-(t * ((pairMirror A₁ A₂).energy c.1 κ + (pairMirror A₁ A₂).energy c.2 κ)))) (mult (fun κ => ph (-(t₁ * pairShift s₁ s₂ c.1 κ + Δ * pairShift s₁ s₂ c.2 κ))) (X c))) =
      ∑ place, mult (fun κ => ph (-(t * placePhase A₁ A₂ place κ))) (∑ c with pairMeet c = place, Y c) := by rw [hY, hθ']; exact sum_paths_eq t _
  rw [shape, ← all]
  refine (abs_sub_le _ _ _).trans (add_le_add (s1.trans_eq ?_) s2)
  rw [FlightNumbers.overlap, show ((Fintype.card (Fin 3 × Fin 3) : ℕ) : ℝ) = 9 by norm_num]
  ring

end Count

end PhyslibColdAtoms.Scattering
