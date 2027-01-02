/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Mixtures.ContactNorm
import PhyslibQuantumMechanics.Dynamics.IncomingState

/-!
# Error in the collision rate at finite coupling and time

## Overview

For one distinguishable pair in a periodic cube, sum the exact probabilities of
leaving the incident pair for the allowed transfer channels and divide by time.
Compare this rate with the sum obtained by keeping only the first Dyson correction.

The outgoing kets are orthogonal. Projecting the state error onto all of them
at once costs at most its norm, by Bessel's inequality. This avoids adding a
separate error bound for every transfer. The interaction norm itself can grow
as the set of modes increases. With d transfer labels including zero, the
incoming plane wave reduces one factor of ‖V‖ to ‖V‖/√d. The error estimate
therefore uses a state remainder smaller by a factor of √d.

## Key results

* `pairStateError` measures the error in the full interaction-picture state.
* `exactRate_error_of_state` and `scaled_exactRate_error_of_state` take
  any upper bound on this error.
* `exactRate_incoming_error_le` and `scaled_exactRate_incoming_error_le`
  use the smaller remainder δ/√d for a single incoming ket.
* `exactRate_error_le` bounds the difference from the leading finite sum F by
  δ(2√(tF) + δ)/t, where δ = (t‖V‖/ħ)²/2 on the one-pair sector.
* `scaled_exactRate_error_le` bounds the error after dividing the exact rate
  at coupling εg by ε². At fixed time and cut-off it vanishes at least linearly
  in |ε|.
* `relative_rate_error_le` and `exchange_error_interval` give a relative
  tolerance and a nonzero interval of couplings for a resonant exchange.
* `goldenRule_discrepancy_le` and `goldenRule_error_le` compare the result
  with the continuum collision coefficient 4πa² times the relative speed.

## Hypotheses

The masses, side length and observation time are positive. The model uses
diagonal free kinetic energies and only a real mixed contact interaction.
The scaled statements take ε ≠ 0. For the continuum comparison take the
reference coupling g = 2πħ²a/μ. The finite sum can differ substantially from
the continuum value. The bounds retain this discrepancy explicitly.
-/

namespace PhyslibColdAtoms.Mixtures.Contact

open Constants Real Scattering
open PhyslibQuantumMechanics.ManyParticles PhyslibQuantumMechanics.Dynamics
open scoped InnerProductSpace

noncomputable section

/-- Bessel's inequality controls the total error without a factor counting the channels. -/
private theorem detected_error {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι : Type*} {y : ι → E} (hy : Orthonormal ℂ y) (s : Finset ι) (u v : E)
    {δ : ℝ} (he : ‖u - v‖ ≤ δ) :
    |(∑ q ∈ s, ‖⟪y q, u⟫_ℂ‖ ^ 2) - ∑ q ∈ s, ‖⟪y q, v⟫_ℂ‖ ^ 2| ≤
      δ * (2 * Real.sqrt (∑ q ∈ s, ‖⟪y q, v⟫_ℂ‖ ^ 2) + δ) := by
  let P (w : E) : EuclideanSpace ℂ s := WithLp.toLp 2 fun q => ⟪y q, w⟫_ℂ
  have hP (w : E) : ‖P w‖ ^ 2 = ∑ q ∈ s, ‖⟪y q, w⟫_ℂ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_attach s (fun q => ‖⟪y q, w⟫_ℂ‖ ^ 2)]
    rfl
  have hsub : P u - P v = P (u - v) := by
    ext q
    exact (inner_sub_right _ _ _).symm
  have hd : |‖P u‖ - ‖P v‖| ≤ δ := by
    refine (abs_norm_sub_norm_le _ _).trans (le_trans ?_ he)
    rw [hsub, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hP]
    exact hy.sum_inner_products_le (u - v)
  rw [← hP, ← hP, Real.sqrt_sq (norm_nonneg _), sq_sub_sq, abs_mul,
    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), mul_comm]
  exact mul_le_mul hd (by linarith [(abs_le.mp hd).2]) (by positivity)
    ((abs_nonneg _).trans hd)

/-- In a channel distinct from the incident one, the exact and first-order
probabilities are projections of two states in the same interaction picture.
The free phase drops out and the incident ket is orthogonal to the target. -/
private theorem channel_projections {d : ℕ} (P K : Fin d → Fin 3 → ℤ)
    (m₁ m₂ L g t : ℝ) (a b : Fin d) (h : a ≠ b) :
    let n : Label (Fin d) (Fin d) := ({a}, Finsupp.single a 1)
    let εB := fun j => boxEnergy m₁ L (P j)
    let εF := fun j => boxEnergy m₂ L (K j)
    let H₀ := (free εB εF).onSector (∑ j, n.2 j) n.1.card
    let V := (interaction P K g (L ^ 3)).onSector (∑ j, n.2 j) n.1.card
    let x := incoming n
    let U := Transitions.interaction ℏ H₀ V x t
    let W := x + Dyson.term ℏ (heisenberg ℏ H₀ V) x 1 t
    let z := Fock.ket ({b}, Finsupp.single b 1)
    exactChannel P K m₁ m₂ L g t a b = ‖⟪z, U.val⟫_ℂ‖ ^ 2 ∧
      channel P K m₁ m₂ L g t a b = ‖⟪z, W.val⟫_ℂ‖ ^ 2 := by
  intro n εB εF H₀ V x U W z
  let y := outgoing n h (by simp [n]) (k := a) (l := b) (by simp [n]) (by simp [n, h.symm])
  have hy : y.val = z := by
    change Fock.ket (Fock.collisionLabel n a b a b) = z
    simp [Fock.collisionLabel, n, z]
  have ho : ⟪y, x⟫_ℂ = 0 := by
    change ⟪y.val, Fock.ket n⟫_ℂ = 0
    rw [hy]
    simp [z, n, Fock.inner_ket, h.symm]
  rw [exactChannel, channel, dite_eq_right h, dite_eq_right h, ← hy]
  constructor
  · have hH : IsSelfAdjoint H₀ := (free εB εF).selfAdjoint (free_hermitian εB εF) _ _
    have he := sector_eigen εB εF y ({b}, Finsupp.single b 1) hy
    change ‖⟪y, evol ℏ (H₀ + V) t x⟫_ℂ‖ ^ 2 = ‖⟪y, U⟫_ℂ‖ ^ 2
    unfold U Transitions.interaction
    rw [norm_inner_eigenvector_evol ℏ hH he]
  · change ‖Transitions.firstAmplitude ℏ H₀ V x y t‖ ^ 2 = ‖⟪y, W⟫_ℂ‖ ^ 2
    unfold W
    rw [inner_add_right, ho, zero_add, Transitions.firstAmplitude]

variable {m₁ m₂ L t : ℝ}

/-- The bound on the state error is quadratic in the strength of the interaction. -/
theorem pairRemainder_scale (L g t ε : ℝ) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) :
    pairRemainder L (ε * g) t p i S = ε ^ 2 * pairRemainder L g t p i S := by
  have hn {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (A : E →L[ℂ] E) :
      ‖(ε : ℂ) • A‖ = |ε| * ‖A‖ := by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  unfold pairRemainder
  dsimp only
  rw [interaction_scale, hn, div_pow, mul_pow, mul_pow, sq_abs]
  ring

/-- The state remainder bound for one incident pair. Inserting zero counts
the incident mode exactly once, even when it is already in the set. -/
def incomingRemainder (L g t : ℝ) (p i : Fin 3 → ℤ)
    (S : Finset (Fin 3 → ℤ)) : ℝ :=
  pairRemainder L g t p i S / √((insert (0 : Fin 3 → ℤ) S).card : ℝ)

/-- Scaling the interaction by ε multiplies the remainder bound by ε². -/
theorem incomingRemainder_scale (L g t ε : ℝ) (p i : Fin 3 → ℤ)
    (S : Finset (Fin 3 → ℤ)) :
    incomingRemainder L (ε * g) t p i S = ε ^ 2 * incomingRemainder L g t p i S := by
  rw [incomingRemainder, pairRemainder_scale, mul_div_assoc, incomingRemainder]

/-- The incident mode always contributes one label. The estimate using
the incoming ket can therefore only improve the full norm estimate. -/
theorem incomingRemainder_le (L g t : ℝ) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) :
    incomingRemainder L g t p i S ≤ pairRemainder L g t p i S := by
  apply div_le_self (by unfold pairRemainder; dsimp only; positivity)
  exact Real.one_le_sqrt.mpr (by
    exact_mod_cast (show 1 ≤ (insert (0 : Fin 3 → ℤ) S).card from
      Finset.card_pos.mpr (Finset.insert_nonempty _ _)))

/-- Norm of the difference between the exact interaction-picture state
and its first Dyson approximation, before projecting out the incident
pair. The transfer labels include the origin exactly once. -/
def pairStateError (m₁ m₂ L g t : ℝ) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) : ℝ :=
  let A := insert (0 : Fin 3 → ℤ) S
  let P := fun j => p + labelAt S j
  let K := fun j => i - labelAt S j
  let a := A.equivFin ⟨0, Finset.mem_insert_self ..⟩
  let n : Label (Fin A.card) (Fin A.card) := ({a}, Finsupp.single a 1)
  let εB := fun j => boxEnergy m₁ L (P j)
  let εF := fun j => boxEnergy m₂ L (K j)
  let H₀ := (free εB εF).onSector (∑ j, n.2 j) n.1.card
  let V := (interaction P K g (L ^ 3)).onSector (∑ j, n.2 j) n.1.card
  let x := incoming n
  ‖Transitions.interaction ℏ H₀ V x t - (x + Dyson.term ℏ (heisenberg ℏ H₀ V) x 1 t)‖

/-- **Rate error from any state estimate.** The total probability in
all outgoing channels is a squared norm. Bessel's inequality bounds its
error using a single state estimate, without a channel-count factor. -/
theorem exactRate_error_of_state (m₁ m₂ L g : ℝ) (ht : 0 < t)
    (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) {δ : ℝ}
    (hδ : pairStateError m₁ m₂ L g t p i S ≤ δ) :
    let F := finiteRate m₁ m₂ L g t p i S
    |exactRate m₁ m₂ L g t p i S - F| ≤ δ * (2 * √(t * F) + δ) / t := by
  classical
  let A := insert (0 : Fin 3 → ℤ) S
  let P := fun j => p + labelAt S j
  let K := fun j => i - labelAt S j
  let a := A.equivFin ⟨0, Finset.mem_insert_self ..⟩
  let n : Label (Fin A.card) (Fin A.card) := ({a}, Finsupp.single a 1)
  let εB := fun j => boxEnergy m₁ L (P j)
  let εF := fun j => boxEnergy m₂ L (K j)
  let H₀ := (free εB εF).onSector (∑ j, n.2 j) n.1.card
  let V := (interaction P K g (L ^ 3)).onSector (∑ j, n.2 j) n.1.card
  let x := incoming n
  let s := S.attach
  let b : S → Fin A.card := fun q => A.equivFin ⟨q.val, Finset.mem_insert_of_mem q.property⟩
  have hb : Function.Injective b := by
    intro j k h
    exact Subtype.ext (Subtype.mk.inj (A.equivFin.injective h))
  let R := ∑ q ∈ s, channel P K m₁ m₂ L g t a (b q)
  dsimp only [finiteRate, exactRate]
  rw [← sub_div, abs_div, abs_of_pos ht, mul_div_cancel₀ _ ht.ne']
  refine div_le_div_of_nonneg_right ?_ ht.le
  change |(∑ q ∈ s, exactChannel P K m₁ m₂ L g t a (b q)) - R| ≤ δ * (2 * √R + δ)
  let u := (Transitions.interaction ℏ H₀ V x t).val
  let v := (x + Dyson.term ℏ (heisenberg ℏ H₀ V) x 1 t).val
  have he : ‖u - v‖ ≤ δ := hδ
  let f : S → Label (Fin A.card) (Fin A.card) := fun q => ({b q}, Finsupp.single (b q) 1)
  have hf : Function.Injective f := by
    intro j k hjk
    exact hb (by simpa [f] using congrArg Prod.fst hjk)
  have ho : Orthonormal ℂ (fun q => Fock.ket (f q)) := by
    rw [orthonormal_iff_ite]
    intro j k
    simp only [Fock.inner_ket, hf.eq_iff]
  let D := s.filter fun q => a ≠ b q
  have hu : (∑ q ∈ s, exactChannel P K m₁ m₂ L g t a (b q)) =
      ∑ q ∈ D, ‖⟪Fock.ket (f q), u⟫_ℂ‖ ^ 2 := by
    rw [show D = s.filter (fun q => a ≠ b q) from rfl, Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    split
    · exact (channel_projections P K m₁ m₂ L g t a (b q) (by assumption)).1
    · rename_i h
      simp [exactChannel, not_ne_iff.mp h]
  have hv : R = ∑ q ∈ D, ‖⟪Fock.ket (f q), v⟫_ℂ‖ ^ 2 := by
    rw [show D = s.filter (fun q => a ≠ b q) from rfl, Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    split
    · exact (channel_projections P K m₁ m₂ L g t a (b q) (by assumption)).2
    · rename_i h
      simp [channel, not_ne_iff.mp h]
  rw [hu, hv]
  exact detected_error ho D u v he

/-- Use the action on the incident ket once in the first-order remainder.
This estimate does not require resolving the free energy gaps. -/
theorem pairStateError_le_incoming (m₁ m₂ : ℝ) (hL : 0 < L) (g : ℝ) (ht : 0 < t)
    (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) :
    pairStateError m₁ m₂ L g t p i S ≤ incomingRemainder L g t p i S := by
  let A := insert (0 : Fin 3 → ℤ) S
  let P := fun j => p + labelAt S j
  let K := fun j => i - labelAt S j
  let a := A.equivFin ⟨0, Finset.mem_insert_self ..⟩
  let n : Label (Fin A.card) (Fin A.card) := ({a}, Finsupp.single a 1)
  let εB := fun j => boxEnergy m₁ L (P j)
  let εF := fun j => boxEnergy m₂ L (K j)
  let H₀ := (free εB εF).onSector (∑ j, n.2 j) n.1.card
  let V := (interaction P K g (L ^ 3)).onSector (∑ j, n.2 j) n.1.card
  let x := incoming n
  have hP : Function.Injective P := fun _ _ h =>
    A.equivFin.symm.injective (Subtype.ext (add_left_cancel h))
  have hdiag : ∀ j k, P j + K j = P k + K k := by
    intro j k
    unfold P K
    abel
  have hH : IsSelfAdjoint H₀ := (free εB εF).selfAdjoint (free_hermitian εB εF) (∑ j, n.2 j) n.1.card
  have hV := (interaction P K g (L ^ 3)).selfAdjoint
    (hermitian P K g (pow_pos hL 3)) (∑ j, n.2 j) n.1.card
  have hd : 0 < (A.card : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt a.isLt
  have hnorm : ‖V‖ = ‖(interaction P K g (L ^ 3)).onSector 1 1‖ := by
    have hn : (∑ j, n.2 j) = 1 := by simp [n, Finsupp.single_apply]
    have hm : n.1.card = 1 := by simp [n]
    unfold V
    rw [hn, hm]
  have hket : ‖V x‖ = ‖V‖ / √(A.card : ℝ) := by
    rw [hnorm, norm_onPair_eq P K g (pow_pos hL 3) hP hdiag,
      eq_div_iff (by positivity : 0 < √(A.card : ℝ)).ne']
    rw [show ‖V x‖ = _ from norm_onPair_ket P K g (pow_pos hL 3) hP hdiag a,
      mul_right_comm, ← sq, Real.sq_sqrt hd.le]
  have e := Transitions.interaction_error_eigen_le ℏ_pos hH hV
    (sector_eigen εB εF x n rfl) ht.le
  refine e.trans_eq ?_
  rw [hket, hnorm]
  unfold incomingRemainder pairRemainder
  dsimp only [P, K, A]
  ring

/-- **Error for a single incoming plane wave.** Applying the perturbation
to the initial ket saves a factor of √d in the state remainder. Orthogonal
projection controls the sum over all outgoing channels at once. -/
theorem exactRate_incoming_error_le (m₁ m₂ : ℝ) (hL : 0 < L) (g : ℝ) (ht : 0 < t)
    (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) :
    let δ := incomingRemainder L g t p i S
    let F := finiteRate m₁ m₂ L g t p i S
    |exactRate m₁ m₂ L g t p i S - F| ≤ δ * (2 * √(t * F) + δ) / t :=
  exactRate_error_of_state m₁ m₂ L g ht p i S (pairStateError_le_incoming m₁ m₂ hL g ht p i S)

/-- **Error in the total finite-box rate.** All outgoing kets are orthogonal.
One bound on the state error therefore controls the entire sum, with no extra
factor counting final modes. The operator norm can depend on the cut-off. -/
theorem exactRate_error_le (m₁ m₂ : ℝ) (hL : 0 < L) (g : ℝ) (ht : 0 < t)
    (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) :
    let δ := pairRemainder L g t p i S
    let F := finiteRate m₁ m₂ L g t p i S
    |exactRate m₁ m₂ L g t p i S - F| ≤ δ * (2 * √(t * F) + δ) / t := by
  intro δ F
  have hd : 0 ≤ δ := by unfold δ pairRemainder; dsimp only; positivity
  have h := incomingRemainder_le L g t p i S
  refine (exactRate_incoming_error_le m₁ m₂ hL g ht p i S).trans ?_
  have hi : 0 ≤ incomingRemainder L g t p i S := div_nonneg hd (sqrt_nonneg _)
  unfold δ F
  gcongr

open Scattering.RelativeStates (probability modeProbability)
open PhyslibQuantumMechanics.Dynamics.Transitions (firstProbability)

/-- Rescaling the contact coupling by any real factor multiplies the leading
rate for a finite set of transfers by the square of that factor. -/
theorem finiteRate_scale (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L) (g ε : ℝ) (ht : 0 < t)
    (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) :
    finiteRate m₁ m₂ L (ε * g) t p i S = ε ^ 2 * finiteRate m₁ m₂ L g t p i S := by
  rw [finiteRate_eq h₁ h₂ hL _ ht.le, finiteRate_eq h₁ h₂ hL g ht.le,
    ← mul_div_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  unfold BoxSum.transfer
  split
  · simp
  · simp only [probability, modeProbability, firstProbability, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
    ring

/-- The leading rate at positive time is nonnegative for every finite set of
transfers, including the empty set. -/
theorem finiteRate_nonneg (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L) (g : ℝ) (ht : 0 < t)
    (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) :
    0 ≤ finiteRate m₁ m₂ L g t p i S := by
  rw [finiteRate_eq h₁ h₂ hL g ht.le]
  refine div_nonneg (Finset.sum_nonneg fun q _ => ?_) ht.le
  unfold BoxSum.transfer
  split
  · exact le_rfl
  · unfold probability modeProbability firstProbability
    positivity

/-- Bound on the error in the rate divided by ε² for the interaction εg.
Here F and δ are computed at the reference coupling g. -/
def scaledRateError (ε t F δ : ℝ) : ℝ :=
  δ * (2 * |ε| * √(t * F) + ε ^ 2 * δ) / t

/-- An estimate ε²δ for the error in the state at coupling εg yields
a bound on the scaled rate at any nonzero ε. -/
theorem scaled_exactRate_error_of_state (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L) (g : ℝ)
    {ε : ℝ} (hε : ε ≠ 0) (ht : 0 < t) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ))
    {δ : ℝ} (hδ : pairStateError m₁ m₂ L (ε * g) t p i S ≤ ε ^ 2 * δ) :
    let F := finiteRate m₁ m₂ L g t p i S
    |exactRate m₁ m₂ L (ε * g) t p i S / ε ^ 2 - F| ≤ scaledRateError ε t F δ := by
  intro F
  have h := exactRate_error_of_state m₁ m₂ L (ε * g) ht p i S hδ
  dsimp only at h
  rw [finiteRate_scale h₁ h₂ hL g ε ht,
    mul_left_comm t (ε ^ 2), sqrt_mul (sq_nonneg ε), sqrt_sq_eq_abs] at h
  rw [div_sub' (pow_ne_zero 2 hε), abs_div, abs_of_nonneg (sq_nonneg ε),
    div_le_iff₀ (sq_pos_of_ne_zero hε)]
  refine h.trans_eq ?_
  unfold scaledRateError F
  ring

/-- The rate bound at coupling εg divided by ε², using the incoming ket
to evaluate one of the two factors of the interaction. -/
theorem scaled_exactRate_incoming_error_le (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L) (g : ℝ)
    {ε : ℝ} (hε : ε ≠ 0) (ht : 0 < t) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) :
    let F := finiteRate m₁ m₂ L g t p i S
    |exactRate m₁ m₂ L (ε * g) t p i S / ε ^ 2 - F| ≤
      scaledRateError ε t F (incomingRemainder L g t p i S) :=
  scaled_exactRate_error_of_state h₁ h₂ hL g hε ht p i S
    ((pairStateError_le_incoming m₁ m₂ hL (ε * g) ht p i S).trans_eq
      (incomingRemainder_scale L g t ε p i S))

/-- **Quantitative weak coupling.** For fixed modes, box and time the error
in the scaled exact rate is at most a linear plus a quadratic term in |ε|.
Both signs of the coupling are allowed. -/
theorem scaled_exactRate_error_le (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L) (g : ℝ)
    {ε : ℝ} (hε : ε ≠ 0) (ht : 0 < t) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) :
    let F := finiteRate m₁ m₂ L g t p i S
    |exactRate m₁ m₂ L (ε * g) t p i S / ε ^ 2 - F| ≤
      scaledRateError ε t F (pairRemainder L g t p i S) := by
  intro F
  refine (scaled_exactRate_incoming_error_le h₁ h₂ hL g hε ht p i S).trans ?_
  have hd : 0 ≤ pairRemainder L g t p i S := by unfold pairRemainder; dsimp only; positivity
  have hi : 0 ≤ incomingRemainder L g t p i S := div_nonneg hd (sqrt_nonneg _)
  have h := incomingRemainder_le L g t p i S
  unfold scaledRateError F
  gcongr

/-- **Relative tolerance.** If the scaled state error is at most r times
the norm of the leading outgoing amplitudes, the rate differs by at most
the fraction r(2+r) of the leading rate. This form also covers a dark channel. -/
theorem relative_rate_error_le (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L) (g : ℝ)
    {ε : ℝ} (hε : ε ≠ 0) (ht : 0 < t) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ))
    {r : ℝ} (hr : 0 ≤ r)
    (hsmall : |ε| * pairRemainder L g t p i S ≤ r * √(t * finiteRate m₁ m₂ L g t p i S)) :
    let F := finiteRate m₁ m₂ L g t p i S
    |exactRate m₁ m₂ L (ε * g) t p i S / ε ^ 2 - F| ≤ r * (2 + r) * F := by
  intro F
  let δ := pairRemainder L g t p i S
  have hd : 0 ≤ δ := by unfold δ pairRemainder; dsimp only; positivity
  have hf : 0 ≤ F := finiteRate_nonneg h₁ h₂ hL g ht p i S
  have hs : |ε| * δ ≤ r * √(t * F) := hsmall
  refine (scaled_exactRate_error_le h₁ h₂ hL g hε ht p i S).trans ?_
  unfold scaledRateError
  rw [div_le_iff₀ ht]
  calc
    _ = |ε| * δ * (2 * √(t * F) + |ε| * δ) := by
      change δ * (2 * |ε| * √(t * F) + ε ^ 2 * δ) = _
      rw [← sq_abs ε]
      ring
    _ ≤ r * √(t * F) * (2 * √(t * F) + r * √(t * F)) :=
      mul_le_mul hs (by gcongr) (by positivity) (by positivity)
    _ = _ := by
      rw [← add_mul, mul_mul_mul_comm, ← sq, sq_sqrt (mul_nonneg ht.le hf)]
      ring

/-! ## Comparison with the continuum coefficient -/

/-- **Finite-box error against the golden rule.** At coupling εg the exact rate
is divided by ε² and multiplied by the volume. Its absolute discrepancy from
4πa² times the incident relative speed differs from the corresponding
finite-sum discrepancy by at most the volume times the perturbation bound.
This controls both overestimation and underestimation of that discrepancy.
The finite sum can be evaluated by `finiteRate_eq`. -/
theorem goldenRule_discrepancy_le (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L)
    (a : ℝ) {ε : ℝ} (hε : ε ≠ 0) (ht : 0 < t) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) :
    let g := speciesCoupling m₁ m₂ a
    let F := finiteRate m₁ m₂ L g t p i S
    let K := 4 * π * a ^ 2 * ‖velocity m₁ L p - velocity m₂ L i‖
    let R := exactRate m₁ m₂ L (ε * g) t p i S / ε ^ 2
    |(|L ^ 3 * R - K|) - (|L ^ 3 * F - K|)| ≤
      L ^ 3 * scaledRateError ε t F (pairRemainder L g t p i S) := by
  intro g F K R
  have h := abs_abs_sub_abs_le_abs_sub (L ^ 3 * R - K) (L ^ 3 * F - K)
  rw [sub_sub_sub_cancel_right, ← mul_sub, abs_mul, abs_of_pos (pow_pos hL 3)] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (scaled_exactRate_error_le h₁ h₂ hL g hε ht p i S) (pow_pos hL 3).le)

/-- **Absolute error budget.** The first term uses the norm of the contact
interaction on the finite sector. The second uses only the explicit sum of
squared sinc terms and the golden-rule value. No smallness of this second term
is assumed. -/
theorem goldenRule_error_le (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L)
    (a : ℝ) {ε : ℝ} (hε : ε ≠ 0) (ht : 0 < t) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) :
    let g := speciesCoupling m₁ m₂ a
    let F := finiteRate m₁ m₂ L g t p i S
    let K := 4 * π * a ^ 2 * ‖velocity m₁ L p - velocity m₂ L i‖
    |L ^ 3 * (exactRate m₁ m₂ L (ε * g) t p i S / ε ^ 2) - K| ≤
      L ^ 3 * scaledRateError ε t F (pairRemainder L g t p i S) + |L ^ 3 * F - K| := by
  exact sub_le_iff_le_add.mp (abs_le.mp (goldenRule_discrepancy_le h₁ h₂ hL a hε ht p i S)).2

/-- **Resonant exchange at weak coupling.** For a resonant exchange of momenta p
and zero by distinguishable atoms of equal mass, an explicit positive radius
gives a relative error at most 2.01% for every nonzero ε within that radius.
The leading rate here is the finite-time exchange rate. -/
theorem exchange_error_interval {m : ℝ} (hm : 0 < m) (hL : 0 < L) {g : ℝ} (hg : g ≠ 0)
    (ht : 0 < t) {p : Fin 3 → ℤ} (hp : p ≠ 0) :
    let F := (g / L ^ 3) ^ 2 * t / ℏ ^ 2
    let δ := pairRemainder L g t p 0 {-p}
    let radius := √(t * F) / (100 * (1 + δ))
    0 < radius ∧ ∀ ε : ℝ, ε ≠ 0 → |ε| ≤ radius →
      |exactRate m m L (ε * g) t p 0 {-p} / ε ^ 2 - F| ≤ 201 / 10000 * F := by
  intro F δ radius
  have := ℏ_pos
  have hf : 0 < F := by unfold F; positivity
  have hd : 0 ≤ δ := by unfold δ pairRemainder; dsimp only; positivity
  refine ⟨by unfold radius; positivity, ?_⟩
  intro ε hε hb
  have hs : |ε| * δ ≤ 1 / 100 * √(t * F) := by
    have h := (le_div_iff₀ (by positivity : 0 < 100 * (1 + δ))).mp hb
    linarith only [h, abs_nonneg ε]
  have he : finiteRate m m L g t p 0 {-p} = F := exchange_rate hm hL g ht hp
  rw [← he] at hs
  have h := relative_rate_error_le hm hm hL g hε ht p 0 {-p} (by norm_num : (0 : ℝ) ≤ 1 / 100) hs
  dsimp only at h
  rw [he] at h
  convert h using 1
  ring

end
end PhyslibColdAtoms.Mixtures.Contact
