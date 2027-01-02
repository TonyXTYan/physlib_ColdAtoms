/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.FlightTime
import PhyslibColdAtoms.Scattering.LightAtom
import PhyslibColdAtoms.Scattering.SlopesOfPulses

/-!
# After a flight of a given time, for lasers that are near ideal

## Overview

`FlightTime` bounds the error of the two pulses after a flight of the time `t` for ideal pulses, which join two states of each atom. The lasers of a real atom join many more states: the excited state, the other momenta of the ladder and the states with photons. This file compares such lasers with the ideal ones after a flight of a
given time.

## Key results

* `pulse_close_le` : two pulses that act nearly alike at each momentum act nearly alike on a wave, also when the momentum gives the places only up to `O(1/t)`.
* `FlightNumbers.Cover` : the numbers of a flight bound all lasers of an atom.
* `FlightNumbers.nearCost` : what is lost because the flight is finite. It falls like `1/t`.
* `near_flight_le` : **after both pulses the pair is within `(2 (z₁ + z₂) + 4 (w₁ + w₂)) ‖f‖ + nearCost` of the ideal one.**

## Hypotheses

Those of `FlightTime`. The lasers of each atom are off by `z` for the mirror pulse and by `w` for the splitting pulse (`AtomLasers.Ideal`). They have a finite number of states, all with the kinetic energy of the atom, bounded strengths, and profiles that are sums of plane waves (`FlightNumbers.Cover`).
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate

variable {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]

/-! ## A. One pulse -/

section Pulse

variable [DecidableEq ρ₁] [DecidableEq ρ₂] {L : Lasers ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) (Both Space3 Space3)} {L₀ : Lasers (Fin 2 × Fin 2) (Both Space3 Space3)} {A B : ℝ}

omit [Fintype ρ₁] [Fintype ρ₂] in
/-- Parts that are each in one of the two states of an ideal pulse, among all states. -/
lemma extend_parts {β : Type*} [Fintype β] (θ : β → Both Space3 Space3 → ℝ) (i : β → Fin 2 × Fin 2) (G : β → Packet (Both Space3 Space3)) :
    extend (ρ₁ := ρ₁) (ρ₂ := ρ₂) (branchSum θ fun b => Pi.single (i b) (G b)) = branchSum θ fun b => Pi.single (rung₂ (i b)) (G b) := by
  funext j
  rcases extend_cases (branchSum θ fun b => Pi.single (i b) (G b)) j with ⟨c, rfl, e⟩ | ⟨hj, e⟩
  · rw [e]
    refine Finset.sum_congr rfl fun b _ => congrArg _ ?_
    by_cases hc : c = i b
    · subst hc; simp
    · beta_reduce
      rw [Pi.single_eq_of_ne hc, Pi.single_eq_of_ne fun q => hc (rung₂_inj q)]
  · rw [e, branchSum]
    simp only [Pi.single_eq_of_ne (hj _), map_zero, Finset.sum_const_zero]

/-- **One pulse on a pair that is at several places, after a flight of the time `T`.** If the pulse takes each part almost where an ideal pulse takes it, up to a phase `γ`, then this holds for the whole, up to an error that falls like `1/T`. `d` is how far the pair is from the
sum of its parts when the pulse begins. -/
theorem pulse_close_le (hL : L.Regular A B) (hL₀ : L₀.Regular A B) (hA : 0 ≤ A) (hH : L.Hermitian) (hH₀ : L₀.Hermitian) {v : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Both Space3 Space3 → Both Space3 Space3} {v₀ : Fin 2 × Fin 2 → Both Space3 Space3 → Both Space3 Space3} {a m n r : ℝ}
    (hR : L.Rated v a m n r) (hR₀ : L₀.Rated v₀ a m n r) {T τ : ℝ} (hT : 0 < T) (hτ : τ ≤ T) {β : Type*} [Fintype β]
    {Θ : β → Both Space3 Space3 → ℝ} (cΘ : ∀ b, Measurable (Θ b)) {u : β → Both Space3 Space3 → Both Space3 Space3} (cu : ∀ b, Measurable (u b))
    (hΘ : ∀ b η κ, |Θ b κ - Θ b (κ - T⁻¹ • η) - ⟪η, u b κ⟫_ℝ| ≤ r * ‖η‖ ^ 2 / T) {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁) (hs' : ∀ s ∈ Icc s₀ s₁, |s| ≤ τ) {W : β → ℝ → Both Space3 Space3 → Matrix _ _ ℂ}
    (hW : ∀ b, L.Turns (u b) s₀ s₁ (W b)) (W0 : ∀ b κ, W b s₀ κ = 1) {W₀ : β → ℝ → Both Space3 Space3 → Matrix _ _ ℂ} (hW₀ : ∀ b, L₀.Turns (u b) s₀ s₁ (W₀ b)) (W0' : ∀ b κ, W₀ b s₀ κ = 1)
    {ℓ : ℝ} (gW : ∀ b, Sloped (W b) s₀ s₁ ℓ) (gW₀ : ∀ b, Sloped (W₀ b) s₀ s₁ ℓ)
    {i : β → Fin 2 × Fin 2} {G : β → Packet (Both Space3 Space3)} {D : Set (Both Space3 Space3)} (hG : ∀ b, ∀ᵐ κ, κ ∉ D → G b κ = 0) {z : ℝ} (z0 : 0 ≤ z) {γ : ℂ} (hγ : ‖γ‖ = 1)
    (near : ∀ b, ∀ κ ∈ D, ‖(WithLp.toLp 2 fun j => W b s₁ κ j (rung₂ (i b)) - γ * liftRung (W₀ b s₁ κ) (i b) j : EuclideanSpace ℂ ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)))‖ ≤ z)
    {N lam V : ℝ} (hN : ∀ b, ‖G b‖ ≤ N) (hx : ∀ b, Steady T lam (G b)) (hV : ∀ b k, Spread (v k) V (G b)) (hV₀ : ∀ b k, Spread (v₀ k) V (G b))
    {y : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} (hy : L.Moves T s₀ s₁ y) {y₀ : ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)}
    (hy₀ : L₀.Moves T s₀ s₁ y₀) (start : y s₀ = extend (y₀ s₀)) {d : ℝ} (start₀ : sizeOf₂ (y₀ s₀ - branchSum Θ fun b => Pi.single (i b) (G b)) ≤ d) :
    sizeOf₂ (y₀ s₁ - branchSum Θ fun b => turned (W₀ b s₁) (Pi.single (i b) (G b))) ≤ d + (s₁ - s₀) * (2 * (Fintype.card β * (a * placeRate m n r N V τ ℓ T lam))) ∧
    sizeOf₂ (y s₁ - γ • extend (y₀ s₁)) ≤ z * ∑ b, ‖G b‖ + (2 * d + (s₁ - s₀) * ((√(Fintype.card ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂))) + 2) * (Fintype.card β * (a * placeRate m n r N V τ ℓ T lam)))) := by
  have T0 : ∀ b F, turned (W b s₀) F = F := fun b F => by rw [show W b s₀ = fun _ => 1 from funext (W0 b)]; exact turned_one F
  have T0' : ∀ b F, turned (W₀ b s₀) F = F := fun b F => by rw [show W₀ b s₀ = fun _ => 1 from funext (W0' b)]; exact turned_one F
  have hs1 : s₁ ∈ Icc s₀ s₁ := right_mem_Icc.2 hs
  have k₀ := Lasers.Moves.branches_le hL₀ hA hH₀ hR₀ hT hτ cΘ cu hΘ hs' hW₀ gW₀ (j := i) hN hx hV₀ hy₀ hs1
  have k := Lasers.Moves.branches_le hL hA hH hR hT hτ cΘ cu hΘ hs' hW gW (j := fun b => rung₂ (i b)) hN hx hV hy hs1
  simp only [T0'] at k₀
  simp only [T0] at k
  rw [start, ← extend_parts, ← extend_sub, sizeOf₂_extend] at k
  have e2 : √((Fintype.card (Fin 2 × Fin 2) : ℕ) : ℝ) = 2 := by
    rw [show ((Fintype.card (Fin 2 × Fin 2) : ℕ) : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  rw [e2] at k₀
  have k₀' := k₀.trans (add_le_add_left start₀ _)
  refine ⟨k₀', ?_⟩
  have main := branch_gap_le cΘ (fun b i j => (hW b).tame hs1 i j) (fun b i j => (hW₀ b).tame hs1 i j) hG z0 near
  have split : y s₁ - γ • extend (y₀ s₁) = (y s₁ - branchSum Θ fun b => turned (W b s₁) (Pi.single (rung₂ (i b)) (G b))) +
      ((-γ) • extend (y₀ s₁ - branchSum Θ fun b => turned (W₀ b s₁) (Pi.single (i b) (G b))) +
        (branchSum Θ (fun b => turned (W b s₁) (Pi.single (rung₂ (i b)) (G b))) - γ • extend (branchSum Θ fun b => turned (W₀ b s₁) (Pi.single (i b) (G b))))) := by
    rw [extend_sub, neg_smul, smul_sub]; abel
  rw [split]
  refine (sizeOf₂_add_le _ _).trans ?_
  have p3 := sizeOf₂_add_le ((-γ) • extend (ρ₁ := ρ₁) (ρ₂ := ρ₂) (y₀ s₁ - branchSum Θ fun b => turned (W₀ b s₁) (Pi.single (i b) (G b))))
    (branchSum Θ (fun b => turned (W b s₁) (Pi.single (rung₂ (i b)) (G b))) - γ • extend (branchSum Θ fun b => turned (W₀ b s₁) (Pi.single (i b) (G b))))
  rw [sizeOf₂_smul, sizeOf₂_extend, norm_neg, hγ, one_mul] at p3
  linarith

/-- **The flight from one pulse to the next.** Each part of the first pulse goes on as one part for each state in which it left the pulse. -/
lemma sizeOf₂_after_first {ι S : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {E : ι → S → ℝ} (mE : ∀ i, Measurable (E i)) {t : ℝ} {W : ι → S → Matrix ι ι ℂ}
    (f x y : ι → Packet S) (flight : ∀ i, y i = mult (fun κ => ph (-(t * E i κ))) (x i)) :
    sizeOf₂ (y - branchSum (fun c : ι × ι => fun κ => t * (E c.1 κ + E c.2 κ)) fun c => Pi.single c.2 (mult (fun κ => W c.1 κ c.2 c.1) (f c.1))) =
      sizeOf₂ (x - branchSum (fun j κ => t * E j κ) fun j => turned (W j) (Pi.single j (f j))) := by
  have tp : ∀ i, Tame fun κ => ph (-(t * E i κ)) := fun i => tame_ph (θ := fun κ => -(t * E i κ)) ((mE i).const_mul _).neg
  simp only [sizeOf₂]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [Pi.sub_apply, Pi.sub_apply, ← norm_mult_ph (θ := fun κ => -(t * E i κ)) ((mE i).const_mul _).neg (x i - _), map_sub, ← flight]
  congr 2
  simp only [branchSum, turned_single, map_sum]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk.symm, map_zero]) (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same, mult_mult (tp i) (tp j)]
  congr 2
  funext κ
  rw [← ph_add]; congr 1; ring

end Pulse

/-! ## B. What the numbers of a flight say of the lasers of an atom -/

/-- **What the numbers `K` say of the lasers of an atom with all its states.** All strengths that act on one state add up to at most `K.a`, the beams are sums of plane waves with the numbers `K.m` and `K.n`, and the momenta of two states differ by at most `K.q`. -/
structure FlightNumbers.Cover {A : FlyingAtom} {ρ C : Type} [Fintype ρ] {B : ℝ} (K : FlightNumbers) (k : AtomLasers A ρ C B) (c : C) : Prop where
  kinetic : ∀ i, FlyingAtom.Kinetic₁ A.c (k.energy i)
  kick : ∀ i j κ κ', |(k.energy i κ - k.energy j κ) - (k.energy i κ' - k.energy j κ')| ≤ 2 * K.r * K.q * ‖κ - κ'‖
  mirror_row : ∀ i s, ∑ j, ‖(k.mirror c).strength i j s‖ ≤ K.a
  mirror_col : ∀ j s, ∑ i, ‖(k.mirror c).strength i j s‖ ≤ K.a
  mirror_waves : ∀ i j, WaveSum ((k.mirror c).profile i j) K.m K.n
  split_row : ∀ φ i s, ∑ j, ‖(k.split c φ).strength i j s‖ ≤ K.a
  split_col : ∀ φ j s, ∑ i, ‖(k.split c φ).strength i j s‖ ≤ K.a
  split_waves : ∀ φ i j, WaveSum ((k.split c φ).profile i j) K.m K.n

namespace FlightNumbers.Cover

variable {A : FlyingAtom} {ρ C : Type} [Fintype ρ] [DecidableEq ρ] {B : ℝ} {K : FlightNumbers} {k : AtomLasers A ρ C B} {c : C}

omit [DecidableEq ρ] in
/-- **The velocities of an atom in all its states.** They differ from that in the first state by at most `2 r q`. -/
lemma exists_velocity (h : K.Cover k c) (r0 : 0 ≤ K.r) (q0 : 0 ≤ K.q) (hr : A.c ≤ K.r) : ∃ v : Fin 2 ⊕ ρ → Space3 → Space3, (∀ i, Continuous (v i)) ∧ (∀ i η κ, |k.energy i κ - k.energy i (κ - η) - ⟪η, v i κ⟫_ℝ| ≤ K.r * ‖η‖ ^ 2) ∧
    ∀ i κ, ‖v i κ‖ ≤ ‖A.velocity 0 κ‖ + 2 * K.r * K.q := by
  choose b e hb using h.kinetic
  have c0 := A.c_pos
  have first : ∀ κ, (2 * A.c) • κ + b (.inl 0) = A.velocity 0 κ := fun κ => by
    have k1 := fun κ => (hb (.inl 0) κ).symm.trans (congrFun (k.energy_two 0) κ)
    have k2 : ∀ κ : Space3, ⟪b (.inl 0) - (2 * A.c) • A.site 0, κ⟫_ℝ = 0 := fun κ => by
      have a1 := k1 κ
      have a2 := k1 0
      simp only [FlyingAtom.energy, FlyingAtom.kinetic, norm_add_sq_real, inner_zero_right, inner_zero_left, norm_zero, real_inner_comm] at a1 a2
      have a3 : ⟪b (.inl 0), κ⟫_ℝ = 2 * A.c * ⟪A.site 0, κ⟫_ℝ := by rw [real_inner_comm, real_inner_comm κ (A.site 0)]; linarith
      rw [inner_sub_left, real_inner_smul_left, a3, sub_self]
    have k3 := inner_self_eq_zero.1 (k2 (b (.inl 0) - (2 * A.c) • A.site 0))
    rw [sub_eq_zero.1 k3, FlyingAtom.velocity, smul_add]
  refine ⟨fun i κ => (2 * A.c) • κ + b i, fun i => by fun_prop, fun i η κ => ?_, fun i κ => ?_⟩
  · have e1 : k.energy i κ - k.energy i (κ - η) - ⟪η, (2 * A.c) • κ + b i⟫_ℝ = -(A.c * ‖η‖ ^ 2) := by
      rw [hb, hb, norm_sub_sq_real, inner_sub_right, inner_add_right, inner_smul_right, real_inner_comm η κ, real_inner_comm η (b i)]; ring
    rw [e1, abs_neg, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right hr (sq_nonneg _)
  · have d : ‖b i - b (.inl 0)‖ ≤ 2 * K.r * K.q := by
      have k1 := h.kick i (.inl 0) (b i - b (.inl 0)) 0
      simp only [hb, inner_zero_right, norm_zero, sub_zero] at k1
      have e2 : ⟪b i, b i - b (.inl 0)⟫_ℝ - ⟪b (.inl 0), b i - b (.inl 0)⟫_ℝ = ‖b i - b (.inl 0)‖ ^ 2 := by rw [← inner_sub_left, real_inner_self_eq_norm_sq]
      have e3 := (le_abs_self _).trans k1
      rcases (norm_nonneg (b i - b (.inl 0))).eq_or_lt with z | z
      · rw [← z]; positivity
      · refine le_of_mul_le_mul_right ?_ z
        nlinarith
    beta_reduce
    rw [← first, show (2 * A.c) • κ + b i = ((2 * A.c) • κ + b (.inl 0)) + (b i - b (.inl 0)) by abel]
    exact (norm_add_le _ _).trans (add_le_add_right d _)

omit [DecidableEq ρ] in
/-- The first pulse and its velocities, as `Lasers.Rated` wants them. -/
lemma rated (h : K.Cover k c) (r0 : 0 ≤ K.r) {v : Fin 2 ⊕ ρ → Space3 → Space3} (cv : ∀ i, Continuous (v i)) (sv : ∀ i η κ, |k.energy i κ - k.energy i (κ - η) - ⟪η, v i κ⟫_ℝ| ≤ K.r * ‖η‖ ^ 2) :
    (k.mirror c).Rated v K.a K.m K.n K.r ∧ ∀ φ, (k.split c φ).Rated v K.a K.m K.n K.r :=
  ⟨⟨h.mirror_row, h.mirror_waves, ⟨fun i => (cv i).measurable, by rw [k.mirror_energy]; exact sv⟩, r0⟩, fun φ => ⟨h.split_row φ, h.split_waves φ, ⟨fun i => (cv i).measurable, by rw [k.split_energy]; exact sv⟩, r0⟩⟩

end FlightNumbers.Cover

/-! ## C. A pair -/

/-- The strengths that act from one state of a pair add up like those of the atoms. -/
lemma pairLasers_col {ι₁ ι₂ S₁ S₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂] {L₁ : Lasers ι₁ S₁} {L₂ : Lasers ι₂ S₂} {a₁ a₂ : ℝ} (h₁ : ∀ k s, ∑ i, ‖L₁.strength i k s‖ ≤ a₁) (h₂ : ∀ k s, ∑ i, ‖L₂.strength i k s‖ ≤ a₂)
    (k : ι₁ × ι₂) (s : ℝ) : ∑ i, ‖(pairLasers L₁ L₂).strength i k s‖ ≤ a₁ + a₂ := by
  have e : ∀ i : ι₁ × ι₂, ‖(pairLasers L₁ L₂).strength i k s‖ ≤ (if i.2 = k.2 then ‖L₁.strength i.1 k.1 s‖ else 0) + if i.1 = k.1 then ‖L₂.strength i.2 k.2 s‖ else 0 := fun i => by
    simp only [pairLasers]
    split_ifs <;> simp
  refine (Finset.sum_le_sum fun i _ => e i).trans ?_
  rw [Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type_right]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact add_le_add (h₁ k.1 s) (h₂ k.2 s)

/-- A velocity that is larger by a constant at most. -/
lemma Spread.larger {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {v v' : S → S} {V s : ℝ} {f : Packet S} (h : Spread v V f) (s0 : 0 ≤ s) (hv : ∀ κ, ‖v' κ‖ ≤ ‖v κ‖ + s) :
    Spread v' (V + s * ‖f‖) f := by
  obtain ⟨g, hg, le⟩ := h
  have n : ∀ q : Packet S, MemLp (fun κ => ((‖q κ‖ : ℝ) : ℂ)) 2 (volume : Measure S) := fun q => (Lp.memLp q).norm.ofReal
  have e : ∀ q : Packet S, ‖(n q).toLp _‖ ≤ ‖q‖ := fun q => by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [(n q).coeFn_toLp] with κ h
    rw [h, Complex.norm_real, norm_norm]
  refine ⟨(n g).toLp _ + (s : ℂ) • (n f).toLp _, (norm_add_le _ _).trans ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg s0]; exact add_le_add ((e g).trans hg) (mul_le_mul_of_nonneg_left (e f) s0)
  · filter_upwards [le, Lp.coeFn_add ((n g).toLp _) ((s : ℂ) • (n f).toLp _), Lp.coeFn_smul (s : ℂ) ((n f).toLp _), (n g).coeFn_toLp, (n f).coeFn_toLp] with κ h h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ (‖v κ‖ + s) * ‖f κ‖ := mul_le_mul_of_nonneg_right (hv κ) (norm_nonneg _)
      _ ≤ _ := by rw [add_mul]; exact add_le_add_left h _

/-- The energies of two states of a pair differ by what they differ by in both atoms. -/
lemma pair_kick {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂] {L₁ : Lasers ι₁ Space3} {L₂ : Lasers ι₂ Space3} {w : ℝ} (w0 : 0 ≤ w) (h₁ : ∀ i j κ κ', |(L₁.energy i κ - L₁.energy j κ) - (L₁.energy i κ' - L₁.energy j κ')| ≤ w * ‖κ - κ'‖)
    (h₂ : ∀ i j κ κ', |(L₂.energy i κ - L₂.energy j κ) - (L₂.energy i κ' - L₂.energy j κ')| ≤ w * ‖κ - κ'‖) (i j : ι₁ × ι₂) (κ κ' : Both Space3 Space3) :
    |((pairLasers L₁ L₂).energy i κ - (pairLasers L₁ L₂).energy j κ) - ((pairLasers L₁ L₂).energy i κ' - (pairLasers L₁ L₂).energy j κ')| ≤ 2 * w * ‖κ - κ'‖ := by
  have n1 : ‖κ.fst - κ'.fst‖ ≤ ‖κ - κ'‖ := by simpa using WithLp.norm_fst_le _ (κ - κ')
  have n2 : ‖κ.snd - κ'.snd‖ ≤ ‖κ - κ'‖ := by simpa using WithLp.norm_snd_le _ (κ - κ')
  have a1 := (h₁ i.1 j.1 κ.fst κ'.fst).trans (mul_le_mul_of_nonneg_left n1 w0)
  have a2 := (h₂ i.2 j.2 κ.snd κ'.snd).trans (mul_le_mul_of_nonneg_left n2 w0)
  simp only [pairLasers]
  rw [abs_le] at a1 a2 ⊢
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

/-- The places of a pair change `2r` times as fast as its momenta. -/
lemma pair_places {A₁ A₂ : FlyingAtom} {r : ℝ} (r₁ : A₁.c ≤ r) (r₂ : A₂.c ≤ r) {κ κ' x : Both Space3 Space3} (h : x = WithLp.toLp 2 ((2 * A₁.c) • (κ.fst - κ'.fst), (2 * A₂.c) • (κ.snd - κ'.snd))) : ‖x‖ ≤ 2 * r * ‖κ - κ'‖ := by
  have c1 := A₁.c_pos
  have c2 := A₂.c_pos
  have r0 : 0 ≤ r := c1.le.trans r₁
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, h]
  change ‖(2 * A₁.c) • (κ.fst - κ'.fst)‖ ^ 2 + ‖(2 * A₂.c) • (κ.snd - κ'.snd)‖ ^ 2 ≤ (2 * r) ^ 2 * (‖κ.fst - κ'.fst‖ ^ 2 + ‖κ.snd - κ'.snd‖ ^ 2)
  rw [norm_smul, norm_smul, mul_pow, mul_pow, mul_add, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  gcongr

/-- Two atoms that are each faster by `s` at most. -/
lemma pair_faster {x x' : Space3} {y y' : Space3} {s : ℝ} (s0 : 0 ≤ s) (hx : ‖x‖ ≤ ‖x'‖ + s) (hy : ‖y‖ ≤ ‖y'‖ + s) : ‖(WithLp.toLp 2 (x, y) : Both Space3 Space3)‖ ≤ ‖(WithLp.toLp 2 (x', y') : Both Space3 Space3)‖ + 2 * s := by
  have n : ∀ a b : Space3, ‖(WithLp.toLp 2 (a, b) : Both Space3 Space3)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := fun a b => WithLp.prod_norm_sq_eq_of_L2 _
  obtain ⟨R, hR⟩ : ∃ R, R = ‖(WithLp.toLp 2 (x', y') : Both Space3 Space3)‖ := ⟨_, rfl⟩
  have R0 : 0 ≤ R := by rw [hR]; exact norm_nonneg _
  have e := n x' y'
  rw [← hR] at e ⊢
  have h1 : ‖x'‖ ≤ R := abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖y'‖]) R0 |>.2
  have h2 : ‖y'‖ ≤ R := abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖x'‖]) R0 |>.2
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [n]
  have a := pow_le_pow_left₀ (norm_nonneg _) hx 2
  have b := pow_le_pow_left₀ (norm_nonneg _) hy 2
  nlinarith [mul_nonneg s0 (sub_nonneg.2 h1), mul_nonneg s0 (sub_nonneg.2 h2), sq_nonneg s]

lemma Spread.mono {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {v : S → S} {V V' : ℝ} {f : Packet S} (h : Spread v V f) (hV : V ≤ V') : Spread v V' f := by
  obtain ⟨g, hg, le⟩ := h
  exact ⟨g, hg.trans hV, le⟩

/-- The two strengths of a beam are equally large. -/
lemma beam_col {S : Type*} (energy : Fin 2 → S → ℝ) (P : PulseShape) (s₀ : ℝ) (g : S → ℝ) (φ : ℝ) {a : ℝ} (h : ∀ s, P.strength s ≤ 2 * a) (j : Fin 2) (s : ℝ) : ∑ i, ‖(beam energy P s₀ g φ).strength i j s‖ ≤ a := by
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) (beam_row energy P s₀ g φ h j s)
  fin_cases i <;> fin_cases j <;> simp [beam, norm_ph]

lemma Sloped.mono {S ι : Type*} [NormedAddCommGroup S] {W : ℝ → S → Matrix ι ι ℂ} {s₀ s₁ ℓ ℓ' : ℝ} (h : Sloped W s₀ s₁ ℓ) (hℓ : ℓ ≤ ℓ') : Sloped W s₀ s₁ ℓ' :=
  ⟨h.le_one, fun s hs κ κ' i j => (h.slope s hs κ κ' i j).trans (mul_le_mul_of_nonneg_right hℓ (norm_nonneg _)), h.nonneg.trans hℓ⟩

namespace FlightNumbers

variable (K : FlightNumbers)

/-- The slope of all pulses of a pair in the momentum, for lasers with any number of states. -/
def slopeAll : ℝ := (K.σ + (K.ρ₁ - K.ρ₀)) * (2 * K.a * (K.m * (2 * K.r + K.τ * (4 * K.r * K.q))))

/-- The slope of the mirror pulses of a pair. -/
def mirrorAll : ℝ := K.σ * (2 * K.a * (K.m * (2 * K.r + K.τ * (4 * K.r * K.q))))

/-- The slope of the splitting pulses of a pair. -/
def splitAll : ℝ := (K.ρ₁ - K.ρ₀) * (2 * K.a * (K.m * (2 * K.r + K.τ * (4 * K.r * K.q))))

/-- **What a finite flight adds to the error of lasers that are near ideal**, for a pair with `J` states, a flight of the time `t`, and a wave that changes by `lam` over a momentum `1/t`. `d` is how far the wave is from its final momenta when the pulses begin. -/
noncomputable def nearCost (J : ℕ) (t lam d : ℝ) : ℝ :=
  4 * d + 8 * K.a * (√J + 6) * (K.σ + 4 * (K.ρ₁ - K.ρ₀)) * placeRate K.m K.n K.r K.N (K.V + 4 * K.r * K.q * K.N) K.τ K.slopeAll t lam

end FlightNumbers

section Whole

variable [DecidableEq ρ₁] [DecidableEq ρ₂]

/-- **One pulse of a pair**, as in `pulse_close_le`, with the slopes of its matrices. The strengths that act on or from one state add up to at most `2a`. -/
theorem pair_pulse_le {L : Lasers ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) (Both Space3 Space3)} {L₀ : Lasers (Fin 2 × Fin 2) (Both Space3 Space3)} {A B : ℝ} (hL : L.Regular A B) (hL₀ : L₀.Regular A B) (hA : 0 ≤ A) (hH : L.Hermitian) (hH₀ : L₀.Hermitian)
    {v : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Both Space3 Space3 → Both Space3 Space3} {v₀ : Fin 2 × Fin 2 → Both Space3 Space3 → Both Space3 Space3} {a m n r w : ℝ} (a0 : 0 ≤ a) (m0 : 0 ≤ m) (w0 : 0 ≤ w)
    (hR : L.Rated v a m n r) (hR₀ : L₀.Rated v₀ a m n r) (col : ∀ k s, ∑ i, ‖L.strength i k s‖ ≤ a) (col₀ : ∀ k s, ∑ i, ‖L₀.strength i k s‖ ≤ a) (kick : ∀ i k κ κ', |(L.energy i κ - L.energy k κ) - (L.energy i κ' - L.energy k κ')| ≤ w * ‖κ - κ'‖)
    (kick₀ : ∀ i k κ κ', |(L₀.energy i κ - L₀.energy k κ) - (L₀.energy i κ' - L₀.energy k κ')| ≤ w * ‖κ - κ'‖) {T τ : ℝ} (hT : 0 < T) (hτ : τ ≤ T) {β : Type*} [Fintype β]
    {Θ : β → Both Space3 Space3 → ℝ} (cΘ : ∀ b, Measurable (Θ b)) {u : β → Both Space3 Space3 → Both Space3 Space3} (cu : ∀ b, Measurable (u b)) (hu : ∀ b κ κ', ‖u b κ - u b κ'‖ ≤ 2 * r * ‖κ - κ'‖)
    (hΘ : ∀ b η κ, |Θ b κ - Θ b (κ - T⁻¹ • η) - ⟪η, u b κ⟫_ℝ| ≤ r * ‖η‖ ^ 2 / T) {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁) (hs' : ∀ s ∈ Icc s₀ s₁, |s| ≤ τ) {W : β → ℝ → Both Space3 Space3 → Matrix _ _ ℂ}
    (hW : ∀ b, L.Turns (u b) s₀ s₁ (W b)) (W0 : ∀ b κ, W b s₀ κ = 1) {W₀ : β → ℝ → Both Space3 Space3 → Matrix _ _ ℂ} (hW₀ : ∀ b, L₀.Turns (u b) s₀ s₁ (W₀ b)) (W0' : ∀ b κ, W₀ b s₀ κ = 1)
    {i : β → Fin 2 × Fin 2} {G : β → Packet (Both Space3 Space3)} {D : Set (Both Space3 Space3)} (hG : ∀ b, ∀ᵐ κ, κ ∉ D → G b κ = 0) {z : ℝ} (z0 : 0 ≤ z) {γ : ℂ} (hγ : ‖γ‖ = 1)
    (near : ∀ b, ∀ κ ∈ D, ‖(WithLp.toLp 2 fun j => W b s₁ κ j (rung₂ (i b)) - γ * liftRung (W₀ b s₁ κ) (i b) j : EuclideanSpace ℂ ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)))‖ ≤ z)
    {N lam V : ℝ} (hN : ∀ b, ‖G b‖ ≤ N) (hx : ∀ b, Steady T lam (G b)) (hV : ∀ b k, Spread (v k) V (G b)) (hV₀ : ∀ b k, Spread (v₀ k) V (G b))
    {y : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} (hy : L.Moves T s₀ s₁ y) {y₀ : ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)}
    (hy₀ : L₀.Moves T s₀ s₁ y₀) (start : y s₀ = extend (y₀ s₀)) {d : ℝ} (start₀ : sizeOf₂ (y₀ s₀ - branchSum Θ fun b => Pi.single (i b) (G b)) ≤ d) :
    (∀ b, Sloped (W₀ b) s₀ s₁ ((s₁ - s₀) * (a * (m * (2 * r + τ * w))))) ∧
    sizeOf₂ (y₀ s₁ - branchSum Θ fun b => turned (W₀ b s₁) (Pi.single (i b) (G b))) ≤ d + (s₁ - s₀) * (2 * (Fintype.card β * (a * placeRate m n r N V τ ((s₁ - s₀) * (a * (m * (2 * r + τ * w)))) T lam))) ∧
    sizeOf₂ (y s₁ - γ • extend (y₀ s₁)) ≤ z * ∑ b, ‖G b‖ +
      (2 * d + (s₁ - s₀) * ((√(Fintype.card ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂))) + 2) * (Fintype.card β * (a * placeRate m n r N V τ ((s₁ - s₀) * (a * (m * (2 * r + τ * w)))) T lam)))) := by
  have r2 : 0 ≤ 2 * r := by linarith [hR.r_nonneg]
  have g := fun b => (hW b).sloped_all hH (W0 b) hs a0 m0 hR.row col hR.waves r2 (hu b) w0 kick hs'
  have g₀ := fun b => (hW₀ b).sloped_all hH₀ (W0' b) hs a0 m0 hR₀.row col₀ hR₀.waves r2 (hu b) w0 kick₀ hs'
  exact ⟨g₀, pulse_close_le hL hL₀ hA hH hH₀ hR hR₀ hT hτ cΘ cu hΘ hs hs' hW W0 hW₀ W0' g g₀ hG z0 hγ near hN hx hV hV₀ hy hy₀ start start₀⟩

variable {A₁ A₂ : FlyingAtom} {B₁ B₂ : ℝ} {k₁ : AtomLasers A₁ ρ₁ Unit B₁} {k₂ : AtomLasers A₂ ρ₂ Unit B₂} {K : FlightNumbers}

/-- The lasers of a pair, with the velocities in all states. -/
lemma FlightNumbers.Cover.pair (h₁ : K.Cover k₁ ()) (h₂ : K.Cover k₂ ()) (r0 : 0 ≤ K.r) (q0 : 0 ≤ K.q) (r₁ : A₁.c ≤ K.r) (r₂ : A₂.c ≤ K.r) :
    ∃ v : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Both Space3 Space3 → Both Space3 Space3, (pairLasers (k₁.mirror ()) (k₂.mirror ())).Rated v (K.a + K.a) K.m K.n K.r ∧
      (∀ φ₁ φ₂, (pairLasers (k₁.split () φ₁) (k₂.split () φ₂)).Rated v (K.a + K.a) K.m K.n K.r) ∧
      ∀ {f : Packet (Both Space3 Space3)} {N V : ℝ}, ‖f‖ ≤ N → Spread (pairVelocity A₁ A₂ 0) V f → ∀ j, Spread (v j) (V + 4 * K.r * K.q * N) f := by
  obtain ⟨v₁, c₁, sv₁, nv₁⟩ := h₁.exists_velocity r0 q0 r₁
  obtain ⟨v₂, c₂, sv₂, nv₂⟩ := h₂.exists_velocity r0 q0 r₂
  refine ⟨fun j κ => WithLp.toLp 2 (v₁ j.1 κ.fst, v₂ j.2 κ.snd), pairLasers_rated (h₁.rated r0 c₁ sv₁).1 (h₂.rated r0 c₂ sv₂).1, fun φ₁ φ₂ => pairLasers_rated ((h₁.rated r0 c₁ sv₁).2 φ₁) ((h₂.rated r0 c₂ sv₂).2 φ₂), fun {f N V} hf h j => ?_⟩
  refine (h.larger (s := 2 * (2 * K.r * K.q)) (by positivity) fun κ => pair_faster (by positivity) (nv₁ _ _) (nv₂ _ _)).mono ?_
  have := mul_le_mul_of_nonneg_left hf (show 0 ≤ 2 * (2 * K.r * K.q) by positivity)
  linarith

omit [DecidableEq ρ₁] [DecidableEq ρ₂] in
/-- Common bounds for the lasers with all states and for ideal pulses. -/
lemma exists_common {ι : Type*} [Fintype ι] {L : Lasers ι (Both Space3 Space3)} {L₀ : Lasers (Fin 2 × Fin 2) (Both Space3 Space3)} {A B A' B' : ℝ} (h : L.Regular A B) (h' : L₀.Regular A' B') (A0 : 0 ≤ A) : ∃ Q X, 0 ≤ Q ∧ L.Regular Q X ∧ L₀.Regular Q X :=
  ⟨max A A', max B B', A0.trans (le_max_left _ _), h.mono (le_max_left _ _) (le_max_left _ _), h'.mono (le_max_right _ _) (le_max_right _ _)⟩

/-- The places of the parts of a pair before the second pulse. -/
lemma pair_places' (r₁ : A₁.c ≤ K.r) (r₂ : A₂.c ≤ K.r) (c : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) (κ κ' : Both Space3 Space3) :
    ‖pairVelocity A₁ A₂ c.1 κ - pairVelocity A₁ A₂ c.1 κ'‖ ≤ 2 * K.r * ‖κ - κ'‖ ∧
      ‖(1 / 2 : ℝ) • (pairVelocity A₁ A₂ c.1 κ + pairVelocity A₁ A₂ c.2 κ) - (1 / 2 : ℝ) • (pairVelocity A₁ A₂ c.1 κ' + pairVelocity A₁ A₂ c.2 κ')‖ ≤ 2 * K.r * ‖κ - κ'‖ := by
  have place : ∀ c κ κ', ‖pairVelocity A₁ A₂ c κ - pairVelocity A₁ A₂ c κ'‖ ≤ 2 * K.r * ‖κ - κ'‖ := fun c κ κ' => pair_places r₁ r₂ (by
    simp only [pairVelocity, ← WithLp.toLp_sub, Prod.mk_sub_mk, FlyingAtom.velocity_sub])
  refine ⟨place _ _ _, ?_⟩
  have e : (1 / 2 : ℝ) • (pairVelocity A₁ A₂ c.1 κ + pairVelocity A₁ A₂ c.2 κ) - (1 / 2 : ℝ) • (pairVelocity A₁ A₂ c.1 κ' + pairVelocity A₁ A₂ c.2 κ') =
      (1 / 2 : ℝ) • ((pairVelocity A₁ A₂ c.1 κ - pairVelocity A₁ A₂ c.1 κ') + (pairVelocity A₁ A₂ c.2 κ - pairVelocity A₁ A₂ c.2 κ')) := by module
  rw [e, norm_smul, Real.norm_of_nonneg (by norm_num)]
  linarith [norm_add_le (pairVelocity A₁ A₂ c.1 κ - pairVelocity A₁ A₂ c.1 κ') (pairVelocity A₁ A₂ c.2 κ - pairVelocity A₁ A₂ c.2 κ'), place c.1 κ κ', place c.2 κ κ']

/-- **The mirror pulses**, after a flight of the time `t`. The first part is for ideal pulses, up to the start of the splitting pulses. -/
theorem near_first_le (b₁ : K.Bound A₁) (b₂ : K.Bound A₂) (o : K.Ordered) (h₁ : K.Cover k₁ ()) (h₂ : K.Cover k₂ ()) {D₁ D₂ : Set Space3} {z₁ z₂ : ℝ} (z0 : 0 ≤ z₁ + z₂) {γ₁ γ₂ : ℂ} (g₁ : ‖γ₁‖ = 1) (g₂ : ‖γ₂‖ = 1)
    (m₁ : ∀ a, NearIdeal (k₁.mirror ()) (A₁.mirrorTurn a) (A₁.velocity a) 0 K.σ D₁ a γ₁ z₁) (m₂ : ∀ a, NearIdeal (k₂.mirror ()) (A₂.mirrorTurn a) (A₂.velocity a) 0 K.σ D₂ a γ₂ z₂)
    {t lam e d φ₁ φ₂ : ℝ} (ht : 0 < t) (hτ : K.τ ≤ t) {D : Set (Both Space3 Space3)} {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (hf : K.Wave A₁ A₂ D t lam e f)
    (off : ∀ i, ∀ᵐ κ : Both Space3 Space3, ¬(κ.fst ∈ D₁ ∧ κ.snd ∈ D₂) → f i κ = 0) {a₂ b₂' : ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (h : PairFlight A₁ A₂ t K.σ K.ρ₀ K.ρ₁ φ₁ φ₂ a₂ b₂')
    (start : sizeOf₂ (a₂ 0 - fun i => mult (fun κ => ph (-(t * (pairMirror A₁ A₂).energy i κ))) (f i)) ≤ d)
    {a : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} (ha : (pairLasers (k₁.mirror ()) (k₂.mirror ())).Moves t 0 K.σ a) (h0 : a 0 = extend (a₂ 0)) :
    (∀ c, Sloped (pairMirrorTurn A₁ A₂ c) 0 K.σ K.mirrorAll) ∧
    sizeOf₂ (b₂' K.ρ₀ - branchSum (fun (c : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) κ => t * ((pairMirror A₁ A₂).energy c.1 κ + (pairMirror A₁ A₂).energy c.2 κ)) fun c => Pi.single c.2 (mult (fun κ => pairMirrorTurn A₁ A₂ c.1 K.σ κ c.2 c.1) (f c.1))) ≤
        d + K.σ * (16 * K.a * placeRate K.m K.n K.r K.N (K.V + 4 * K.r * K.q * K.N) K.τ K.mirrorAll t lam) ∧
    sizeOf₂ (a K.σ - (γ₁ * γ₂) • extend (a₂ K.σ)) ≤ (z₁ + z₂) * ∑ b, ‖f b‖ +
        (2 * d + K.σ * ((√(Fintype.card ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂))) + 2) * (8 * K.a * placeRate K.m K.n K.r K.N (K.V + 4 * K.r * K.q * K.N) K.τ K.mirrorAll t lam))) := by
  obtain ⟨a0, m0, n0, r0, σ0, st, sl⟩ := FlightNumbers.Bound.signs b₁ o
  have q0 : 0 ≤ K.q := (norm_nonneg _).trans b₁.kick_le
  have l0 : 0 ≤ lam := (hf.steady 0).nonneg
  have N0 : 0 ≤ K.N := (norm_nonneg _).trans (hf.size 0)
  have VV : K.V ≤ K.V + 4 * K.r * K.q * K.N := by have : 0 ≤ 4 * K.r * K.q * K.N := by positivity
                                                  linarith
  obtain ⟨v, vM, vS, sp⟩ := h₁.pair h₂ r0 q0 b₁.c_le b₂.c_le
  have s1 : ∀ s ∈ Icc 0 K.σ, |s| ≤ K.τ := fun s hs => by rw [abs_of_nonneg hs.1]; exact hs.2.trans o.σ_le
  obtain ⟨M₁, p₁, -⟩ := k₁.one () φ₁
  obtain ⟨M₂, p₂, -⟩ := k₂.one () φ₂
  have S1 := sound_pair p₁ p₂
  have H1 : (pairMirror A₁ A₂).Hermitian := pairLasers_hermitian (beam_hermitian _ _ _ _ _) (beam_hermitian _ _ _ _ _)
  obtain ⟨Q, X, Q0, P1, P1'⟩ := exists_common S1.regular (pairLasers_regular a0 (FlyingAtom.regular b₁ φ₁).1 (FlyingAtom.regular b₂ φ₂).1) S1.nonneg
  have T1' : (pairMirror A₁ A₂).Rated (pairVelocity A₁ A₂) _ _ _ _ := pairLasers_rated (FlyingAtom.mirror_rated b₁) (FlyingAtom.mirror_rated b₂)
  have kM := pair_kick (L₁ := k₁.mirror ()) (L₂ := k₂.mirror ()) (w := 2 * K.r * K.q) (by positivity) (by rw [k₁.mirror_energy]; exact h₁.kick) (by rw [k₂.mirror_energy]; exact h₂.kick)
  have kM' := pair_kick (L₁ := A₁.mirrorLaser) (L₂ := A₂.mirrorLaser) (w := 2 * K.r * K.q) (by positivity) (FlyingAtom.detuning_slope b₁) (FlyingAtom.detuning_slope b₂)
  have cM : ∀ j s, ∑ i, ‖(pairMirror A₁ A₂).strength i j s‖ ≤ K.a + K.a := pairLasers_col (beam_col _ _ _ _ _ b₁.mirror_le) (beam_col _ _ _ _ _ b₂.mirror_le)
  have mE := fun i => (P1'.energy i).measurable
  have R := T1'.slopes
  choose W tW W0 cW using fun a : Fin 2 × Fin 2 => (m₁ a.1).pair σ0 (m₂ a.2) p₂.hermitian p₁.diag p₂.diag (A₁.mirror_turns a.1 0 K.σ) (fun κ => beamMatrix_start _ le_rfl κ) (beam_hermitian _ _ _ _ _) g₁
  have k1 := pair_pulse_le (β := Fin 2 × Fin 2) P1 P1' Q0 S1.hermitian H1 (a := K.a + K.a) (w := 2 * (2 * K.r * K.q)) (by positivity) m0 (by positivity) vM T1' (pairLasers_col h₁.mirror_col h₂.mirror_col) cM kM kM' ht hτ (Θ := fun a κ => t * (pairMirror A₁ A₂).energy a κ) (fun a => (mE a).const_mul _) R.meas (fun a κ κ' => (pair_places' b₁.c_le b₂.c_le (a, a) κ κ').1) (fun a η κ => by
      have h := R.slope a (t⁻¹ • η) κ
      rw [real_inner_smul_left, norm_smul, Real.norm_of_nonneg (by positivity)] at h
      have e : t * (pairMirror A₁ A₂).energy a κ - t * (pairMirror A₁ A₂).energy a (κ - t⁻¹ • η) - ⟪η, pairVelocity A₁ A₂ a κ⟫_ℝ =
        t * ((pairMirror A₁ A₂).energy a κ - (pairMirror A₁ A₂).energy a (κ - t⁻¹ • η) - t⁻¹ * ⟪η, pairVelocity A₁ A₂ a κ⟫_ℝ) := by field_simp
      rw [e, abs_mul, abs_of_pos ht]
      refine (mul_le_mul_of_nonneg_left h ht.le).trans_eq ?_
      field_simp) σ0 s1 tW W0 (fun a => pairMirror_turns a 0 K.σ) pairMirrorTurn_start (i := id) (G := f) (D := {κ | κ.fst ∈ D₁ ∧ κ.snd ∈ D₂}) off z0 (γ := γ₁ * γ₂) (by rw [norm_mul, g₁, g₂, one_mul])
    (fun a κ hκ => cW a κ hκ.1 hκ.2) hf.size hf.steady (fun i => sp (hf.size i) (hf.spread i 0)) (fun i k => (hf.spread i k).mono VV) ha h.mirror h0 (d := d) (by
      refine le_trans (le_of_eq ?_) start
      congr 2
      funext i
      simp only [branchSum, id]
      rw [Finset.sum_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk.symm, map_zero]) (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same])
  have eℓ : (K.σ - 0) * ((K.a + K.a) * (K.m * (2 * K.r + K.τ * (2 * (2 * K.r * K.q))))) = K.mirrorAll := by rw [FlightNumbers.mirrorAll]; ring
  rw [eℓ] at k1
  obtain ⟨slope, first, near⟩ := k1
  have c1 : ((Fintype.card (Fin 2 × Fin 2) : ℕ) : ℝ) = 4 := by norm_num
  rw [c1] at first near
  refine ⟨slope, ?_, near.trans (le_of_eq (by ring))⟩
  exact (sizeOf₂_after_first mE (W := fun a => pairMirrorTurn A₁ A₂ a K.σ) f (a₂ K.σ) (b₂' K.ρ₀) h.flight).le.trans (first.trans (le_of_eq (by ring)))

omit [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂] in
/-- The phase of a part of the pair at the second pulse gives its place there. -/
lemma split_phase {r t : ℝ} (R : (pairMirror A₁ A₂).Slopes (pairVelocity A₁ A₂) r) (ht : 0 < t) (c : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) (η κ : Both Space3 Space3) :
    |t * ((pairMirror A₁ A₂).energy c.1 κ + (pairMirror A₁ A₂).energy c.2 κ) - t * ((pairMirror A₁ A₂).energy c.1 (κ - (2 * t)⁻¹ • η) + (pairMirror A₁ A₂).energy c.2 (κ - (2 * t)⁻¹ • η)) -
      ⟪η, (1 / 2 : ℝ) • (pairVelocity A₁ A₂ c.1 κ + pairVelocity A₁ A₂ c.2 κ)⟫_ℝ| ≤ r * ‖η‖ ^ 2 / (2 * t) := by
  have h1 := R.slope c.1 ((2 * t)⁻¹ • η) κ
  have h2 := R.slope c.2 ((2 * t)⁻¹ • η) κ
  rw [real_inner_smul_left, norm_smul, Real.norm_of_nonneg (by positivity)] at h1 h2
  have e : t * ((pairMirror A₁ A₂).energy c.1 κ + (pairMirror A₁ A₂).energy c.2 κ) - t * ((pairMirror A₁ A₂).energy c.1 (κ - (2 * t)⁻¹ • η) + (pairMirror A₁ A₂).energy c.2 (κ - (2 * t)⁻¹ • η)) -
      ⟪η, (1 / 2 : ℝ) • (pairVelocity A₁ A₂ c.1 κ + pairVelocity A₁ A₂ c.2 κ)⟫_ℝ =
      t * (((pairMirror A₁ A₂).energy c.1 κ - (pairMirror A₁ A₂).energy c.1 (κ - (2 * t)⁻¹ • η) - (2 * t)⁻¹ * ⟪η, pairVelocity A₁ A₂ c.1 κ⟫_ℝ) +
        ((pairMirror A₁ A₂).energy c.2 κ - (pairMirror A₁ A₂).energy c.2 (κ - (2 * t)⁻¹ • η) - (2 * t)⁻¹ * ⟪η, pairVelocity A₁ A₂ c.2 κ⟫_ℝ)) := by
    rw [inner_smul_right, inner_add_right]; field_simp; ring
  rw [e, abs_mul, abs_of_pos ht]
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h1 h2)) ht.le).trans_eq ?_
  field_simp; ring

/-- What the splitting pulses need: the lasers with all states and the ideal ones, side by side. -/
lemma split_lasers (b₁ : K.Bound A₁) (b₂ : K.Bound A₂) (o : K.Ordered) (h₁ : K.Cover k₁ ()) (h₂ : K.Cover k₂ ()) (φ₁ φ₂ : ℝ) :
    ∃ (Q X : ℝ) (v : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Both Space3 Space3 → Both Space3 Space3), (0 ≤ Q ∧ (pairLasers (k₁.split () φ₁) (k₂.split () φ₂)).Regular Q X ∧ (pairSplit A₁ A₂ φ₁ φ₂).Regular Q X) ∧
      ((pairLasers (k₁.split () φ₁) (k₂.split () φ₂)).Hermitian ∧ (pairSplit A₁ A₂ φ₁ φ₂).Hermitian) ∧
      ((pairLasers (k₁.split () φ₁) (k₂.split () φ₂)).Rated v (K.a + K.a) K.m K.n K.r ∧ (pairSplit A₁ A₂ φ₁ φ₂).Rated (pairVelocity A₁ A₂) (K.a + K.a) K.m K.n K.r) ∧
      ((∀ j s, ∑ i, ‖(pairLasers (k₁.split () φ₁) (k₂.split () φ₂)).strength i j s‖ ≤ K.a + K.a) ∧ ∀ j s, ∑ i, ‖(pairSplit A₁ A₂ φ₁ φ₂).strength i j s‖ ≤ K.a + K.a) ∧
      ((∀ i j κ κ', |((pairLasers (k₁.split () φ₁) (k₂.split () φ₂)).energy i κ - (pairLasers (k₁.split () φ₁) (k₂.split () φ₂)).energy j κ) - ((pairLasers (k₁.split () φ₁) (k₂.split () φ₂)).energy i κ' - (pairLasers (k₁.split () φ₁) (k₂.split () φ₂)).energy j κ')| ≤ 2 * (2 * K.r * K.q) * ‖κ - κ'‖) ∧
        ∀ i j κ κ', |((pairSplit A₁ A₂ φ₁ φ₂).energy i κ - (pairSplit A₁ A₂ φ₁ φ₂).energy j κ) - ((pairSplit A₁ A₂ φ₁ φ₂).energy i κ' - (pairSplit A₁ A₂ φ₁ φ₂).energy j κ')| ≤ 2 * (2 * K.r * K.q) * ‖κ - κ'‖) ∧
      ∀ {f : Packet (Both Space3 Space3)} {N V : ℝ}, ‖f‖ ≤ N → Spread (pairVelocity A₁ A₂ 0) V f → ∀ j, Spread (v j) (V + 4 * K.r * K.q * N) f := by
  obtain ⟨a0, m0, n0, r0, σ0, st, sl⟩ := FlightNumbers.Bound.signs b₁ o
  have q0 : 0 ≤ K.q := (norm_nonneg _).trans b₁.kick_le
  obtain ⟨v, vM, vS, sp⟩ := h₁.pair h₂ r0 q0 b₁.c_le b₂.c_le
  obtain ⟨M₁, -, q₁⟩ := k₁.one () φ₁
  obtain ⟨M₂, -, q₂⟩ := k₂.one () φ₂
  have S2 := sound_pair q₁ q₂
  have H2 : (pairSplit A₁ A₂ φ₁ φ₂).Hermitian := pairLasers_hermitian (beam_hermitian _ _ _ _ _) (beam_hermitian _ _ _ _ _)
  obtain ⟨Q, X, Q0, P2, P2'⟩ := exists_common S2.regular (pairLasers_regular a0 (FlyingAtom.regular b₁ φ₁).2 (FlyingAtom.regular b₂ φ₂).2) S2.nonneg
  have T2' : (pairSplit A₁ A₂ φ₁ φ₂).Rated (pairVelocity A₁ A₂) _ _ _ _ := pairLasers_rated (FlyingAtom.split_rated b₁ φ₁) (FlyingAtom.split_rated b₂ φ₂)
  have kS := pair_kick (L₁ := k₁.split () φ₁) (L₂ := k₂.split () φ₂) (w := 2 * K.r * K.q) (by positivity) (by rw [k₁.split_energy]; exact h₁.kick) (by rw [k₂.split_energy]; exact h₂.kick)
  have kS' := pair_kick (L₁ := A₁.splitLaser φ₁) (L₂ := A₂.splitLaser φ₂) (w := 2 * K.r * K.q) (by positivity) (FlyingAtom.detuning_slope b₁) (FlyingAtom.detuning_slope b₂)
  have cS : ∀ j s, ∑ i, ‖(pairSplit A₁ A₂ φ₁ φ₂).strength i j s‖ ≤ K.a + K.a := pairLasers_col (beam_col _ _ _ _ _ b₁.split_le) (beam_col _ _ _ _ _ b₂.split_le)
  exact ⟨Q, X, v, ⟨Q0, P2, P2'⟩, ⟨S2.hermitian, H2⟩, ⟨vS φ₁ φ₂, T2'⟩, ⟨pairLasers_col (h₁.split_col φ₁) (h₂.split_col φ₂), cS⟩, ⟨kS, kS'⟩, sp⟩

/-- What the splitting pulses do to each part of the pair. -/
lemma split_near (b₁ : K.Bound A₁) (o : K.Ordered) {D₁ D₂ : Set Space3} {w₁ w₂ : ℝ} {η₁ η₂ : ℂ} (e₁ : ‖η₁‖ = 1) {φ₁ φ₂ : ℝ}
    (s₁ : ∀ c : Fin 2 × Fin 2, NearIdeal (k₁.split () φ₁) (A₁.splitTurn φ₁ c) (fun κ => (1 / 2 : ℝ) • (A₁.velocity c.1 κ + A₁.velocity c.2 κ)) K.ρ₀ K.ρ₁ D₁ c.2 η₁ w₁)
    (s₂ : ∀ c : Fin 2 × Fin 2, NearIdeal (k₂.split () φ₂) (A₂.splitTurn φ₂ c) (fun κ => (1 / 2 : ℝ) • (A₂.velocity c.1 κ + A₂.velocity c.2 κ)) K.ρ₀ K.ρ₁ D₂ c.2 η₂ w₂) :
    ∃ U : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) → ℝ → Both Space3 Space3 → Matrix ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ℂ,
      (∀ c, (pairLasers (k₁.split () φ₁) (k₂.split () φ₂)).Turns (fun κ => (1 / 2 : ℝ) • (pairVelocity A₁ A₂ c.1 κ + pairVelocity A₁ A₂ c.2 κ)) K.ρ₀ K.ρ₁ (U c)) ∧ (∀ c κ, U c K.ρ₀ κ = 1) ∧
      ∀ c, ∀ κ ∈ {κ : Both Space3 Space3 | κ.fst ∈ D₁ ∧ κ.snd ∈ D₂}, ‖(WithLp.toLp 2 fun j => U c K.ρ₁ κ j (rung₂ c.2) - η₁ * η₂ * liftRung (pairSplitTurn A₁ A₂ φ₁ φ₂ c K.ρ₁ κ) c.2 j : EuclideanSpace ℂ ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)))‖ ≤ w₁ + w₂ := by
  obtain ⟨M₁, -, q₁⟩ := k₁.one () φ₁
  obtain ⟨M₂, -, q₂⟩ := k₂.one () φ₂
  choose U tU U0 cU using fun c : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) => (s₁ (c.1.1, c.2.1)).pair (a := c.2) o.ρ_le (s₂ (c.1.2, c.2.2)) q₂.hermitian q₁.diag q₂.diag (A₁.split_turns φ₁ (c.1.1, c.2.1) K.ρ₀ K.ρ₁)
    (fun κ => beamMatrix_start _ b₁.split_start κ) (beam_hermitian _ _ _ _ _) e₁
  exact ⟨U, tU, U0, fun c κ hκ => cU c κ hκ.1 hκ.2⟩

/-- **The splitting pulses**, after the second flight, for any parts `g` of the pair. A part has gone through one state for each pulse. -/
theorem near_split_le (b₁ : K.Bound A₁) (b₂ : K.Bound A₂) (o : K.Ordered) (h₁ : K.Cover k₁ ()) (h₂ : K.Cover k₂ ()) {D₁ D₂ : Set Space3} {w₁ w₂ : ℝ} (w0 : 0 ≤ w₁ + w₂) {η₁ η₂ : ℂ} (e₁ : ‖η₁‖ = 1) (e₂ : ‖η₂‖ = 1) {t lam d φ₁ φ₂ : ℝ}
    (s₁ : ∀ c : Fin 2 × Fin 2, NearIdeal (k₁.split () φ₁) (A₁.splitTurn φ₁ c) (fun κ => (1 / 2 : ℝ) • (A₁.velocity c.1 κ + A₁.velocity c.2 κ)) K.ρ₀ K.ρ₁ D₁ c.2 η₁ w₁)
    (s₂ : ∀ c : Fin 2 × Fin 2, NearIdeal (k₂.split () φ₂) (A₂.splitTurn φ₂ c) (fun κ => (1 / 2 : ℝ) • (A₂.velocity c.1 κ + A₂.velocity c.2 κ)) K.ρ₀ K.ρ₁ D₂ c.2 η₂ w₂)
    (ht : 0 < t) (hτ : K.τ ≤ t) {g : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) → Packet (Both Space3 Space3)} (gN : ∀ c, ‖g c‖ ≤ K.N) (gD : ∀ c, ∀ᵐ κ : Both Space3 Space3, ¬(κ.fst ∈ D₁ ∧ κ.snd ∈ D₂) → g c κ = 0) (gS : ∀ c, Steady (2 * t) lam (g c))
    (gV : ∀ c k, Spread (pairVelocity A₁ A₂ k) K.V (g c)) {b₂' : ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (h : (pairSplit A₁ A₂ φ₁ φ₂).Moves (2 * t) K.ρ₀ K.ρ₁ b₂')
    (start : sizeOf₂ (b₂' K.ρ₀ - branchSum (fun (c : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) κ => t * ((pairMirror A₁ A₂).energy c.1 κ + (pairMirror A₁ A₂).energy c.2 κ)) fun c => Pi.single c.2 (g c)) ≤ d)
    {b' : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} (mb' : (pairLasers (k₁.split () φ₁) (k₂.split () φ₂)).Moves (2 * t) K.ρ₀ K.ρ₁ b') (b0' : b' K.ρ₀ = extend (b₂' K.ρ₀)) :
    0 ≤ K.splitAll ∧
    sizeOf₂ (b₂' K.ρ₁ - branchSum (fun (c : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) κ => t * ((pairMirror A₁ A₂).energy c.1 κ + (pairMirror A₁ A₂).energy c.2 κ)) fun c => turned (pairSplitTurn A₁ A₂ φ₁ φ₂ c K.ρ₁) (Pi.single c.2 (g c))) ≤
      d + (K.ρ₁ - K.ρ₀) * (64 * K.a * placeRate K.m K.n K.r K.N (K.V + 4 * K.r * K.q * K.N) K.τ K.splitAll (2 * t) lam) ∧
    sizeOf₂ (b' K.ρ₁ - (η₁ * η₂) • extend (b₂' K.ρ₁)) ≤ (w₁ + w₂) * ∑ c, ‖g c‖ + (2 * d + (K.ρ₁ - K.ρ₀) * ((√(Fintype.card ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂))) + 2) *
      (32 * K.a * placeRate K.m K.n K.r K.N (K.V + 4 * K.r * K.q * K.N) K.τ K.splitAll (2 * t) lam))) := by
  obtain ⟨a0, m0, n0, r0, σ0, st, sl⟩ := FlightNumbers.Bound.signs b₁ o
  have q0 : 0 ≤ K.q := (norm_nonneg _).trans b₁.kick_le
  have N0 : 0 ≤ K.N := (norm_nonneg _).trans (gN 0)
  have VV : K.V ≤ K.V + 4 * K.r * K.q * K.N := by have : 0 ≤ 4 * K.r * K.q * K.N := by positivity
                                                  linarith
  obtain ⟨Q, X, v, ⟨Q0, P2, P2'⟩, ⟨HL, H2⟩, ⟨vS, T2'⟩, ⟨cL, cS⟩, ⟨kS, kS'⟩, sp⟩ := split_lasers b₁ b₂ o h₁ h₂ φ₁ φ₂
  have s2 : ∀ s ∈ Icc K.ρ₀ K.ρ₁, |s| ≤ K.τ := fun s hs => by rw [abs_of_nonneg (o.ρ₀_nonneg.trans hs.1)]; exact hs.2.trans o.ρ₁_le
  have R := (show (pairMirror A₁ A₂).Rated (pairVelocity A₁ A₂) _ _ _ _ from pairLasers_rated (FlyingAtom.mirror_rated b₁) (FlyingAtom.mirror_rated b₂)).slopes
  have mE : ∀ i, Measurable ((pairMirror A₁ A₂).energy i) := fun i => (P2'.energy i).measurable
  obtain ⟨U, tU, U0, cU⟩ := split_near b₁ o e₁ s₁ s₂
  have k2 := (pair_pulse_le (β := (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) P2 P2' Q0 HL H2 (a := K.a + K.a) (w := 2 * (2 * K.r * K.q)) (by positivity) m0 (by positivity) vS T2' cL cS kS kS' (T := 2 * t) (by positivity) (hτ.trans (by linarith)) (Θ := fun c κ => t * ((pairMirror A₁ A₂).energy c.1 κ + (pairMirror A₁ A₂).energy c.2 κ))
    (fun c => ((mE c.1).add (mE c.2)).const_mul _) (u := fun c κ => (1 / 2 : ℝ) • (pairVelocity A₁ A₂ c.1 κ + pairVelocity A₁ A₂ c.2 κ)) (fun c => ((R.meas c.1).add (R.meas c.2)).const_smul (1 / 2 : ℝ)) (fun c κ κ' => (pair_places' b₁.c_le b₂.c_le c κ κ').2) (split_phase R ht) o.ρ_le s2 tU U0 (fun c => pairSplit_turns φ₁ φ₂ c K.ρ₀ K.ρ₁) (pairSplitTurn_start b₁.split_start b₂.split_start)
    (i := fun c => c.2) (G := g) (D := {κ | κ.fst ∈ D₁ ∧ κ.snd ∈ D₂}) gD w0 (γ := η₁ * η₂) (by rw [norm_mul, e₁, e₂, one_mul])
    cU gN gS (fun c => sp (gN c) (gV c 0)) (fun c k => (gV c k).mono VV) mb' h b0' (d := d) (by exact start))
  have eℓ : (K.ρ₁ - K.ρ₀) * ((K.a + K.a) * (K.m * (2 * K.r + K.τ * (2 * (2 * K.r * K.q))))) = K.splitAll := by rw [FlightNumbers.splitAll]; ring
  rw [eℓ] at k2
  obtain ⟨slope, first, near⟩ := k2
  have c2 : ((Fintype.card ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) : ℕ) : ℝ) = 16 := by norm_num
  rw [c2] at first near
  beta_reduce at first near
  refine ⟨(slope 0).nonneg, ?_, ?_⟩
  · linarith only [first]
  · linarith only [near]

/-- **The splitting pulses**, after the second flight. -/
theorem near_second_le (b₁ : K.Bound A₁) (b₂ : K.Bound A₂) (o : K.Ordered) (h₁ : K.Cover k₁ ()) (h₂ : K.Cover k₂ ()) {D₁ D₂ : Set Space3} {w₁ w₂ : ℝ} (w0 : 0 ≤ w₁ + w₂) {η₁ η₂ : ℂ} (e₁ : ‖η₁‖ = 1) (e₂ : ‖η₂‖ = 1) {t lam e d φ₁ φ₂ : ℝ}
    (s₁ : ∀ c : Fin 2 × Fin 2, NearIdeal (k₁.split () φ₁) (A₁.splitTurn φ₁ c) (fun κ => (1 / 2 : ℝ) • (A₁.velocity c.1 κ + A₁.velocity c.2 κ)) K.ρ₀ K.ρ₁ D₁ c.2 η₁ w₁)
    (s₂ : ∀ c : Fin 2 × Fin 2, NearIdeal (k₂.split () φ₂) (A₂.splitTurn φ₂ c) (fun κ => (1 / 2 : ℝ) • (A₂.velocity c.1 κ + A₂.velocity c.2 κ)) K.ρ₀ K.ρ₁ D₂ c.2 η₂ w₂)
    (ht : 0 < t) (hτ : K.τ ≤ t) {D : Set (Both Space3 Space3)} {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (hf : K.Wave A₁ A₂ D t lam e f)
    (off : ∀ i, ∀ᵐ κ : Both Space3 Space3, ¬(κ.fst ∈ D₁ ∧ κ.snd ∈ D₂) → f i κ = 0) (sm : ∀ c, Sloped (pairMirrorTurn A₁ A₂ c) 0 K.σ K.mirrorAll) {b₂' : ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (h : (pairSplit A₁ A₂ φ₁ φ₂).Moves (2 * t) K.ρ₀ K.ρ₁ b₂')
    (start : sizeOf₂ (b₂' K.ρ₀ - branchSum (fun (c : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) κ => t * ((pairMirror A₁ A₂).energy c.1 κ + (pairMirror A₁ A₂).energy c.2 κ)) fun c =>
      Pi.single c.2 (mult (fun κ => pairMirrorTurn A₁ A₂ c.1 K.σ κ c.2 c.1) (f c.1))) ≤ d)
    {b' : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} (mb' : (pairLasers (k₁.split () φ₁) (k₂.split () φ₂)).Moves (2 * t) K.ρ₀ K.ρ₁ b') (b0' : b' K.ρ₀ = extend (b₂' K.ρ₀)) :
    0 ≤ K.splitAll ∧ sizeOf₂ (b' K.ρ₁ - (η₁ * η₂) • extend (b₂' K.ρ₁)) ≤ 4 * (w₁ + w₂) * sizeOf₂ f + (2 * d + (K.ρ₁ - K.ρ₀) * ((√(Fintype.card ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂))) + 2) *
      (32 * K.a * placeRate K.m K.n K.r K.N (K.V + 4 * K.r * K.q * K.N) K.τ K.splitAll (2 * t) (lam + K.mirrorAll * K.N / (2 * t))))) := by
  obtain ⟨a0, m0, n0, r0, σ0, st, sl⟩ := FlightNumbers.Bound.signs b₁ o
  have l0 : 0 ≤ lam := (hf.steady 0).nonneg
  have N0 : 0 ≤ K.N := (norm_nonneg _).trans (hf.size 0)
  have H1 : (pairMirror A₁ A₂).Hermitian := pairLasers_hermitian (beam_hermitian _ _ _ _ _) (beam_hermitian _ _ _ _ _)
  -- the parts between the pulses
  obtain ⟨g, hg⟩ : ∃ g : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) → Packet (Both Space3 Space3), g = fun c => mult (fun κ => pairMirrorTurn A₁ A₂ c.1 K.σ κ c.2 c.1) (f c.1) := ⟨_, rfl⟩
  have e1 : K.σ ∈ Icc 0 K.σ := right_mem_Icc.2 σ0
  have tm := fun c : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) => (pairMirror_turns (A₁ := A₁) (A₂ := A₂) c.1 0 K.σ).tame e1 c.2 c.1
  have le1 := fun (c : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) κ => (sm c.1).le_one _ e1 κ c.2 c.1
  have gN : ∀ c, ‖g c‖ ≤ K.N := fun c => by rw [hg]; exact ((norm_mult_le (tm c).meas (le1 c) _).trans_eq (one_mul _)).trans (hf.size c.1)
  have gD : ∀ c, ∀ᵐ κ, κ ∉ {κ : Both Space3 Space3 | κ.fst ∈ D₁ ∧ κ.snd ∈ D₂} → g c κ = 0 := fun c => by
    rw [hg]
    filter_upwards [off c.1, coeFn_mult (tm c) (f c.1)] with κ k1 k2 hκ
    rw [k2, k1 hκ, mul_zero]
  have sA : 0 ≤ K.mirrorAll := (sm 0).nonneg
  have gS : ∀ c, Steady (2 * t) (lam + K.mirrorAll * K.N / (2 * t)) (g c) := fun c => by
    have s0 : Steady (2 * t) lam (f c.1) := fun η => by
      have h := hf.steady c.1 ((1 / 2 : ℝ) • η)
      have e : t⁻¹ • (1 / 2 : ℝ) • η = (2 * t)⁻¹ • η := by rw [smul_smul]; congr 1; field_simp
      rw [e, norm_smul, Real.norm_of_nonneg (by norm_num)] at h
      exact h.trans (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg η]) l0)
    rw [hg]
    refine (s0.mult (by positivity) sA (tm c).meas (le1 c) fun κ κ' => (sm c.1).slope _ e1 κ κ' _ _).mono ?_
    have := hf.size c.1; gcongr
  obtain ⟨s, -, near⟩ := near_split_le b₁ b₂ o h₁ h₂ w0 e₁ e₂ s₁ s₂ ht hτ (g := g) gN gD gS (fun c k => by rw [hg]; exact (hf.spread c.1 k).mult (tm c).meas (le1 c)) h (d := d) (by rw [hg]; exact start) mb' b0'
  have x2 : ∑ c, ‖g c‖ ≤ 4 * sizeOf₂ f := by rw [hg]; exact sum_parts_le H1 σ0 (fun a => pairMirror_turns (A₁ := A₁) (A₂ := A₂) a 0 K.σ) pairMirrorTurn_start f
  refine ⟨s, ?_⟩
  have y5 := mul_le_mul_of_nonneg_left x2 w0
  linarith

/-- **Both pulses, after a flight of the time `t`.** Lasers that are near ideal take the pair where ideal pulses take it, up to `z₁`, `z₂`, `w₁`, `w₂` and up to a part that falls like `1/t`. -/
theorem near_flight_le (b₁ : K.Bound A₁) (b₂ : K.Bound A₂) (o : K.Ordered) (h₁ : K.Cover k₁ ()) (h₂ : K.Cover k₂ ()) {D₁ D₂ : Set Space3} {z₁ z₂ w₁ w₂ : ℝ} (z0 : 0 ≤ z₁ + z₂) (w0 : 0 ≤ w₁ + w₂)
    (i₁ : k₁.Ideal D₁ K.σ K.ρ₀ K.ρ₁ z₁ w₁) (i₂ : k₂.Ideal D₂ K.σ K.ρ₀ K.ρ₁ z₂ w₂) {t lam e d φ₁ φ₂ : ℝ} (ht : 0 < t) (hτ : K.τ ≤ t) {D : Set (Both Space3 Space3)} {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (hf : K.Wave A₁ A₂ D t lam e f)
    (off : ∀ i, ∀ᵐ κ : Both Space3 Space3, ¬(κ.fst ∈ D₁ ∧ κ.snd ∈ D₂) → f i κ = 0) {a₂ b₂' : ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (h : PairFlight A₁ A₂ t K.σ K.ρ₀ K.ρ₁ φ₁ φ₂ a₂ b₂')
    (start : sizeOf₂ (a₂ 0 - fun i => mult (fun κ => ph (-(t * (pairMirror A₁ A₂).energy i κ))) (f i)) ≤ d)
    {a b : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} (hab : k₁.Flight k₂ () () t K.σ K.ρ₀ K.ρ₁ φ₁ φ₂ a b) (h0 : a 0 = extend (a₂ 0)) :
    sizeOf₂ (b K.ρ₁ - (k₁.turn () φ₁ * k₂.turn () φ₂) • extend (b₂' K.ρ₁)) ≤
      (2 * (z₁ + z₂) + 4 * (w₁ + w₂)) * sizeOf₂ f + K.nearCost (Fintype.card ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂))) t lam d := by
  obtain ⟨a0, m0, n0, r0, σ0, st, sl⟩ := FlightNumbers.Bound.signs b₁ o
  have q0 : 0 ≤ K.q := (norm_nonneg _).trans b₁.kick_le
  have τ0 : 0 ≤ K.τ := σ0.trans o.σ_le
  have N0 : 0 ≤ K.N := (norm_nonneg _).trans (hf.size 0)
  have V0 : 0 ≤ K.V := (hf.spread 0 0).nonneg
  have l0 : 0 ≤ lam := (hf.steady 0).nonneg
  have R0 : 0 ≤ K.ρ₁ - K.ρ₀ := sub_nonneg.2 o.ρ_le
  obtain ⟨γ₁, η₁, g₁, e₁, t₁, m₁, s₁⟩ := i₁
  obtain ⟨γ₂, η₂, g₂, e₂, t₂, m₂, s₂⟩ := i₂
  obtain ⟨M₁, p₁, q₁⟩ := k₁.one () φ₁
  obtain ⟨M₂, p₂, q₂⟩ := k₂.one () φ₂
  have S1 := sound_pair p₁ p₂
  have S2 := sound_pair q₁ q₂
  obtain ⟨b', mb', b0'⟩ := Lasers.solvable S2.regular S2.switched (2 * t) o.ρ_le (extend (b₂' K.ρ₀))
  obtain ⟨sm, first, near₁⟩ := near_first_le b₁ b₂ o h₁ h₂ z0 g₁ g₂ m₁ m₂ ht hτ hf off h start hab.mirror h0
  obtain ⟨sB, near₂⟩ := near_second_le b₁ b₂ o h₁ h₂ w0 e₁ e₂ (s₁ φ₁) (s₂ φ₂) ht hτ hf off sm h.split first mb' b0'
  have sA : 0 ≤ K.mirrorAll := (sm 0).nonneg
  obtain ⟨P, hP⟩ : ∃ P, P = placeRate K.m K.n K.r K.N (K.V + 4 * K.r * K.q * K.N) K.τ K.slopeAll t lam := ⟨_, rfl⟩
  have V0' : 0 ≤ K.V + 4 * K.r * K.q * K.N := by positivity
  have add : K.mirrorAll + K.splitAll = K.slopeAll := by unfold FlightNumbers.mirrorAll FlightNumbers.splitAll FlightNumbers.slopeAll; ring
  have r1 : placeRate K.m K.n K.r K.N (K.V + 4 * K.r * K.q * K.N) K.τ K.mirrorAll t lam ≤ P := by
    rw [hP]; exact placeRate_mono (ℓ := 0) m0 n0 r0 N0 V0' τ0 sA ht le_rfl (by simp) (by linarith)
  have r2 : placeRate K.m K.n K.r K.N (K.V + 4 * K.r * K.q * K.N) K.τ K.splitAll (2 * t) (lam + K.mirrorAll * K.N / (2 * t)) ≤ P := by
    rw [hP]; exact placeRate_mono (ℓ := K.mirrorAll) m0 n0 r0 N0 V0' τ0 sB ht (by linarith) (by gcongr; linarith) add.le
  have x1 : ∑ b, ‖f b‖ ≤ 2 * sizeOf₂ f := sum_norm_le_card f (by norm_num) (by simp; norm_num)
  have fin := after_flight S2 o.ρ_le (fun i => (S1.regular.energy i).measurable) (fun a => by rw [k₁.mirror_energy]; exact k₁.energy_two a) (fun a => by rw [k₂.mirror_energy]; exact k₂.energy_two a) hab h mb' b0' (γ := γ₁ * γ₂) (η := η₁ * η₂)
    (by rw [norm_mul, g₁, g₂, one_mul])
  rw [show k₁.turn () φ₁ * k₂.turn () φ₂ = γ₁ * γ₂ * (η₁ * η₂) by rw [t₁, t₂]; ring]
  refine fin.trans ((add_le_add near₁ near₂).trans ?_)
  rw [FlightNumbers.nearCost, ← hP]
  obtain ⟨J, hJ⟩ : ∃ J, J = √((Fintype.card ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) : ℕ) : ℝ) := ⟨_, rfl⟩
  have J0 : 0 ≤ J := by rw [hJ]; exact Real.sqrt_nonneg _
  rw [← hJ]
  have y1 := mul_le_mul_of_nonneg_left r1 (show 0 ≤ K.σ * (J + 6) * (8 * K.a) by positivity)
  have y2 := mul_le_mul_of_nonneg_left r2 (show 0 ≤ (K.ρ₁ - K.ρ₀) * (J + 2) * (32 * K.a) by positivity)
  have P0 : 0 ≤ P := by rw [hP, placeRate]; have := sA; have : 0 ≤ K.slopeAll := by linarith
                        positivity
  have y3 : 0 ≤ (K.ρ₁ - K.ρ₀) * (128 * K.a) * P := by positivity
  have y4 := mul_le_mul_of_nonneg_left x1 z0
  linarith

end Whole

end PhyslibColdAtoms.Scattering
