/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.FlightTime
import PhyslibColdAtoms.Scattering.PathBounds
import PhyslibColdAtoms.Scattering.SlopesOfPulses

/-!
# Lasers that are near ideal, after a flight of a given time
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

end FlightNumbers.Cover

end PhyslibColdAtoms.Scattering
