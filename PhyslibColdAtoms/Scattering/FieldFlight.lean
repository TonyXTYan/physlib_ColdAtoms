/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.LightFlightTime

/-!
# Couplings that act on the flight between the pulses
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate ENNReal

/-! ## A. Couplings that are the same everywhere -/

section Same

variable {S ι : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S]

/-- **Couplings that are the same at all places.** They don't change the momentum of the atom. -/
def Lasers.Everywhere (L : Lasers ι S) : Prop := ∀ i j, ∃ c : ℂ, ∀ v, L.profile i j v = c

/-- A constant function of the place is a number. -/
lemma atPlace_const (c : ℂ) (T : ℝ) (f : Packet S) : atPlace (fun _ : S => c) T f = c • f := by
  rw [atPlace_apply, mult_const, map_smul, LinearIsometryEquiv.symm_apply_apply]

variable [Fintype ι] [DecidableEq ι] {L : Lasers ι S} {A B : ℝ} {u : S → S} {T s₀ s₁ : ℝ} {W : ℝ → S → Matrix ι ι ℂ}

/-- **Then the amplitudes follow one matrix for each momentum exactly**, without any error of the place. -/
theorem Lasers.Everywhere.moves (same : L.Everywhere) (hL : L.Regular A B) (hA : 0 ≤ A) (cu : Measurable u) (h : L.Turns u s₀ s₁ W) (F : ι → Packet S) : L.Moves T s₀ s₁ fun s => turned (W s) F := by
  refine ⟨h.continuousOn_turned F, fun s hs => hasDerivWithinAt_pi.2 fun i => (h.hasDerivWithinAt_turned hL hA cu F hs i).congr_deriv ?_⟩
  rw [Lasers.push]
  refine congrArg _ (Finset.sum_congr rfl fun k _ => congrArg _ ?_)
  obtain ⟨c, hc⟩ := same i k
  have t1 : Tame fun κ => ph (s * L.energy i κ) := tame_ph (θ := fun κ => s * L.energy i κ) ((hL.energy i).measurable.const_mul s)
  have t2 : Tame fun κ => ph (-(s * L.energy k κ)) := tame_ph (θ := fun κ => -(s * L.energy k κ)) ((hL.energy k).measurable.const_mul s).neg
  rw [show L.profile i k = fun _ => c from funext hc, atPlace_const, map_smul, mult_mult t1 t2, ← mult_const_mul (t1.mul t2)]
  congr 2
  funext κ
  rw [show s * (L.energy i κ - L.energy k κ) = s * L.energy i κ + -(s * L.energy k κ) by ring, ph_add]

/-- Every motion is of this kind. -/
theorem Lasers.Everywhere.eq_turned (same : L.Everywhere) (hL : L.Regular A B) (hA : 0 ≤ A) (cu : Measurable u) (h : L.Turns u s₀ s₁ W) (W0 : ∀ κ, W s₀ κ = 1) (hs : s₀ ≤ s₁) {c : ℝ → ι → Packet S} (hc : L.Moves T s₀ s₁ c) : c s₁ = turned (W s₁) (c s₀) :=
  Lasers.Moves.unique hL hA hc (same.moves hL hA cu h (c s₀)) (by rw [show W s₀ = fun _ => 1 from funext W0]; exact (turned_one _).symm) s₁ (right_mem_Icc.2 hs)

end Same

/-! ## B. A pair on the way -/

section Way

variable {S₁ S₂ : Type*} [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁] [BorelSpace S₁]
  [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂] [MeasurableSpace S₂] [BorelSpace S₂] {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]

/-- **A pair flies through a mirror pulse and a splitting pulse, with couplings also on the way between them**: during the mirror pulses (`a`), on the way (`c`), from the end of the mirror pulses at `σ` to the start `t + ρ₀` of the splitting pulses, and during these (`b`). `F₁` and `F₂` are the couplings on the way.
The time is counted from the start of the mirror pulses. -/
structure WayPulses (M₁ F₁ N₁ : Lasers ι₁ S₁) (M₂ F₂ N₂ : Lasers ι₂ S₂) (t t' σ ρ₀ ρ₁ : ℝ) (a c b : ℝ → ι₁ × ι₂ → Packet (Both S₁ S₂)) : Prop where
  mirror : (pairLasers M₁ M₂).Moves t 0 σ a
  way : (pairLasers F₁ F₂).Moves t σ (t + ρ₀) c
  meet : c σ = a σ
  split : (pairLasers N₁ N₂).Moves t' ρ₀ ρ₁ b
  flight : ∀ n, b ρ₀ n = mult (fun κ => ph (-(t * (pairLasers M₁ M₂).energy n κ))) (c (t + ρ₀) n)

/-- **Every start has such a flight.** -/
theorem exists_wayPulses {M₁ F₁ N₁ : Lasers ι₁ S₁} {M₂ F₂ N₂ : Lasers ι₂ S₂} {A B A' B' A'' B'' : ℝ} (m : (pairLasers M₁ M₂).Sound A B) (f : (pairLasers F₁ F₂).Sound A' B') (n : (pairLasers N₁ N₂).Sound A'' B'') {t t' σ ρ₀ ρ' : ℝ} (hσ : 0 ≤ σ) (hρ : ρ₀ ≤ ρ') (ht : σ ≤ t + ρ₀)
    (x : ι₁ × ι₂ → Packet (Both S₁ S₂)) : ∃ a c b, WayPulses M₁ F₁ N₁ M₂ F₂ N₂ t t' σ ρ₀ ρ' a c b ∧ a 0 = x := by
  obtain ⟨a, ha, a0⟩ := Lasers.solvable m.regular m.switched t hσ x
  obtain ⟨c, hc, c0⟩ := Lasers.solvable f.regular f.switched t ht (a σ)
  obtain ⟨b, hb, b0⟩ := Lasers.solvable n.regular n.switched t' hρ fun n => mult (fun κ => ph (-(t * (pairLasers M₁ M₂).energy n κ))) (c (t + ρ₀) n)
  exact ⟨a, c, b, ⟨ha, hc, c0, hb, fun n => congrFun b0 n⟩, a0⟩

omit [FiniteDimensional ℝ S₁] [MeasurableSpace S₁] [BorelSpace S₁] [FiniteDimensional ℝ S₂] [MeasurableSpace S₂] [BorelSpace S₂] [Fintype ι₁] [Fintype ι₂] [InnerProductSpace ℝ S₁] [InnerProductSpace ℝ S₂] [NormedAddCommGroup S₁] [NormedAddCommGroup S₂] in
lemma pairLasers_everywhere {L₁ : Lasers ι₁ S₁} {L₂ : Lasers ι₂ S₂} (h₁ : L₁.Everywhere) (h₂ : L₂.Everywhere) : (pairLasers L₁ L₂).Everywhere := fun i j => by
  obtain ⟨c, hc⟩ := h₁ i.1 j.1
  obtain ⟨c', hc'⟩ := h₂ i.2 j.2
  refine ⟨if i.2 = j.2 then c else c', fun v => ?_⟩
  simp only [pairLasers, hc, hc']

end Way

section Close

variable {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂]

lemma turned_add {S ι : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] [Fintype ι] (W : S → Matrix ι ι ℂ) (x y : ι → Packet S) : turned W (x + y) = turned W x + turned W y := by
  funext i; simp only [turned, Pi.add_apply, map_add, Finset.sum_add_distrib]

lemma turned_smul {S ι : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] [Fintype ι] (W : S → Matrix ι ι ℂ) (c : ℂ) (x : ι → Packet S) : turned W (c • x) = c • turned W x := by
  funext i; simp only [turned, Pi.smul_apply, map_smul, Finset.smul_sum]

lemma turned_sum {S ι β : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] [Fintype ι] [Fintype β] (W : S → Matrix ι ι ℂ) (x : β → ι → Packet S) : turned W (∑ b, x b) = ∑ b, turned W (x b) := by
  funext i
  simp only [turned, Finset.sum_apply, map_sum]
  exact Finset.sum_comm

/-- Parts that have no phases of their own. -/
lemma branchSum_zero {S ι β : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] [Fintype β] (G : β → ι → Packet S) : branchSum (fun _ _ => 0) G = ∑ b, G b := by
  funext i
  rw [branchSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [neg_zero, ph_zero]
  exact (mult_const 1 _).trans (one_smul _ _)

omit [DecidableEq ρ₁] [DecidableEq ρ₂] in
/-- A map that keeps the number of atoms, on a state that is near one that it hardly changes. -/
lemma sizeOf₂_split_le {ι : Type*} [Fintype ι] {V : (ι → Packet (Both Space3 Space3)) → ι → Packet (Both Space3 Space3)} (add : ∀ x y, V (x + y) = V x + V y) (smul : ∀ (c : ℂ) x, V (c • x) = c • V x) (size : ∀ x, sizeOf₂ (V x) ≤ sizeOf₂ x) (c x y : ι → Packet (Both Space3 Space3)) {γ₀ γ : ℂ}
    (g₀ : ‖γ₀‖ = 1) (g : ‖γ‖ = 1) : sizeOf₂ (V c - (γ₀ * γ) • (x + y)) ≤ sizeOf₂ (c - γ₀ • (x + y)) + (2 * sizeOf₂ x + sizeOf₂ (V y - γ • y)) := by
  obtain ⟨d, hd⟩ : ∃ d, d = c - γ₀ • (x + y) := ⟨_, rfl⟩
  have e : V c = V d + γ₀ • (V x + V y) := by rw [← add x y, ← smul, ← add, hd, sub_add_cancel]
  have split : V c - (γ₀ * γ) • (x + y) = V d + (γ₀ • V x + ((-(γ₀ * γ)) • x + γ₀ • (V y - γ • y))) := by
    rw [e]
    simp only [smul_add, smul_sub, neg_smul, mul_smul]
    abel
  rw [← hd]
  rw [split]
  refine (sizeOf₂_add_le _ _).trans ((add_le_add (size _) ((sizeOf₂_add_le _ _).trans (add_le_add le_rfl (sizeOf₂_add_le _ _)))).trans ?_)
  rw [sizeOf₂_smul, sizeOf₂_smul, sizeOf₂_smul, norm_neg, norm_mul, g₀, g]
  linarith [size x]

/-- The state `y₀` alone, with the matrices of the way for each of its parts. -/
lemma way_part_le {W : Fin 2 × Fin 2 → Both Space3 Space3 → Matrix ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ℂ} (tW : ∀ a i j, Tame fun κ => W a κ i j) (same : ∀ a x, turned (W a) x = turned (W 0) x) {D : Set (Both Space3 Space3)} {γ : ℂ} {z : ℝ} (z0 : 0 ≤ z)
    (near : ∀ a, ∀ κ ∈ D, ‖(WithLp.toLp 2 fun j => W a κ j (rung₂ a) - γ * liftRung (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) a j : EuclideanSpace ℂ ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)))‖ ≤ z) {y₀ : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (hy : ∀ a, ∀ᵐ κ, κ ∉ D → y₀ a κ = 0) :
    sizeOf₂ (turned (W 0) (extend y₀) - γ • extend y₀) ≤ z * ∑ a, ‖y₀ a‖ := by
  have gap := branch_gap_le (θ := fun _ _ => 0) (fun _ => measurable_const) (M := W) (M₀ := fun _ _ => 1) tW (fun _ _ _ => tame_const _) (i := id) (G := y₀) hy z0 near
  have parts : (∑ a, Pi.single a (y₀ a) : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) = y₀ := Finset.univ_sum_single y₀
  have parts' : (∑ a, Pi.single (rung₂ a) (y₀ a) : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)) = extend y₀ := by
    have k := extend_parts (ρ₁ := ρ₁) (ρ₂ := ρ₂) (fun _ : Fin 2 × Fin 2 => fun _ => 0) id y₀
    rw [branchSum_zero, branchSum_zero] at k
    simp only [id] at k
    rw [← k, parts]
  simp only [branchSum_zero, turned_one, id, same] at gap
  rwa [parts, ← turned_sum, parts'] at gap

/-- **The two states of an ideal pulse on the way**, with couplings that hardly change them: `z` bounds by how much, up to a common phase `γ`. `y₀` is close to the state `x₀` of the pair and has its momenta in the window. -/
theorem way_le {F₁ : Lasers (Fin 2 ⊕ ρ₁) Space3} {F₂ : Lasers (Fin 2 ⊕ ρ₂) Space3} {A B : ℝ} (S : (pairLasers F₁ F₂).Sound A B) (e₁ : F₁.Everywhere) (e₂ : F₂.Everywhere) (H₂ : F₂.Hermitian) (d₁ : ∀ i s, F₁.strength i i s = 0) (d₂ : ∀ i s, F₂.strength i i s = 0)
    {T s₀ s₁ : ℝ} (hs : s₀ ≤ s₁) {D₁ D₂ : Set Space3} {γ₁ γ₂ : ℂ} (g₁ : ‖γ₁‖ = 1) (g₂ : ‖γ₂‖ = 1) {z₁ z₂ : ℝ} (z0 : 0 ≤ z₁ + z₂) (n₁ : ∀ a, NearIdeal F₁ (fun _ _ => 1) (fun _ => 0) s₀ s₁ D₁ a γ₁ z₁) (n₂ : ∀ a, NearIdeal F₂ (fun _ _ => 1) (fun _ => 0) s₀ s₁ D₂ a γ₂ z₂)
    {c : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} (hc : (pairLasers F₁ F₂).Moves T s₀ s₁ c) (x₀ : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) {y₀ : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (hy : ∀ a, ∀ᵐ κ : Both Space3 Space3, ¬(κ.fst ∈ D₁ ∧ κ.snd ∈ D₂) → y₀ a κ = 0) {γ₀ : ℂ} (g₀ : ‖γ₀‖ = 1) :
    sizeOf₂ (c s₁ - (γ₀ * (γ₁ * γ₂)) • extend x₀) ≤ sizeOf₂ (c s₀ - γ₀ • extend x₀) + 2 * sizeOf₂ (x₀ - y₀) + (z₁ + z₂) * ∑ a, ‖y₀ a‖ := by
  have E := pairLasers_everywhere e₁ e₂
  have dk : (dark (fun _ : Fin 2 => fun _ : Space3 => (0 : ℝ))).Turns (fun _ => 0) s₀ s₁ fun _ _ => 1 :=
    ⟨fun _ _ _ => measurable_const, ⟨1, fun _ _ _ i j => by by_cases h : i = j <;> simp [Matrix.one_apply, h]⟩, fun _ _ _ => continuousOn_const, fun s _ κ i j => by simpa [dark] using hasDerivWithinAt_const s _ _⟩
  choose W tW W0 cW using fun a : Fin 2 × Fin 2 => (n₁ a.1).pair hs (n₂ a.2) H₂ d₁ d₂ dk (fun _ => rfl) (fun _ _ _ _ => by simp [dark]) g₁
  -- all of these matrices do the same
  have go := fun (a : Fin 2 × Fin 2) {y : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} (h : (pairLasers F₁ F₂).Moves T s₀ s₁ y) => E.eq_turned S.regular S.nonneg measurable_const (tW a) (W0 a) hs h
  have same : ∀ a x, turned (W a s₁) x = turned (W 0 s₁) x := fun a x => by
    obtain ⟨y, hy, y0⟩ := Lasers.solvable S.regular S.switched T hs x
    rw [← y0, ← go a hy, ← go 0 hy]
  have size : ∀ x, sizeOf₂ (turned (W 0 s₁) x) ≤ sizeOf₂ x := fun x => by
    obtain ⟨y, hy, y0⟩ := Lasers.solvable S.regular S.switched T hs x
    have k := hy.sizeOf₂_le S.regular S.hermitian (right_mem_Icc.2 hs)
    rwa [go 0 hy, y0] at k
  have hs1 : s₁ ∈ Icc s₀ s₁ := right_mem_Icc.2 hs
  have gap := way_part_le (W := fun a => W a s₁) (fun a i j => (tW a).tame hs1 i j) same (D := {κ | κ.fst ∈ D₁ ∧ κ.snd ∈ D₂}) z0 (γ := γ₁ * γ₂) (fun a κ hκ => by
    have k := cW a κ hκ.1 hκ.2
    have e : (Matrix.of fun i j : Fin 2 × Fin 2 => (1 : Matrix (Fin 2) (Fin 2) ℂ) i.1 j.1 * (1 : Matrix (Fin 2) (Fin 2) ℂ) i.2 j.2) = 1 := by
      ext i j; simp only [Matrix.of_apply, Matrix.one_apply, Prod.ext_iff]; split_ifs <;> simp_all
    rwa [e] at k) hy
  have ex : extend (ρ₁ := ρ₁) (ρ₂ := ρ₂) x₀ = extend (x₀ - y₀) + extend y₀ := by rw [extend_sub]; abel
  have k := sizeOf₂_split_le (V := turned (W 0 s₁)) (turned_add _) (turned_smul _) size (c s₀) (extend (x₀ - y₀)) (extend y₀) g₀ (γ := γ₁ * γ₂) (by rw [norm_mul, g₁, g₂, one_mul])
  rw [← ex, sizeOf₂_extend, ← go 0 hc] at k
  linarith

end Close

end PhyslibColdAtoms.Scattering
