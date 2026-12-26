/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.FieldWay

/-!
# The flight time for atoms in the quantum field at all times

## Overview

This file puts the results on the pulses and on the way between them together. The two atoms of a pair couple to the electric field of the beams during the pulses, and to the modes of the quantum field all the time from the start of the first pulse to the end of the last one. No rotating-wave approximation is made at any time.

## Key results

* `LightAtom.InField.exists_cover_all` : one set of numbers bounds the lasers of an atom for all frequencies of the light. So the flight time doesn't depend on the frequency.
* `LongTail.exists_field_flight` : the flight time for a pair in light that is good enough.
* `exists_field_flight_time` : **such light exists, for any `ε > 0`. There is a number `C`, for every flight of at least the time `(C (1 + 1/ε'))²` there is a frequency, and for light of a higher frequency `S` is within `ε' + 32 ε (2 + ε) ‖f‖²/P` of that of the model.**

## Hypotheses

Those of `LightFlightTime` for the pulses and the pair, and of `FieldWay` for the flight between them. The frequency that is needed depends on the flight time, since the bound counts the whole shift of the energy by the field, also the part that is the same for both paths of an atom.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate ENNReal

/-! ## A. The same numbers for all frequencies of the light -/

/-- **One set of numbers for many lasers of an atom**, when they are sums of plane waves with common bounds and the slopes of their energies have a common bound. -/
lemma exists_cover_all {Ψ : Type*} {A : FlyingAtom} {ρ : Type} [Fintype ρ] {B : ℝ} {k : Ψ → AtomLasers A ρ Unit B} (kin : ∀ w i, FlyingAtom.Kinetic₁ A.c ((k w).energy i)) {q : ℝ} (q0 : 0 ≤ q)
    (kick : ∀ w i j κ κ', |((k w).energy i κ - (k w).energy j κ) - ((k w).energy i κ' - (k w).energy j κ')| ≤ 2 * A.c * q * ‖κ - κ'‖) (mirror : Planar fun w => (k w).mirror ()) (split : Planar fun p : Ψ × ℝ => (k p.1).split () p.2) :
    ∃ a m n : ℝ, ∀ (w : Ψ) (K : FlightNumbers), a ≤ K.a → m ≤ K.m → n ≤ K.n → q ≤ K.q → A.c ≤ K.r → K.Cover (k w) () := by
  obtain ⟨⟨a₁, h₁⟩, m₁, n₁, w₁⟩ := mirror
  obtain ⟨⟨a₂, h₂⟩, m₂, n₂, w₂⟩ := split
  refine ⟨max (Fintype.card (Fin 2 ⊕ ρ) * a₁) (Fintype.card (Fin 2 ⊕ ρ) * a₂), max m₁ m₂, max n₁ n₂, fun w K ha hm hn hK hr => ?_⟩
  have t₁ := sum_strength_le (h₁ w)
  have t₂ := fun φ => sum_strength_le (h₂ (w, φ))
  have a1 := (le_max_left _ _).trans ha
  have a2 := (le_max_right _ _).trans ha
  refine ⟨kin w, fun i j κ κ' => (kick w i j κ κ').trans ?_, fun i s => (t₁.1 i s).trans a1, fun i s => (t₁.2 i s).trans a1, fun i j => (w₁ w i j).mono ((le_max_left _ _).trans hm) ((le_max_left _ _).trans hn),
    fun φ i s => ((t₂ φ).1 i s).trans a2, fun φ i s => ((t₂ φ).2 i s).trans a2, fun φ i j => (w₂ (w, φ) i j).mono ((le_max_right _ _).trans hm) ((le_max_right _ _).trans hn)⟩
  have c0 := A.c_pos
  exact mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) hK q0 (by linarith)) (norm_nonneg _)

namespace LightAtom

section Levels

variable {A : FlyingAtom} {ρ X Γ K J : Type} [Fintype ρ] [Fintype X] [Fintype Γ] [Fintype K] [Fintype J] [DecidableEq K] {N : ℕ} {r : ρ → ℤ} {x : X → ℤ} {γ : Γ → ℤ} {M : FieldModes K} {photon : Space3} {ℓ : LightAtom A r (dressedRung (Γ := Γ) (K := K) (N := N) x)} {level : J → Level K N}

/-- The slopes of the energies don't depend on the frequency of the light. -/
lemma InField.exists_kick (e : ℓ.InField M γ photon) (level : J → Level K N) : ∃ q, 0 ≤ q ∧ ∀ ω i j κ κ', |(allEnergies (A.rungEnergy r) (ℓ.whole level M ω).around.energy i κ - allEnergies (A.rungEnergy r) (ℓ.whole level M ω).around.energy j κ) -
    (allEnergies (A.rungEnergy r) (ℓ.whole level M ω).around.energy i κ' - allEnergies (A.rungEnergy r) (ℓ.whole level M ω).around.energy j κ')| ≤ 2 * A.c * q * ‖κ - κ'‖ := by
  obtain ⟨q, q0, hq⟩ := Scattering.exists_kick A.c_pos (E := fun i => M.levelEnergy A ℓ.photon ℓ.mirror.D 0 (atomLevel r x γ level i)) fun i => M.kinetic₁_levelEnergy _
  refine ⟨q, q0, fun ω i j κ κ' => ?_⟩
  have h : ∀ (c : Level K N) κ, M.levelEnergy A ℓ.photon ℓ.mirror.D ω c κ = M.levelEnergy A ℓ.photon ℓ.mirror.D 0 c κ - 2 * c.block * ω := fun c κ => by unfold FieldModes.levelEnergy; ring
  simp only [e.energy_eq, h]
  refine (congrArg abs ?_).trans_le (hq i j κ κ')
  ring

omit [Fintype ρ] [Fintype X] [Fintype Γ] [Fintype J] in
/-- What couples the excited states and the further levels, for all frequencies at once. -/
lemma InField.planar_all (e : ℓ.InField M γ photon) {m n : ℝ} (hA : PlaneFields A m n) (level : J → Level K N) {Ψ : Type} (ω : Ψ → ℝ) : (Planar fun w => (ℓ.whole level M (ω w)).around) ∧ Planar fun p : Ψ × ℝ => (ℓ.whole level M (ω p.1)).around' p.2 := by
  obtain ⟨F, F', same, R, h, h', rfl⟩ := e
  exact ⟨(M.planar_around (φ₁ := fun _ : Ψ => A.χ) x γ hA.mirror).side (M.planar_levels (φ₁ := fun _ : Ψ => A.χ) (ω := ω) level hA.mirror),
    (M.planar_around (φ₁ := fun p : Ψ × ℝ => p.2 + A.freq * A.delay) x γ hA.split).side (M.planar_levels (φ₁ := fun p : Ψ × ℝ => p.2 + A.freq * A.delay) (ω := fun p => ω p.1) level hA.split)⟩

/-- **The whole electric dipole coupling has one set of numbers for all frequencies of the light.** -/
theorem InField.exists_cover_all (e : ℓ.InField M γ photon) {m n : ℝ} (hA : PlaneFields A m n) (out : ∀ f, (level f).block ≠ 0) {Ψ : Type} {ω : Ψ → ℝ} {D₁ : Set Space3} {B w w' V β Y gM gS : ℝ} (c : ∀ i, (ℓ.whole level M (ω i)).Beams D₁ B w w' V β Y gM gS)
    (fast : ∀ i, ∃ a G, (ℓ.wholeCounter γ level M (ω i) out).Fast D₁ a G) (σ ρ₀ ρ' : ℝ) : ∃ a m n q : ℝ, ∀ (i : Ψ) (K : FlightNumbers), a ≤ K.a → m ≤ K.m → n ≤ K.n → q ≤ K.q → A.c ≤ K.r → K.Cover (dipoleLasers γ out (c i) σ ρ₀ ρ') () := by
  obtain ⟨q, q0, kick⟩ := e.exists_kick level
  obtain ⟨h, h'⟩ := e.planar_all hA level ω
  have one : ∀ {y : Fin 2 ⊕ (ρ ⊕ (Dressed X Γ K N ⊕ J)) → Fin 2 ⊕ (ρ ⊕ (Dressed X Γ K N ⊕ J)) → ℂ} {z : ℝ}, (∀ i, ∑ j, ‖y i j‖ ≤ z) → ∀ i j, ‖y i j‖ ≤ z := fun h i j => (Finset.single_le_sum (fun j _ => norm_nonneg _) (Finset.mem_univ j)).trans (h i)
  obtain ⟨v, hv⟩ := Finite.exists_le fun n : (Fin 2 ⊕ (ρ ⊕ (Dressed X Γ K N ⊕ J))) × (Fin 2 ⊕ (ρ ⊕ (Dressed X Γ K N ⊕ J))) => ‖M.virtual (atomLevel r x γ level) n.1 n.2‖
  have flat : WaveSum (fun _ : Space3 => ((1 : ℝ) : ℂ)) 1 0 := by simpa using waveSum_one (S := Space3) le_rfl le_rfl
  have pm : Planar fun i => (dipoleLasers γ out (c i) σ ρ₀ ρ').mirror () :=
    ((planar_light (φ₁ := fun _ : Ψ => A.χ) h r _ hA.mirror).withFar (C := fun i => (ℓ.wholeCounter γ level M (ω i) out).mirror) (c := ℓ.mirror.w₁ + ℓ.mirror.w₂) (fun i => by obtain ⟨_, _, f⟩ := fast i; exact one f.mirror_row) (ℓ.mirror.continuous_shape.div_const 2) _ _ hA.mirror).withFar
      (C := fun _ => M.virtual (atomLevel r x γ level)) (fun _ i j => hv (i, j)) continuous_const _ _ flat
  have ps : Planar fun p : Ψ × ℝ => (dipoleLasers γ out (c p.1) σ ρ₀ ρ').split () p.2 :=
    ((planar_light (φ₁ := fun p : Ψ × ℝ => p.2 + A.freq * A.delay) h' r _ hA.split).withFar (C := fun p => (ℓ.wholeCounter γ level M (ω p.1) out).split p.2) (c := ℓ.split.w₁ + ℓ.split.w₂) (fun p => by obtain ⟨_, _, f⟩ := fast p.1; exact one (f.split_row p.2)) (ℓ.split.continuous_shape.div_const 2) _ _ hA.split).withFar
      (C := fun _ => M.virtual (atomLevel r x γ level)) (fun _ i j => hv (i, j)) continuous_const _ _ flat
  obtain ⟨a, m', n', hc⟩ := Scattering.exists_cover_all (k := fun i => dipoleLasers γ out (c i) σ ρ₀ ρ') (fun i => (ℓ.whole level M (ω i)).kinetic₁_energies) q0 (fun i => kick (ω i)) pm ps
  exact ⟨a, m', n', q, hc⟩

end Levels

end LightAtom

/-! ## B. The flight time -/

/-- Numbers for both atoms of a pair, with the same times. -/
lemma exists_larger {A₁ A₂ : FlyingAtom} {K : FlightNumbers} (o : K.Ordered) (b₁ : K.Bound A₁) (b₂ : K.Bound A₂) (a₁ m₁ n₁ q₁ a₂ m₂ n₂ q₂ : ℝ) :
    ∃ K' : FlightNumbers, (K'.σ = K.σ ∧ K'.ρ₀ = K.ρ₀ ∧ K'.ρ₁ = K.ρ₁ ∧ K'.τ = K.τ) ∧ K'.Ordered ∧ K'.Bound A₁ ∧ K'.Bound A₂ ∧ (a₁ ≤ K'.a ∧ m₁ ≤ K'.m ∧ n₁ ≤ K'.n ∧ q₁ ≤ K'.q) ∧ a₂ ≤ K'.a ∧ m₂ ≤ K'.m ∧ n₂ ≤ K'.n ∧ q₂ ≤ K'.q := by
  have l : ∀ x y z : ℝ, x ≤ max x (max y z) := fun x y z => le_max_left _ _
  have r : ∀ x y z : ℝ, y ≤ max x (max y z) := fun x y z => (le_max_left _ _).trans (le_max_right _ _)
  have r' : ∀ x y z : ℝ, z ≤ max x (max y z) := fun x y z => (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨{ K with a := max K.a (max a₁ a₂), m := max K.m (max m₁ m₂), n := max K.n (max n₁ n₂), q := max K.q (max q₁ q₂) }, ⟨rfl, rfl, rfl, rfl⟩, ⟨o.w_pos, o.σ_le, o.ρ₀_nonneg, o.ρ_le, o.ρ₁_le⟩, b₁.larger (l _ _ _) (l _ _ _) (l _ _ _) (l _ _ _),
    b₂.larger (l _ _ _) (l _ _ _) (l _ _ _) (l _ _ _), ⟨r _ _ _, r _ _ _, r _ _ _, r _ _ _⟩, r' _ _ _, r' _ _ _, r' _ _ _, r' _ _ _⟩

/-- **What light that is good enough gives for an atom of a pair**, for one frequency: how far each pulse is off, and that the steps far from the resonance are bounded. -/
structure LightAtom.Good {A : FlyingAtom} {ρ X Γ K J : Type} [Fintype ρ] [Fintype X] [Fintype Γ] [Fintype K] [Fintype J] [DecidableEq K] {N : ℕ} [DecidableEq (ρ ⊕ (Dressed X Γ K N ⊕ J))] {r : ρ → ℤ} {x : X → ℤ} (γ : Γ → ℤ) (M : FieldModes K) (ℓ : LightAtom A r (dressedRung (Γ := Γ) (K := K) (N := N) x)) {level : J → Level K N}
    (out : ∀ f, (level f).block ≠ 0) (ω : ℝ) (D₁ : Set Space3) (σ ρ₀ ρ' : ℝ) {B w w' V β Y gM gS : ℝ} (c : (ℓ.whole level M ω).Beams D₁ B w w' V β Y gM gS) (z u : ℝ) : Prop where
  z_nonneg : 0 ≤ z
  u_nonneg : 0 ≤ u
  fast : ∃ a G, (ℓ.wholeCounter γ level M ω out).Fast D₁ a G
  ideal : (LightAtom.dipoleLasers γ out c σ ρ₀ ρ').Ideal D₁ σ ρ₀ ρ' z u

lemma LightAtom.exists_good {A : FlyingAtom} {ρ X Γ K J : Type} [Fintype ρ] [Fintype X] [Fintype Γ] [Fintype K] [Fintype J] [DecidableEq K] {N : ℕ} [d' : DecidableEq (ρ ⊕ (Dressed X Γ K N ⊕ J))] {r : ρ → ℤ} {x : X → ℤ} {γ : Γ → ℤ} {M : FieldModes K} {ℓ : LightAtom A r (dressedRung (Γ := Γ) (K := K) (N := N) x)} {level : J → Level K N}
    {out : ∀ f, (level f).block ≠ 0} {ω : ℝ} {D₁ : Set Space3} {σ ρ₀ ρ' : ℝ} {B w w' V β Y gM gS a G b v G' : ℝ} (c : (ℓ.whole level M ω).Careful D₁ B w w' V β Y gM gS) (f : (ℓ.wholeCounter γ level M ω out).Fast D₁ a G)
    (S : ((ℓ.wholeCounter γ level M ω out).lasers c.toBeams).Shaken (M.virtual (LightAtom.atomLevel r x γ level)) D₁ b v G') (h₁ : A.mirror.duration ≤ σ) (h₂ : ρ₀ ≤ A.mirror.duration + A.delay) (h₃ : A.mirror.duration + A.delay + A.split.duration ≤ ρ') :
    ∃ z u, 2 * z + 4 * u = LightAtom.Counter.wholeOff (ℓ.whole level M ω) w w' V β Y a G b v G' σ (ρ' - ρ₀) ∧ ℓ.Good γ M out ω D₁ σ ρ₀ ρ' c.toBeams z u := by
  classical
  have same : ∀ {ρ : Type} [Fintype ρ] {d d' : DecidableEq ρ} {A' : FlyingAtom} {C : ℝ} {k : AtomLasers A' ρ Unit C} {D : Set Space3} {z u : ℝ}, @AtomLasers.Ideal ρ _ d A' C k D σ ρ₀ ρ' z u → @AtomLasers.Ideal ρ _ d' A' C k D σ ρ₀ ρ' z u :=
    fun {_ _ d d' _ _ _ _ _ _} h => by rwa [Subsingleton.elim d d'] at h
  obtain ⟨z, u, z0, u0, e, i⟩ := LightAtom.Counter.exists_ideal c f h₁ h₂ h₃ (LightAtom.virtual_apart_mirror out) (LightAtom.virtual_apart_split out) S
  exact ⟨z, u, e, z0, u0, ⟨a, G, f⟩, same i⟩

namespace LongTail

variable {L : LongTail} {D R : ℝ} (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6) (M : TwoMasses)
  {F : Space3 → SquareIntegrable} (hF2 : Integrable fun P => ‖F P‖ ^ 2) {G : Space3 → Space3 → ℂ} (hG : IsFinal hR hD M F G)

/-- **The flight time for two atoms that feel the quantum field at all times**, when for all frequencies from `ω₀` on the light of both atoms is off by at most `ε/2`. `C` doesn't depend on the frequency of the light, and the frequency that the flight needs depends on the time `t`. -/
theorem exists_field_flight {ρ₁ ρ₂ X₁ X₂ Γ₁ Γ₂ K₁ K₂ J₁ J₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [Fintype X₁] [Fintype X₂] [Fintype Γ₁] [Fintype Γ₂] [Fintype K₁] [Fintype K₂] [Fintype J₁] [Fintype J₂] [DecidableEq K₁] [DecidableEq K₂]
    {N₁ N₂ : ℕ} [DecidableEq (ρ₁ ⊕ (Dressed X₁ Γ₁ K₁ N₁ ⊕ J₁))] [DecidableEq (ρ₂ ⊕ (Dressed X₂ Γ₂ K₂ N₂ ⊕ J₂))] {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {x₁ : X₁ → ℤ} {x₂ : X₂ → ℤ} {γ₁ : Γ₁ → ℤ} {γ₂ : Γ₂ → ℤ} {M₁ : FieldModes K₁} {M₂ : FieldModes K₂} {photon₁ photon₂ : Space3}
    {κ₁ κ₂ A : ℝ} (hF : SmoothBeam κ₁ κ₂ A F) {K : FlightNumbers} (o : K.Ordered) (B : BraggBeams) (P₀ p p' : Space3) (T₁ T₂ : ℝ)
    (b₁ : K.Bound (B.flying₁ M P₀ p p' T₁)) (b₂ : K.Bound (B.flying₂ M P₀ p p' T₂)) {E : Fin 2 × Fin 2 → Set (Space3 × Space3)} (mE : ∀ i, MeasurableSet (E i))
    {S : Set (Both Space3 Space3)} (mS : MeasurableSet S) {β : ℝ} (hβ : 0 ≤ β) (aE : ∀ i, EdgeArea (bothIn (E i)) β) (aS : EdgeArea S β)
    {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (hf : f = fun i => (memLp_near_final hR hD M hF2 hG p p' (mE i) i).toLp _) (hP : 0 < pairsIn S f)
    {ℓ₁ : LightAtom (B.flying₁ M P₀ p p' T₁) r₁ (dressedRung (Γ := Γ₁) (K := K₁) (N := N₁) x₁)} {ℓ₂ : LightAtom (B.flying₂ M P₀ p p' T₂) r₂ (dressedRung (Γ := Γ₂) (K := K₂) (N := N₂) x₂)} (e₁ : ℓ₁.InField M₁ γ₁ photon₁) (e₂ : ℓ₂.InField M₂ γ₂ photon₂)
    {m₁ n₁ m₂ n₂ : ℝ} (l₁ : LightAtom.PlaneFields (B.flying₁ M P₀ p p' T₁) m₁ n₁) (l₂ : LightAtom.PlaneFields (B.flying₂ M P₀ p p' T₂) m₂ n₂) {level₁ : J₁ → Level K₁ N₁} {level₂ : J₂ → Level K₂ N₂} (out₁ : ∀ f, (level₁ f).block ≠ 0) (out₂ : ∀ f, (level₂ f).block ≠ 0)
    {D₁ D₂ : Set Space3} {R' : ℝ} (hD₁ : ∀ κ ∈ D₁, ‖κ‖ ≤ R') (hD₂ : ∀ κ ∈ D₂, ‖κ‖ ≤ R') (window : ∀ i, ∀ κ ∈ bothIn (E i), κ.fst ∈ D₁ ∧ κ.snd ∈ D₂) {C₁ C₂ w₁ w₁' V₁ β₁ Y₁ gM₁ gS₁ w₂ w₂' V₂ β₂ Y₂ gM₂ gS₂ ε ω₀ : ℝ} (hε : 0 < ε)
    (light : ∀ ω₁ ≥ ω₀, ∀ ω₂ ≥ ω₀, ∃ (c₁ : (ℓ₁.whole level₁ M₁ ω₁).Beams D₁ C₁ w₁ w₁' V₁ β₁ Y₁ gM₁ gS₁) (c₂ : (ℓ₂.whole level₂ M₂ ω₂).Beams D₂ C₂ w₂ w₂' V₂ β₂ Y₂ gM₂ gS₂) (z₁ u₁ z₂ u₂ : ℝ), ℓ₁.Good γ₁ M₁ out₁ ω₁ D₁ K.σ K.ρ₀ K.ρ₁ c₁ z₁ u₁ ∧ ℓ₂.Good γ₂ M₂ out₂ ω₂ D₂ K.σ K.ρ₀ K.ρ₁ c₂ z₂ u₂ ∧
      2 * (z₁ + z₂) + 4 * (u₁ + u₂) ≤ ε / 2) :
    ∃ C, 0 ≤ C ∧ ∀ {ε' t : ℝ}, 0 < ε' → K.τ ≤ t → (C * (1 + 1 / ε')) ^ 2 ≤ t → ∃ ω' : ℝ, ∀ ω₁ ≥ ω', ∀ ω₂ ≥ ω', ∃ (c₁ : (ℓ₁.whole level₁ M₁ ω₁).Beams D₁ C₁ w₁ w₁' V₁ β₁ Y₁ gM₁ gS₁) (c₂ : (ℓ₂.whole level₂ M₂ ω₂).Beams D₂ C₂ w₂ w₂' V₂ β₂ Y₂ gM₂ gS₂),
    ∀ {Φ : Space3 → Space3 → ℂ}, IsWaveOfPair M t (fun P => flight hR hD M.c_pos t (F P)) Φ → ∀ {ψ : Fin 2 × Fin 2 → Packet (Both Space3 Space3)},
    (∀ i, ψ i =ᵐ[volume] fun κ => ph (t * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) * nearSelected p p' (E i) Φ i κ) →
    ∀ {a c b : ℝ → ℝ → ℝ → (Fin 2 ⊕ (ρ₁ ⊕ (Dressed X₁ Γ₁ K₁ N₁ ⊕ J₁))) × (Fin 2 ⊕ (ρ₂ ⊕ (Dressed X₂ Γ₂ K₂ N₂ ⊕ J₂))) → Packet (Both Space3 Space3)},
      (∀ φ₁ φ₂, WayPulses ((LightAtom.dipoleLasers γ₁ out₁ c₁ K.σ K.ρ₀ K.ρ₁).mirror ()) (ℓ₁.onTheWay γ₁ level₁ M₁ ω₁ K.σ (t + K.ρ₀)) ((LightAtom.dipoleLasers γ₁ out₁ c₁ K.σ K.ρ₀ K.ρ₁).split () φ₁)
        ((LightAtom.dipoleLasers γ₂ out₂ c₂ K.σ K.ρ₀ K.ρ₁).mirror ()) (ℓ₂.onTheWay γ₂ level₂ M₂ ω₂ K.σ (t + K.ρ₀)) ((LightAtom.dipoleLasers γ₂ out₂ c₂ K.σ K.ρ₀ K.ρ₁).split () φ₂) t (2 * t) K.σ K.ρ₀ K.ρ₁ (a φ₁ φ₂) (c φ₁ φ₂) (b φ₁ φ₂)) → (∀ φ₁ φ₂, a φ₁ φ₂ 0 = extend ψ) →
    ∀ a₀ a₁ b₀ b₁ : ℝ, |countCHSH (fun φ₁ φ₂ i j => countIn S (b φ₁ φ₂ K.ρ₁ (rung₂ (i, j)))) a₀ a₁ b₀ b₁ -
      countCHSH (fun φ₁ φ₂ i j => ∫ κ in S, modelCount (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) φ₁ φ₂ (fun n => f n) 0 i j κ) a₀ a₁ b₀ b₁| ≤ ε' + 32 * (ε * (2 + ε) * sizeOf₂ f ^ 2) / pairsIn S f := by
  choose c₁ c₂ z₁ u₁ z₂ u₂ good₁ good₂ off using light
  obtain ⟨a₁, m₁', n₁', q₁, k₁⟩ := e₁.exists_cover_all l₁ out₁ (Ψ := {ω : ℝ // ω ≥ ω₀}) (ω := fun i => i.1) (fun i => c₁ i.1 i.2 ω₀ le_rfl) (fun i => (good₁ i.1 i.2 ω₀ le_rfl).fast) K.σ K.ρ₀ K.ρ₁
  obtain ⟨a₂, m₂', n₂', q₂, k₂⟩ := e₂.exists_cover_all l₂ out₂ (Ψ := {ω : ℝ // ω ≥ ω₀}) (ω := fun i => i.1) (fun i => c₂ ω₀ le_rfl i.1 i.2) (fun i => (good₂ ω₀ le_rfl i.1 i.2).fast) K.σ K.ρ₀ K.ρ₁
  obtain ⟨K', ⟨eσ, e₀, e₁', eτ⟩, o', b₁', b₂', ⟨y₁, y₂, y₃, y₄⟩, y₁', y₂', y₃', y₄'⟩ := exists_larger o b₁ b₂ a₁ m₁' n₁' q₁ a₂ m₂' n₂' q₂
  obtain ⟨C, C0, main⟩ := exists_way_flight_time hR hD M hF2 hG (ρ₁ ⊕ (Dressed X₁ Γ₁ K₁ N₁ ⊕ J₁)) (ρ₂ ⊕ (Dressed X₂ Γ₂ K₂ N₂ ⊕ J₂)) hF o' B P₀ p p' T₁ T₂ b₁' b₂' mE mS hβ aE aS hf hP ε
  rw [eσ, e₀, e₁', eτ] at main
  refine ⟨C, C0, fun {ε' t} hε' hτ ht => ?_⟩
  obtain ⟨ω₁', f₁⟩ := e₁.exists_frequency_way hD₁ level₁ out₁ (z := ε / 16) (by positivity) (t + K.ρ₀ - K.σ)
  obtain ⟨ω₂', f₂⟩ := e₂.exists_frequency_way hD₂ level₂ out₂ (z := ε / 16) (by positivity) (t + K.ρ₀ - K.σ)
  refine ⟨max ω₀ (max ω₁' ω₂'), fun ω₁ h₁ ω₂ h₂ => ?_⟩
  have s₁ : ω₁ ≥ ω₀ := (le_max_left _ _).trans h₁
  have s₂ : ω₂ ≥ ω₀ := (le_max_left _ _).trans h₂
  have long : K.σ ≤ t + K.ρ₀ := by linarith [o.σ_le, o.ρ₀_nonneg]
  refine ⟨c₁ ω₁ s₁ ω₂ s₂, c₂ ω₁ s₁ ω₂ s₂, ?_⟩
  have g₁ := good₁ ω₁ s₁ ω₂ s₂
  have g₂ := good₂ ω₁ s₁ ω₂ s₂
  have y0 : 0 ≤ ε / 16 + ε / 16 := by positivity
  have total : 2 * (z₁ ω₁ s₁ ω₂ s₂ + z₂ ω₁ s₁ ω₂ s₂) + 4 * (u₁ ω₁ s₁ ω₂ s₂ + u₂ ω₁ s₁ ω₂ s₂) + 4 * (ε / 16 + ε / 16) ≤ ε := by linarith [off ω₁ s₁ ω₂ s₂]
  intro Φ hΦ ψ start a c b fly begins
  exact main hε' hτ ht (k₁ ⟨ω₁, s₁⟩ K' y₁ y₂ y₃ y₄ b₁'.c_le) (k₂ ⟨ω₂, s₂⟩ K' y₁' y₂' y₃' y₄' b₂'.c_le) (add_nonneg g₁.z_nonneg g₂.z_nonneg) (add_nonneg g₁.u_nonneg g₂.u_nonneg) y0 total g₁.ideal g₂.ideal window
    (LightAtom.onTheWay_wayLasers out₁ _ _) (LightAtom.onTheWay_wayLasers out₂ _ _) (f₁ ω₁ (((le_max_left _ _).trans (le_max_right _ _)).trans h₁) _ _ long le_rfl) (f₂ ω₂ (((le_max_right _ _).trans (le_max_right _ _)).trans h₂) _ _ long le_rfl) hΦ start fly begins

end LongTail

/-- **`S` for two atoms that feel the quantum field at all times**, from the start of the mirror pulses to the end of the splitting pulses, also on the long flight between them. For any `ε > 0` there are pulses in Gaussian beams and atoms in the field, as in `exists_dipole_beams`. For any smooth beam of pairs and any selections in the window
with an edge of finite area there is a number `C`. For every flight of a time `t ≥ (C (1 + 1/ε'))²` there is a frequency `ω₁`, and for light of a higher frequency `S` is within `ε' + 32 ε (2 + ε) ‖f‖²/P` of that of the model for the final momenta. `C` doesn't depend on the frequency. `P` is the number of selected pairs per trial, and `‖f‖²`
that of all pairs near the paths. -/
theorem exists_field_flight_time {ε : ℝ} (hε : 0 < ε) : ∃ θ₀ > (0 : ℝ), ∀ (M : TwoMasses) (P₀ : Space3) {p p' : Space3} {w : ℝ}, p ≠ p' → 0 < w → w ≤ θ₀ * ‖p' - p‖ →
    ∃ E : PulseErrors, E.cost (M.ħ * ‖p' - p‖ * w / M.total) ≤ ε ∧ E.mismatch ^ 2 ≤ ε ∧
      ∀ {r₀ : ℝ}, 0 < r₀ → ∀ {η : ℝ}, 2 * (w + η) ≤ ‖p' - p‖ → ∀ (photon₁ photon₂ : Space3) (red₁ red₂ : Bool) {K₁ K₂ : Type} [Fintype K₁] [Fintype K₂] [DecidableEq K₁] [DecidableEq K₂] (M₁ : FieldModes K₁) (M₂ : FieldModes K₂), ∃ B : BraggBeams, (B.sequence M).Fits E 0 P₀ p p' (Metric.ball P₀ w) r₀ ∧
        ∀ {T₁ T₂ σ ρ₀ ρ' : ℝ}, 0 ≤ ρ₀ → B.lasers.mirror₁.duration ≤ σ → B.lasers.mirror₂.duration ≤ σ → ρ₀ ≤ B.lasers.mirror₁.duration + T₁ → ρ₀ ≤ B.lasers.mirror₂.duration + T₂ →
          B.lasers.mirror₁.duration + T₁ + B.lasers.split₁.duration ≤ ρ' → B.lasers.mirror₂.duration + T₂ + B.lasers.split₂.duration ≤ ρ' →
        ∀ {ρ₁ ρ₂ X₁ X₂ Γ₁ Γ₂ J₁ J₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [Fintype X₁] [Fintype X₂] [Fintype Γ₁] [Fintype Γ₂] [Fintype J₁] [Fintype J₂] {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {x₁ : X₁ → ℤ} {x₂ : X₂ → ℤ} {γ₁ : Γ₁ → ℤ} {γ₂ : Γ₂ → ℤ} (N₁ N₂ : ℕ)
          [DecidableEq (ρ₁ ⊕ (Dressed X₁ Γ₁ K₁ N₁ ⊕ J₁))] [DecidableEq (ρ₂ ⊕ (Dressed X₂ Γ₂ K₂ N₂ ⊕ J₂))] (level₁ : J₁ → Level K₁ N₁) (level₂ : J₂ → Level K₂ N₂) (out₁ : ∀ f, (level₁ f).block ≠ 0) (out₂ : ∀ f, (level₂ f).block ≠ 0),
          Rungs r₁ (fun b => some (x₁ b)) → Rungs r₂ (fun b => some (x₂ b)) → Function.Injective γ₁ → Function.Injective γ₂ → Function.Injective level₁ → Function.Injective level₂ →
          ∃ (ℓ₁ : LightAtom (B.flying₁ M P₀ p p' T₁) r₁ (dressedRung (Γ := Γ₁) (K := K₁) (N := N₁) x₁)) (ℓ₂ : LightAtom (B.flying₂ M P₀ p p' T₂) r₂ (dressedRung (Γ := Γ₂) (K := K₂) (N := N₂) x₂)) (w₁ V₁ Y w₂ V₂ : ℝ),
            ℓ₁.InField M₁ γ₁ photon₁ ∧ ℓ₂.InField M₂ γ₂ photon₂ ∧ (ℓ₁.mirror.D < 0 ↔ red₁ = true) ∧ (ℓ₂.mirror.D < 0 ↔ red₂ = true) ∧
              ∀ {L : LongTail} {D R : ℝ} (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6) {F : Space3 → SquareIntegrable} (hF2 : Integrable fun P => ‖F P‖ ^ 2) {G : Space3 → Space3 → ℂ} (hG : LongTail.IsFinal hR hD M F G) {κ₁ κ₂ A : ℝ}, SmoothBeam κ₁ κ₂ A F →
              ∀ {E' : Fin 2 × Fin 2 → Set (Space3 × Space3)} (mE : ∀ i, MeasurableSet (E' i)), (∀ i, bothIn (E' i) ⊆ bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) → ∀ {S : Set (Both Space3 Space3)}, MeasurableSet S → ∀ {β : ℝ}, 0 ≤ β → (∀ i, EdgeArea (bothIn (E' i)) β) → EdgeArea S β →
              ∀ {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)}, f = (fun i => (LongTail.memLp_near_final hR hD M hF2 hG p p' (mE i) i).toLp _) → 0 < pairsIn S f →
              ∃ C, 0 ≤ C ∧ ∀ {ε' t : ℝ}, 0 < ε' → max σ ρ' ≤ t → (C * (1 + 1 / ε')) ^ 2 ≤ t → ∃ ω₀ : ℝ, ∀ ω₁ ≥ ω₀, ∀ ω₂ ≥ ω₀,
              ∃ (c₁ : (ℓ₁.whole level₁ M₁ ω₁).Beams ((fun κ => κ.fst) '' bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) 1 w₁ 0 V₁ M₁.rate Y 1 1)
                (c₂ : (ℓ₂.whole level₂ M₂ ω₂).Beams ((fun κ => κ.snd) '' bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) 1 w₂ 0 V₂ M₂.rate Y 1 1),
              ∀ {Φ : Space3 → Space3 → ℂ}, IsWaveOfPair M t (fun P => LongTail.flight hR hD M.c_pos t (F P)) Φ → ∀ {ψ : Fin 2 × Fin 2 → Packet (Both Space3 Space3)},
              (∀ i, ψ i =ᵐ[volume] fun κ => ph (t * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) * nearSelected p p' (E' i) Φ i κ) →
              ∀ {a c b : ℝ → ℝ → ℝ → (Fin 2 ⊕ (ρ₁ ⊕ (Dressed X₁ Γ₁ K₁ N₁ ⊕ J₁))) × (Fin 2 ⊕ (ρ₂ ⊕ (Dressed X₂ Γ₂ K₂ N₂ ⊕ J₂))) → Packet (Both Space3 Space3)},
                (∀ φ₁ φ₂, WayPulses ((LightAtom.dipoleLasers γ₁ out₁ c₁ σ ρ₀ ρ').mirror ()) (ℓ₁.onTheWay γ₁ level₁ M₁ ω₁ σ (t + ρ₀)) ((LightAtom.dipoleLasers γ₁ out₁ c₁ σ ρ₀ ρ').split () φ₁)
                  ((LightAtom.dipoleLasers γ₂ out₂ c₂ σ ρ₀ ρ').mirror ()) (ℓ₂.onTheWay γ₂ level₂ M₂ ω₂ σ (t + ρ₀)) ((LightAtom.dipoleLasers γ₂ out₂ c₂ σ ρ₀ ρ').split () φ₂) t (2 * t) σ ρ₀ ρ' (a φ₁ φ₂) (c φ₁ φ₂) (b φ₁ φ₂)) → (∀ φ₁ φ₂, a φ₁ φ₂ 0 = extend ψ) →
              ∀ a₀ a₁ b₀ b₁ : ℝ, |countCHSH (fun φ₁ φ₂ i j => countIn S (b φ₁ φ₂ ρ' (rung₂ (i, j)))) a₀ a₁ b₀ b₁ -
                countCHSH (fun φ₁ φ₂ i j => ∫ κ in S, modelCount (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) φ₁ φ₂ (fun n => f n) 0 i j κ) a₀ a₁ b₀ b₁| ≤ ε' + 32 * (ε * (2 + ε) * sizeOf₂ f ^ 2) / pairsIn S f := by
  obtain ⟨θ₀, hθ, h⟩ := exists_dipole_beams (ε := ε / 2) (by positivity)
  refine ⟨θ₀, hθ, fun M P₀ p p' w hp hw hwq => ?_⟩
  obtain ⟨E, cost, mis, h⟩ := h M P₀ hp hw hwq
  refine ⟨E, by linarith, by linarith, fun {r₀} hr₀ η hη photon₁ photon₂ red₁ red₂ K₁ K₂ _ _ _ _ M₁ M₂ => ?_⟩
  obtain ⟨B, gB, -, fits, h⟩ := h hr₀ η photon₁ photon₂ red₁ red₂ M₁ M₂
  refine ⟨B, fits, fun {T₁ T₂ σ ρ₀ ρ'} r0 g₁ g₂ j₁ j₂ g₃ g₄ ρ₁ ρ₂ X₁ X₂ Γ₁ Γ₂ J₁ J₂ _ _ _ _ _ _ _ _ r₁ r₂ x₁ x₂ γ₁ γ₂ N₁ N₂ _ _ level₁ level₂ out₁ out₂ R₁ R₂ inj₁ inj₂ il₁ il₂ => ?_⟩
  obtain ⟨ℓ₁, ℓ₂, w₁, V₁, Y, w₂, V₂, ω₀, e₁, e₂, d₁, d₂, h⟩ := h T₁ T₂ σ ρ₀ ρ' N₁ N₂ level₁ level₂ out₁ out₂ R₁ R₂ inj₁ inj₂ il₁ il₂
  refine ⟨ℓ₁, ℓ₂, w₁, V₁, Y, w₂, V₂, e₁, e₂, d₁, d₂, fun {L D R} hR hD F hF2 G hG κ₁ κ₂ A hF E' mE sub S mS β hβ aE aS f hf hP => ?_⟩
  obtain ⟨m, n, ⟨l₁, l₂⟩, -⟩ := gB.waves T₁ T₂
  obtain ⟨K, ⟨rfl, rfl, rfl, eτ⟩, o, k₁, k₂⟩ := gB.exists_flightNumbers hp r0 g₁ g₂ j₁ j₂ g₃ g₄
  rw [← eτ]
  refine LongTail.exists_field_flight hR hD M hF2 hG hF o B P₀ p p' T₁ T₂ k₁ k₂ mE mS hβ aE aS hf hP e₁ e₂ l₁ l₂ out₁ out₂ (R' := ‖P₀‖ + w + |η|) (by rintro _ ⟨κ, hκ, rfl⟩; exact (M.norm_selected_le hκ).1) (by rintro _ ⟨κ, hκ, rfl⟩; exact (M.norm_selected_le hκ).2)
    (D₁ := (fun κ => κ.fst) '' bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) (D₂ := (fun κ => κ.snd) '' bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) (fun i κ hκ => ⟨⟨κ, sub i hκ, rfl⟩, κ, sub i hκ, rfl⟩) hε (ω₀ := ω₀) fun ω₁ h₁ ω₂ h₂ => ?_
  obtain ⟨-, -, c₁, c₂, a₁, G₁, a₂, G₂, b₁, v₁, G₁', b₂, v₂, G₂', f₁, f₂, S₁, S₂, off⟩ := h ω₁ h₁ ω₂ h₂
  obtain ⟨u₁, u₂⟩ := careful_of_beams hp hη c₁ c₂
  obtain ⟨z₁, y₁, q₁, i₁⟩ := LightAtom.exists_good u₁ f₁ S₁ k₁.mirror_end k₁.split_start k₁.split_end
  obtain ⟨z₂, y₂, q₂, i₂⟩ := LightAtom.exists_good u₂ f₂ S₂ k₂.mirror_end k₂.split_start k₂.split_end
  exact ⟨c₁, c₂, z₁, y₁, z₂, y₂, i₁, i₂, by linarith⟩

end PhyslibColdAtoms.Scattering
