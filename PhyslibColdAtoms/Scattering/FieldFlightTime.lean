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

* `LightAtom.exists_cover_all` : one set of numbers bounds the lasers of an atom for all light within some `q`, whatever its frequency. So the flight time doesn't depend on the frequency.
* `LongTail.exists_field_flight` : the flight time for a pair in light that is good enough, for all light within `q` at once.
* `exists_field_flight_time` : **such light exists, for any `ε > 0`. There is a number `C`, for every flight of at least the time `(C (1 + 1/ε'))²` there is a frequency, and for light of a higher frequency `S` is within `ε' + 32 ε (2 + ε) ‖f‖²/P` of that of the model.**

## Hypotheses

Those of `LightFlightTime` for the pulses and the pair, and of `FieldWay` for the flight between them. The frequency that is needed depends on the flight time, since the bound counts the whole shift of the energy by the field, also the part that is the same for both paths of an atom.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate ENNReal

/-! ## A. The same numbers for all frequencies of the light -/

/-- Equal families of lasers are sums of plane waves together. -/
lemma Planar.congr {ι Φ S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [MeasurableSpace S] {L L' : Φ → Lasers ι S} (e : ∀ φ, L' φ = L φ) (h : Planar L) : Planar L' := by rwa [show L' = L from funext e]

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

variable (A r x γ) in
/-- The slopes of the energies don't depend on the frequency of the light, and one bound holds for all light within `q` with the detuning `D`. -/
lemma exists_kick_all (D q : ℝ) (level : J → Level K N) : ∃ u, 0 ≤ u ∧ ∀ {M : FieldModes K} {photon : Space3} {ℓ : LightAtom A r (dressedRung (Γ := Γ) (K := K) (N := N) x)}, ℓ.InField M γ photon → ℓ.mirror.D = D → M.Within photon q → ∀ ω i j κ κ',
    |(allEnergies (A.rungEnergy r) (ℓ.whole level M ω).around.energy i κ - allEnergies (A.rungEnergy r) (ℓ.whole level M ω).around.energy j κ) -
      (allEnergies (A.rungEnergy r) (ℓ.whole level M ω).around.energy i κ' - allEnergies (A.rungEnergy r) (ℓ.whole level M ω).around.energy j κ')| ≤ 2 * A.c * u * ‖κ - κ'‖ := by
  obtain ⟨u, u0, hu⟩ := FieldModes.exists_kick_le A D q (atomLevel r x γ level)
  refine ⟨u, u0, fun {M photon ℓ} e hD within ω i j κ κ' => ?_⟩
  have hp : ℓ.photon = photon := by obtain ⟨_, _, _, _, _, _, rfl⟩ := e; rfl
  have h : ∀ (c : Level K N) κ, M.levelEnergy A photon D ω c κ = M.levelEnergy A photon D 0 c κ - 2 * c.block * ω := fun c κ => by unfold FieldModes.levelEnergy; ring
  simp only [e.energy_eq, hp, hD, h]
  refine (congrArg abs ?_).trans_le (hu M photon within i j κ κ')
  ring

omit [Fintype ρ] [Fintype X] [Fintype Γ] [Fintype J] in
/-- What couples the excited states and the further levels, for all light within `q` at once. -/
lemma planar_all {F F' : LightFields} {q m n : ℝ} (hA : PlaneFields A m n) (level : J → Level K N) {Ψ : Type} {M : Ψ → FieldModes K} {photon : Ψ → Space3} {ℓ : Ψ → LightAtom A r (dressedRung (Γ := Γ) (K := K) (N := N) x)} (e : ∀ w, (ℓ w).InField (M w) γ (photon w)) (hF : ∀ w, (ℓ w).mirror = F) (hF' : ∀ w, (ℓ w).split = F')
    (within : ∀ w, (M w).Within (photon w) q) (ω : Ψ → ℝ) : (Planar fun w => ((ℓ w).whole level (M w) (ω w)).around) ∧ Planar fun p : Ψ × ℝ => ((ℓ p.1).whole level (M p.1) (ω p.1)).around' p.2 := by
  obtain ⟨Q, eQ⟩ : ∃ Q, Q = |q| * √(N + 1) := ⟨_, rfl⟩
  have Q0 : 0 ≤ Q := by rw [eQ]; positivity
  have hQ : ∀ w (n n' : Photons K N), ‖(M w).emit n n'‖ ≤ Q := fun w n n' => ((within w).emit_le n n').trans (by rw [eQ]; exact mul_le_mul_of_nonneg_right (le_abs_self q) (Real.sqrt_nonneg _))
  have h := (FieldModes.planar_around_all (F := F) (φ₁ := fun _ : Ψ => A.χ) (φ₂ := 0) (T := A.mirror.duration) (s₀ := 0) (D := F.D) (A := A) (photon := photon) x γ Q0 hQ hA.mirror).side (FieldModes.planar_levels_all (F := F) (φ₁ := fun _ : Ψ => A.χ) (φ₂ := 0) (T := A.mirror.duration) (s₀ := 0) (D := F.D) (A := A) (photon := photon) (ω := ω) level Q0 hQ hA.mirror)
  have h' := (FieldModes.planar_around_all (F := F') (φ₁ := fun p : Ψ × ℝ => p.2 + A.freq * A.delay) (φ₂ := 0) (T := A.split.duration) (s₀ := A.mirror.duration + A.delay) (D := F.D) (A := A) (photon := fun p => photon p.1) (M := fun p => M p.1) x γ Q0 (fun p => hQ p.1) hA.split).side
    (FieldModes.planar_levels_all (F := F') (φ₁ := fun p : Ψ × ℝ => p.2 + A.freq * A.delay) (φ₂ := 0) (T := A.split.duration) (s₀ := A.mirror.duration + A.delay) (D := F.D) (A := A) (photon := fun p => photon p.1) (M := fun p => M p.1) (ω := fun p => ω p.1) level Q0 (fun p => hQ p.1) hA.split)
  have e1 : ∀ w, ((ℓ w).whole level (M w) (ω w)).around = ((M w).around x γ F A.χ 0 A.mirror.duration 0 (fun v => √(A.mirrorProfile v)) A (photon w) F.D).side ((M w).levels level F A.χ 0 A.mirror.duration 0 (fun v => √(A.mirrorProfile v)) A (photon w) F.D (ω w)) := fun w => by
    have hp : (ℓ w).photon = photon w := by obtain ⟨_, _, _, _, _, _, h⟩ := e w; rw [h]; rfl
    change (ℓ w).around.side ((M w).levels level (ℓ w).mirror A.χ 0 A.mirror.duration 0 (fun v => √(A.mirrorProfile v)) A (ℓ w).photon (ℓ w).mirror.D (ω w)) = _
    rw [(e w).around_eq.1, hF w, hp]
  have e2 : ∀ p : Ψ × ℝ, ((ℓ p.1).whole level (M p.1) (ω p.1)).around' p.2 = ((M p.1).around x γ F' (p.2 + A.freq * A.delay) 0 A.split.duration (A.mirror.duration + A.delay) (fun v => √(A.splitProfile v)) A (photon p.1) F.D).side
      ((M p.1).levels level F' (p.2 + A.freq * A.delay) 0 A.split.duration (A.mirror.duration + A.delay) (fun v => √(A.splitProfile v)) A (photon p.1) F.D (ω p.1)) := fun ⟨w, φ⟩ => by
    have hp : (ℓ w).photon = photon w := by obtain ⟨_, _, _, _, _, _, h⟩ := e w; rw [h]; rfl
    change ((ℓ w).around' φ).side ((M w).levels level (ℓ w).split (φ + A.freq * A.delay) 0 A.split.duration (A.mirror.duration + A.delay) (fun v => √(A.splitProfile v)) A (ℓ w).photon (ℓ w).mirror.D (ω w)) = _
    rw [(e w).around_eq.2 φ, hF w, hF' w, hp]
  exact ⟨(funext e1 : (fun w => ((ℓ w).whole level (M w) (ω w)).around) = _) ▸ h, (funext e2 : (fun p : Ψ × ℝ => ((ℓ p.1).whole level (M p.1) (ω p.1)).around' p.2) = _) ▸ h'⟩

/-- **The whole electric dipole coupling has one set of numbers for all light within `q`** that comes in the fields `F` and `F'`, whatever its frequency. -/
theorem exists_cover_all {F F' : LightFields} {q m n : ℝ} (hA : PlaneFields A m n) {level : J → Level K N} (out : ∀ f, (level f).block ≠ 0) {Ψ : Type} {M : Ψ → FieldModes K} {photon : Ψ → Space3} {ℓ : Ψ → LightAtom A r (dressedRung (Γ := Γ) (K := K) (N := N) x)} (e : ∀ i, (ℓ i).InField (M i) γ (photon i))
    (hF : ∀ i, (ℓ i).mirror = F) (hF' : ∀ i, (ℓ i).split = F') (within : ∀ i, (M i).Within (photon i) q) {ω : Ψ → ℝ} {D₁ : Set Space3} {B w w' V β Y gM gS : ℝ} (c : ∀ i, ((ℓ i).whole level (M i) (ω i)).Beams D₁ B w w' V β Y gM gS)
    (fast : ∀ i, ∃ a G, ((ℓ i).wholeCounter γ level (M i) (ω i) out).Fast D₁ a G) (σ ρ₀ ρ' : ℝ) : ∃ a m n q : ℝ, ∀ (i : Ψ) (K : FlightNumbers), a ≤ K.a → m ≤ K.m → n ≤ K.n → q ≤ K.q → A.c ≤ K.r → K.Cover (dipoleLasers γ out (c i) σ ρ₀ ρ') () := by
  obtain ⟨u, u0, kick⟩ := exists_kick_all A r x γ F.D q level
  obtain ⟨h, h'⟩ := planar_all hA level e hF hF' within ω
  have one : ∀ {y : Fin 2 ⊕ (ρ ⊕ (Dressed X Γ K N ⊕ J)) → Fin 2 ⊕ (ρ ⊕ (Dressed X Γ K N ⊕ J)) → ℂ} {z : ℝ}, (∀ i, ∑ j, ‖y i j‖ ≤ z) → ∀ i j, ‖y i j‖ ≤ z := fun h i j => (Finset.single_le_sum (fun j _ => norm_nonneg _) (Finset.mem_univ j)).trans (h i)
  have hv := fun i => one ((M i).sum_virtual_le (level := atomLevel r x γ level) fun n n' => (within i).emit_le n' n)
  have flat : WaveSum (fun _ : Space3 => ((1 : ℝ) : ℂ)) 1 0 := by simpa using waveSum_one (S := Space3) le_rfl le_rfl
  have pm : Planar fun i => (dipoleLasers γ out (c i) σ ρ₀ ρ').mirror () := by
    refine Planar.congr (fun i => ?_) (((planar_light (F := F) (φ₁ := fun _ : Ψ => A.χ) (φ₂ := 0) (T := A.mirror.duration) (s₀ := 0) (E := A.rungEnergy r) h r (Sum.elim (dressedRung (Γ := Γ) (K := K) (N := N) x) fun _ : J => none) hA.mirror).withFar (C := fun i => ((ℓ i).wholeCounter γ level (M i) (ω i) out).mirror) (c := F.w₁ + F.w₂)
      (fun i => by obtain ⟨_, _, f⟩ := fast i; have := one f.mirror_row; rw [← hF i]; exact this) (F.continuous_shape.div_const 2) 0 A.mirror.duration hA.mirror).withFar (C := fun i => (M i).virtual (atomLevel r x γ level)) hv (p := fun _ => 1) (continuous_const (y := (1 : ℝ))) 0 σ flat)
    rw [← hF i]; rfl
  have ps : Planar fun p : Ψ × ℝ => (dipoleLasers γ out (c p.1) σ ρ₀ ρ').split () p.2 := by
    refine Planar.congr (fun p => ?_) (((planar_light (F := F') (φ₁ := fun p : Ψ × ℝ => p.2 + A.freq * A.delay) (φ₂ := 0) (T := A.split.duration) (s₀ := A.mirror.duration + A.delay) (E := A.rungEnergy r) h' r (Sum.elim (dressedRung (Γ := Γ) (K := K) (N := N) x) fun _ : J => none) hA.split).withFar
      (C := fun p => ((ℓ p.1).wholeCounter γ level (M p.1) (ω p.1) out).split p.2) (c := F'.w₁ + F'.w₂) (fun p => by obtain ⟨_, _, f⟩ := fast p.1; have := one (f.split_row p.2); rw [← hF' p.1]; exact this) (F'.continuous_shape.div_const 2) (A.mirror.duration + A.delay) A.split.duration hA.split).withFar
      (C := fun p => (M p.1).virtual (atomLevel r x γ level)) (fun p => hv p.1) (p := fun _ => 1) (continuous_const (y := (1 : ℝ))) ρ₀ (ρ' - ρ₀) flat)
    rw [← hF' p.1]; rfl
  obtain ⟨a, m', n', hc⟩ := Scattering.exists_cover_all (k := fun i => dipoleLasers γ out (c i) σ ρ₀ ρ') (fun i => ((ℓ i).whole level (M i) (ω i)).kinetic₁_energies) u0 (fun i => kick (e i) (by rw [hF i]) (within i) (ω i)) pm ps
  exact ⟨a, m', n', u, hc⟩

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

/-- **The flight time for two atoms that feel the quantum field at all times**, for all light within `q` that comes in the fields `F₁`, `F₁'`, `F₂` and `F₂'` and is off by at most `ε/2`. `C` depends neither on the frequency of the light nor on the momenta of its photons nor on the modes. The frequency that the flight needs depends on the time `t`. -/
theorem exists_field_flight {ρ₁ ρ₂ X₁ X₂ Γ₁ Γ₂ K₁ K₂ J₁ J₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [Fintype X₁] [Fintype X₂] [Fintype Γ₁] [Fintype Γ₂] [Fintype K₁] [Fintype K₂] [Fintype J₁] [Fintype J₂] [DecidableEq K₁] [DecidableEq K₂]
    {N₁ N₂ : ℕ} [DecidableEq (ρ₁ ⊕ (Dressed X₁ Γ₁ K₁ N₁ ⊕ J₁))] [DecidableEq (ρ₂ ⊕ (Dressed X₂ Γ₂ K₂ N₂ ⊕ J₂))] {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {x₁ : X₁ → ℤ} {x₂ : X₂ → ℤ} {γ₁ : Γ₁ → ℤ} {γ₂ : Γ₂ → ℤ}
    {κ₁ κ₂ A : ℝ} (hF : SmoothBeam κ₁ κ₂ A F) {K : FlightNumbers} (o : K.Ordered) (B : BraggBeams) (P₀ p p' : Space3) (T₁ T₂ : ℝ)
    (b₁ : K.Bound (B.flying₁ M P₀ p p' T₁)) (b₂ : K.Bound (B.flying₂ M P₀ p p' T₂)) {E : Fin 2 × Fin 2 → Set (Space3 × Space3)} (mE : ∀ i, MeasurableSet (E i))
    {S : Set (Both Space3 Space3)} (mS : MeasurableSet S) {β : ℝ} (hβ : 0 ≤ β) (aE : ∀ i, EdgeArea (bothIn (E i)) β) (aS : EdgeArea S β)
    {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (hf : f = fun i => (memLp_near_final hR hD M hF2 hG p p' (mE i) i).toLp _) (hP : 0 < pairsIn S f)
    {m₁ n₁ m₂ n₂ : ℝ} (l₁ : LightAtom.PlaneFields (B.flying₁ M P₀ p p' T₁) m₁ n₁) (l₂ : LightAtom.PlaneFields (B.flying₂ M P₀ p p' T₂) m₂ n₂) {level₁ : J₁ → Level K₁ N₁} {level₂ : J₂ → Level K₂ N₂} (out₁ : ∀ f, (level₁ f).block ≠ 0) (out₂ : ∀ f, (level₂ f).block ≠ 0)
    {D₁ D₂ : Set Space3} {R' : ℝ} (hD₁ : ∀ κ ∈ D₁, ‖κ‖ ≤ R') (hD₂ : ∀ κ ∈ D₂, ‖κ‖ ≤ R') (window : ∀ i, ∀ κ ∈ bothIn (E i), κ.fst ∈ D₁ ∧ κ.snd ∈ D₂) (F₁ F₁' F₂ F₂' : LightFields) (q C₁ C₂ w₁ w₁' V₁ β₁ Y₁ gM₁ gS₁ w₂ w₂' V₂ β₂ Y₂ gM₂ gS₂ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, 0 ≤ C ∧ ∀ {ε' t : ℝ}, 0 < ε' → K.τ ≤ t → (C * (1 + 1 / ε')) ^ 2 ≤ t → ∃ ω' : ℝ, ∀ ω₁ ≥ ω', ∀ ω₂ ≥ ω', ∀ {M₁ : FieldModes K₁} {M₂ : FieldModes K₂} {photon₁ photon₂ : Space3}
    {ℓ₁ : LightAtom (B.flying₁ M P₀ p p' T₁) r₁ (dressedRung (Γ := Γ₁) (K := K₁) (N := N₁) x₁)} {ℓ₂ : LightAtom (B.flying₂ M P₀ p p' T₂) r₂ (dressedRung (Γ := Γ₂) (K := K₂) (N := N₂) x₂)}, ℓ₁.InField M₁ γ₁ photon₁ → ℓ₂.InField M₂ γ₂ photon₂ →
    ℓ₁.mirror = F₁ → ℓ₁.split = F₁' → ℓ₂.mirror = F₂ → ℓ₂.split = F₂' → M₁.Within photon₁ q → M₂.Within photon₂ q →
    ∀ (c₁ : (ℓ₁.whole level₁ M₁ ω₁).Beams D₁ C₁ w₁ w₁' V₁ β₁ Y₁ gM₁ gS₁) (c₂ : (ℓ₂.whole level₂ M₂ ω₂).Beams D₂ C₂ w₂ w₂' V₂ β₂ Y₂ gM₂ gS₂) {z₁ u₁ z₂ u₂ : ℝ}, ℓ₁.Good γ₁ M₁ out₁ ω₁ D₁ K.σ K.ρ₀ K.ρ₁ c₁ z₁ u₁ → ℓ₂.Good γ₂ M₂ out₂ ω₂ D₂ K.σ K.ρ₀ K.ρ₁ c₂ z₂ u₂ →
    2 * (z₁ + z₂) + 4 * (u₁ + u₂) ≤ ε / 2 →
    ∀ {Φ : Space3 → Space3 → ℂ}, IsWaveOfPair M t (fun P => flight hR hD M.c_pos t (F P)) Φ → ∀ {ψ : Fin 2 × Fin 2 → Packet (Both Space3 Space3)},
    (∀ i, ψ i =ᵐ[volume] fun κ => ph (t * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) * nearSelected p p' (E i) Φ i κ) →
    ∀ {a c b : ℝ → ℝ → ℝ → (Fin 2 ⊕ (ρ₁ ⊕ (Dressed X₁ Γ₁ K₁ N₁ ⊕ J₁))) × (Fin 2 ⊕ (ρ₂ ⊕ (Dressed X₂ Γ₂ K₂ N₂ ⊕ J₂))) → Packet (Both Space3 Space3)},
      (∀ φ₁ φ₂, WayPulses ((LightAtom.dipoleLasers γ₁ out₁ c₁ K.σ K.ρ₀ K.ρ₁).mirror ()) (ℓ₁.onTheWay γ₁ level₁ M₁ ω₁ K.σ (t + K.ρ₀)) ((LightAtom.dipoleLasers γ₁ out₁ c₁ K.σ K.ρ₀ K.ρ₁).split () φ₁)
        ((LightAtom.dipoleLasers γ₂ out₂ c₂ K.σ K.ρ₀ K.ρ₁).mirror ()) (ℓ₂.onTheWay γ₂ level₂ M₂ ω₂ K.σ (t + K.ρ₀)) ((LightAtom.dipoleLasers γ₂ out₂ c₂ K.σ K.ρ₀ K.ρ₁).split () φ₂) t (2 * t) K.σ K.ρ₀ K.ρ₁ (a φ₁ φ₂) (c φ₁ φ₂) (b φ₁ φ₂)) → (∀ φ₁ φ₂, a φ₁ φ₂ 0 = extend ψ) →
    ∀ a₀ a₁ b₀ b₁ : ℝ, |countCHSH (fun φ₁ φ₂ i j => countIn S (b φ₁ φ₂ K.ρ₁ (rung₂ (i, j)))) a₀ a₁ b₀ b₁ -
      countCHSH (fun φ₁ φ₂ i j => ∫ κ in S, modelCount (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) φ₁ φ₂ (fun n => f n) 0 i j κ) a₀ a₁ b₀ b₁| ≤ ε' + 32 * (ε * (2 + ε) * sizeOf₂ f ^ 2) / pairsIn S f := by
  let Ψ₁ := {i : FieldModes K₁ × Space3 × LightAtom (B.flying₁ M P₀ p p' T₁) r₁ (dressedRung (Γ := Γ₁) (K := K₁) (N := N₁) x₁) × ℝ // i.2.2.1.InField i.1 γ₁ i.2.1 ∧ i.2.2.1.mirror = F₁ ∧ i.2.2.1.split = F₁' ∧ i.1.Within i.2.1 q ∧ (i.2.2.1.whole level₁ i.1 i.2.2.2).Beams D₁ C₁ w₁ w₁' V₁ β₁ Y₁ gM₁ gS₁ ∧
    ∃ a G, (i.2.2.1.wholeCounter γ₁ level₁ i.1 i.2.2.2 out₁).Fast D₁ a G}
  let Ψ₂ := {i : FieldModes K₂ × Space3 × LightAtom (B.flying₂ M P₀ p p' T₂) r₂ (dressedRung (Γ := Γ₂) (K := K₂) (N := N₂) x₂) × ℝ // i.2.2.1.InField i.1 γ₂ i.2.1 ∧ i.2.2.1.mirror = F₂ ∧ i.2.2.1.split = F₂' ∧ i.1.Within i.2.1 q ∧ (i.2.2.1.whole level₂ i.1 i.2.2.2).Beams D₂ C₂ w₂ w₂' V₂ β₂ Y₂ gM₂ gS₂ ∧
    ∃ a G, (i.2.2.1.wholeCounter γ₂ level₂ i.1 i.2.2.2 out₂).Fast D₂ a G}
  obtain ⟨a₁, m₁', n₁', q₁, k₁⟩ := LightAtom.exists_cover_all l₁ out₁ (Ψ := Ψ₁) (M := fun i => i.1.1) (photon := fun i => i.1.2.1) (ℓ := fun i => i.1.2.2.1) (ω := fun i => i.1.2.2.2) (fun i => i.2.1) (fun i => i.2.2.1) (fun i => i.2.2.2.1) (fun i => i.2.2.2.2.1) (fun i => i.2.2.2.2.2.1) (fun i => i.2.2.2.2.2.2) K.σ K.ρ₀ K.ρ₁
  obtain ⟨a₂, m₂', n₂', q₂, k₂⟩ := LightAtom.exists_cover_all l₂ out₂ (Ψ := Ψ₂) (M := fun i => i.1.1) (photon := fun i => i.1.2.1) (ℓ := fun i => i.1.2.2.1) (ω := fun i => i.1.2.2.2) (fun i => i.2.1) (fun i => i.2.2.1) (fun i => i.2.2.2.1) (fun i => i.2.2.2.2.1) (fun i => i.2.2.2.2.2.1) (fun i => i.2.2.2.2.2.2) K.σ K.ρ₀ K.ρ₁
  obtain ⟨K', ⟨eσ, e₀, e₁', eτ⟩, o', b₁', b₂', ⟨y₁, y₂, y₃, y₄⟩, y₁', y₂', y₃', y₄'⟩ := exists_larger o b₁ b₂ a₁ m₁' n₁' q₁ a₂ m₂' n₂' q₂
  obtain ⟨C, C0, main⟩ := exists_way_flight_time hR hD M hF2 hG (ρ₁ ⊕ (Dressed X₁ Γ₁ K₁ N₁ ⊕ J₁)) (ρ₂ ⊕ (Dressed X₂ Γ₂ K₂ N₂ ⊕ J₂)) hF o' B P₀ p p' T₁ T₂ b₁' b₂' mE mS hβ aE aS hf hP ε
  rw [eσ, e₀, e₁', eτ] at main
  refine ⟨C, C0, fun {ε' t} hε' hτ ht => ?_⟩
  obtain ⟨ω₁', f₁⟩ := LightAtom.exists_frequency_way_all (A := B.flying₁ M P₀ p p' T₁) (r := r₁) (x := x₁) (γ := γ₁) F₁.D q hD₁ level₁ out₁ (z := ε / 16) (by positivity) (t + K.ρ₀ - K.σ)
  obtain ⟨ω₂', f₂⟩ := LightAtom.exists_frequency_way_all (A := B.flying₂ M P₀ p p' T₂) (r := r₂) (x := x₂) (γ := γ₂) F₂.D q hD₂ level₂ out₂ (z := ε / 16) (by positivity) (t + K.ρ₀ - K.σ)
  refine ⟨max ω₁' ω₂', fun ω₁ h₁ ω₂ h₂ {M₁ M₂ photon₁ photon₂ ℓ₁ ℓ₂} e₁ e₂ i₁ i₁' i₂ i₂' v₁ v₂ c₁ c₂ {z₁ u₁ z₂ u₂} g₁ g₂ off => ?_⟩
  have long : K.σ ≤ t + K.ρ₀ := by linarith [o.σ_le, o.ρ₀_nonneg]
  have y0 : 0 ≤ ε / 16 + ε / 16 := by positivity
  have total : 2 * (z₁ + z₂) + 4 * (u₁ + u₂) + 4 * (ε / 16 + ε / 16) ≤ ε := by linarith
  intro Φ hΦ ψ start a c b fly begins
  exact main hε' hτ ht (k₁ ⟨⟨M₁, photon₁, ℓ₁, ω₁⟩, e₁, i₁, i₁', v₁, c₁, g₁.fast⟩ K' y₁ y₂ y₃ y₄ b₁'.c_le) (k₂ ⟨⟨M₂, photon₂, ℓ₂, ω₂⟩, e₂, i₂, i₂', v₂, c₂, g₂.fast⟩ K' y₁' y₂' y₃' y₄' b₂'.c_le) (add_nonneg g₁.z_nonneg g₂.z_nonneg) (add_nonneg g₁.u_nonneg g₂.u_nonneg) y0 total g₁.ideal g₂.ideal window
    (LightAtom.onTheWay_wayLasers out₁ _ _) (LightAtom.onTheWay_wayLasers out₂ _ _) (f₁ e₁ (by rw [i₁]) v₁ ω₁ ((le_max_left _ _).trans h₁) _ _ long le_rfl) (f₂ e₂ (by rw [i₂]) v₂ ω₂ ((le_max_right _ _).trans h₂) _ _ long le_rfl) hΦ start fly begins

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
  obtain ⟨q₁, v₁⟩ := M₁.exists_within photon₁
  obtain ⟨q₂, v₂⟩ := M₂.exists_within photon₂
  obtain ⟨C, C0, main⟩ := LongTail.exists_field_flight hR hD M hF2 hG (r₁ := r₁) (r₂ := r₂) (x₁ := x₁) (x₂ := x₂) (γ₁ := γ₁) (γ₂ := γ₂) hF o B P₀ p p' T₁ T₂ k₁ k₂ mE mS hβ aE aS hf hP l₁ l₂ out₁ out₂ (R' := ‖P₀‖ + w + |η|) (by rintro _ ⟨κ, hκ, rfl⟩; exact (M.norm_selected_le hκ).1) (by rintro _ ⟨κ, hκ, rfl⟩; exact (M.norm_selected_le hκ).2)
    (D₁ := (fun κ => κ.fst) '' bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) (D₂ := (fun κ => κ.snd) '' bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) (fun i κ hκ => ⟨⟨κ, sub i hκ, rfl⟩, κ, sub i hκ, rfl⟩) ℓ₁.mirror ℓ₁.split ℓ₂.mirror ℓ₂.split (max q₁ q₂) 1 1 w₁ 0 V₁ M₁.rate Y 1 1 w₂ 0 V₂ M₂.rate Y 1 1 hε
  refine ⟨C, C0, fun {ε' t} hε' hτ ht => ?_⟩
  obtain ⟨ω', main⟩ := main hε' hτ ht
  refine ⟨max ω₀ ω', fun ω₁ h₁ ω₂ h₂ => ?_⟩
  obtain ⟨-, -, c₁, c₂, a₁, G₁, a₂, G₂, b₁, v₁', G₁', b₂, v₂', G₂', f₁, f₂, S₁, S₂, off⟩ := h ω₁ ((le_max_left _ _).trans h₁) ω₂ ((le_max_left _ _).trans h₂)
  obtain ⟨u₁, u₂⟩ := careful_of_beams hp hη c₁ c₂
  obtain ⟨z₁, y₁, q₁, i₁⟩ := LightAtom.exists_good u₁ f₁ S₁ k₁.mirror_end k₁.split_start k₁.split_end
  obtain ⟨z₂, y₂, q₂, i₂⟩ := LightAtom.exists_good u₂ f₂ S₂ k₂.mirror_end k₂.split_start k₂.split_end
  exact ⟨c₁, c₂, main ω₁ ((le_max_right _ _).trans h₁) ω₂ ((le_max_right _ _).trans h₂) e₁ e₂ rfl rfl rfl rfl (v₁.mono (le_max_left _ _)) (v₂.mono (le_max_right _ _)) c₁ c₂ i₁ i₂ (by linarith)⟩

end PhyslibColdAtoms.Scattering
