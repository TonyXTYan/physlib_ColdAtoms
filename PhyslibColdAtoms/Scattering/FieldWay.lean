/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.FieldFlightBell

/-!
# The quantum field on the flight between the pulses

## Overview

On the flight between the pulses there are no beams, but the atom still couples to the modes of the quantum field. An atom in its ground state without photons can't emit one and keep the energy. It can only go up and emit a virtual photon, and such a step lacks about twice the energy of the light. So the field hardly changes the atom. What is
left is a small shift of its energy, which adds up over the flight.

## Key results

* `LightAtom.onTheWay`, `LightAtom.onTheWay_apply` : **the coupling on the way is the whole electric dipole coupling to the field of the modes**, between all levels.
* `Lasers.Turns.stays` : a state that no coupling leaves stays as it is.
* `LightAtom.exists_frequency_way_all` : one frequency is high enough for all light within some `q`.
* `LightAtom.InField.exists_frequency_way` : **for light with a high enough frequency the field changes the atom on the way as little as we like.**

## Hypotheses

Those of `DipoleAtom`: an atom with a finite number of levels, a finite number of modes and photons, and at the start the atom in its ground state without photons. The frequency that is high enough depends on the time of the flight.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate ENNReal

/-! ## A. States that nothing acts on -/

section Stays

variable {S ι : Type*} [Fintype ι] {L : Lasers ι S} {u : S → S}

lemma turnRate_sub (s : ℝ) (κ : S) (x y : EuclideanSpace ℂ ι) : L.turnRate u s κ (x - y) = L.turnRate u s κ x - L.turnRate u s κ y := by
  ext i
  simp only [Lasers.turnRate, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma turnRate_single [DecidableEq ι] {b : ι} (z : ∀ i s, L.strength i b s = 0) (s : ℝ) (κ : S) : L.turnRate u s κ (EuclideanSpace.single b 1) = 0 := by
  ext i
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ => ?_)
  by_cases hk : k = b
  · subst hk; rw [Lasers.rate, z]; ring
  · rw [show (EuclideanSpace.single b (1 : ℂ) : EuclideanSpace ℂ ι) k = 0 by simp [hk], mul_zero]

/-- **A state that no coupling leaves stays as it is.** -/
lemma Lasers.Turns.stays [DecidableEq ι] [MeasurableSpace S] (hH : L.Hermitian) {σ₀ σ₁ : ℝ} (hs : σ₀ ≤ σ₁) {W : ℝ → S → Matrix ι ι ℂ} (h : L.Turns u σ₀ σ₁ W) (W0 : ∀ κ, W σ₀ κ = 1) {b : ι} (z : ∀ i s, L.strength i b s = 0) (κ : S) :
    Lasers.amplitudes W κ b σ₁ = EuclideanSpace.single b 1 := by
  obtain ⟨y, hy⟩ : ∃ y : EuclideanSpace ℂ ι, y = EuclideanSpace.single b 1 := ⟨_, rfl⟩
  have ry : ∀ s, L.turnRate u s κ y = 0 := fun s => by rw [hy]; exact turnRate_single z s κ
  have d : ∀ r ∈ Ico σ₀ σ₁, HasDerivWithinAt (fun s => Lasers.amplitudes W κ b s - y) (L.turnRate u r κ (Lasers.amplitudes W κ b r - y) + 0) (Ici r) r := fun r hr => by
    have k := (h.hasDeriv_amplitudes κ b hr).sub_const y
    rwa [add_zero, turnRate_sub, ry, sub_zero]
  have k := norm_le_of_turn_add (f := fun s => Lasers.amplitudes W κ b s - y) (p := fun s => L.turnRate u s κ (Lasers.amplitudes W κ b s - y)) (e := fun _ => 0) (c := 0) hs ((h.continuousOn_amplitudes κ b).sub continuousOn_const) le_rfl d (fun r _ => Lasers.re_inner_turnRate hH u r κ _) fun _ _ => by simp
  have e : Lasers.amplitudes W κ b σ₀ = y := by
    rw [hy]; ext i; simp [Lasers.amplitudes, W0, Matrix.one_apply]
  rw [e, sub_self, norm_zero, mul_zero, add_zero] at k
  rw [← hy]
  exact sub_eq_zero.1 (norm_le_zero_iff.1 k)

end Stays

/-- **So it is one that the way leaves alone.** -/
lemma NearIdeal.of_stays {ρ : Type} [Fintype ρ] [DecidableEq ρ] {L : Lasers (Fin 2 ⊕ ρ) Space3} {A B : ℝ} (hL : L.OneAtom A B) {σ₀ σ₁ : ℝ} (hs : σ₀ ≤ σ₁) (D₁ : Set Space3) (a : Fin 2) (z : ∀ i s, L.strength i (.inl a) s = 0) :
    NearIdeal L (fun _ _ => 1) (fun _ => 0) σ₀ σ₁ D₁ a 1 0 := by
  obtain ⟨W, tW, W0⟩ := exists_turns_sound hL.toSound (u := fun _ => (0 : Space3)) measurable_const hs
  refine ⟨W, tW, W0, fun κ _ => le_of_eq ?_⟩
  have k := tW.stays hL.hermitian hs W0 z κ
  rw [norm_eq_zero]
  ext j
  have kj := congrFun (congrArg (fun x : EuclideanSpace ℂ (Fin 2 ⊕ ρ) => (x : Fin 2 ⊕ ρ → ℂ)) k) j
  simp only [Lasers.amplitudes] at kj
  change W σ₁ κ j (.inl a) - 1 * Sum.elim (fun i => (1 : Matrix (Fin 2) (Fin 2) ℂ) i a) 0 j = 0
  rw [kj]
  rcases j with j | j <;> simp [Matrix.one_apply]

/-! ## B. The atom in the quantum field, without beams -/

namespace LightAtom

section Field

variable {K : Type} [Fintype K] [DecidableEq K] {N : ℕ} {A : FlyingAtom} {ρ X Γ J : Type} {r : ρ → ℤ} {x : X → ℤ} (γ : Γ → ℤ) (level : J → Level K N)
variable (ℓ : LightAtom A r (dressedRung (Γ := Γ) (K := K) (N := N) x)) (M : FieldModes K) (ω : ℝ)

/-- **The emission of photons alone**, with all states of the atom: the lasers of the atom with beams that last no time. -/
noncomputable def emission : Lasers (Fin 2 ⊕ (ρ ⊕ (Dressed X Γ K N ⊕ J))) Space3 :=
  lightLasers ℓ.mirror 0 0 (A.rungEnergy r) ((M.around x γ ℓ.mirror 0 0 0 0 (fun _ => 1) A ℓ.photon ℓ.mirror.D).side (M.levels level ℓ.mirror 0 0 0 0 (fun _ => 1) A ℓ.photon ℓ.mirror.D ω)) r (Sum.elim (dressedRung (Γ := Γ) (K := K) (N := N) x) fun _ : J => none) 0 0 fun _ => 1

/-- **The whole coupling of the atom to the modes of the field on the way**, from the time `s₀` to the time `s₁`: with the virtual photons. -/
noncomputable def onTheWay (s₀ s₁ : ℝ) : Lasers (Fin 2 ⊕ (ρ ⊕ (Dressed X Γ K N ⊕ J))) Space3 := (ℓ.emission γ level M ω).withFar (M.virtual (atomLevel r x γ level)) (fun _ => 1) s₀ (s₁ - s₀) fun _ => 1

variable {γ level ℓ M ω}

/-- The emission of photons doesn't act on the atom in its ground state without photons. -/
lemma emission_eq_zero (i : Fin 2 ⊕ (ρ ⊕ (Dressed X Γ K N ⊕ J))) (a : Fin 2) (s : ℝ) : (ℓ.emission γ level M ω).strength i (.inl a) s = 0 := by
  have e : s ∉ Ico (0 : ℝ) (0 + 0) := by simp
  rcases i with i | i | i <;> simp [emission, lightLasers, onFar]

/-- It joins other states than the virtual photons do. -/
lemma emission_apart (out : ∀ f, (level f).block ≠ 0) : (ℓ.emission γ level M ω).Apart (M.virtual (atomLevel r x γ level)) := by
  refine ⟨M.virtual_symm, fun i => by_contra fun c => ?_, fun i j c s => ?_⟩
  · rcases M.virtual_ne_zero c with c | c <;> have := (M.rise_ne_zero c).2.2.1 <;> omega
  · refine light_eq_zero (γ := γ) out (fun hb => ?_) s
    rcases M.virtual_ne_zero c with c | c <;> have := (M.rise_ne_zero c).2.2.1 <;> omega

/-- **The emission of photons between any two levels.** -/
lemma emission_apply (out : ∀ f, (level f).block ≠ 0) (i j : Fin 2 ⊕ (ρ ⊕ (Dressed X Γ K N ⊕ J))) (s : ℝ) (v : Space3) :
    (ℓ.emission γ level M ω).strength i j s * (ℓ.emission γ level M ω).profile i j v = M.fall (atomLevel r x γ level j) (atomLevel r x γ level i) + conj (M.fall (atomLevel r x γ level i) (atomLevel r x γ level j)) := by
  have k := light_levels (x := x) (r := r) (level := level) (M := M) (F := ℓ.mirror) (A := A) (photon := ℓ.photon) (photon' := ℓ.photon) (D := ℓ.mirror.D) (D' := ℓ.mirror.D) (ω := ω) (E := A.rungEnergy r) (φ₁ := 0) (φ₂ := 0) (T := 0) (s₀ := 0) (h := fun _ => 1) (γ := γ) out
    (Q := (M.around x γ ℓ.mirror 0 0 0 0 (fun _ => 1) A ℓ.photon ℓ.mirror.D).side (M.levels level ℓ.mirror 0 0 0 0 (fun _ => 1) A ℓ.photon ℓ.mirror.D ω)) rfl i j s v
  have e : s ∉ Ico (0 : ℝ) (0 + 0) := by simp
  rw [ite_eq_right e, FieldModes.levelRate] at k
  simp only [Complex.ofReal_zero, zero_mul, mul_zero, zero_add] at k
  exact k

/-- **The coupling on the way is that to the electric field of the modes**, and nothing else, between all levels. -/
theorem onTheWay_apply (out : ∀ f, (level f).block ≠ 0) {s₀ s₁ s : ℝ} (hs : s ∈ Ico s₀ s₁) (i j : Fin 2 ⊕ (ρ ⊕ (Dressed X Γ K N ⊕ J))) (v : Space3) :
    (ℓ.onTheWay γ level M ω s₀ s₁).strength i j s * (ℓ.onTheWay γ level M ω s₀ s₁).profile i j v =
      M.shake (atomLevel r x γ level j) (atomLevel r x γ level i) + conj (M.shake (atomLevel r x γ level i) (atomLevel r x γ level j)) := by
  refine (Lasers.Apart.apply (L := ℓ.emission γ level M ω) (p := fun _ => 1) (h := fun _ => 1) (emission_apart out) i j s v).trans ?_
  rw [emission_apply out, ite_eq_left (by rwa [add_sub_cancel]), M.shake_eq, M.shake_eq, FieldModes.virtual]
  simp only [Complex.ofReal_one, mul_one, map_add]
  ring

omit [Fintype K] [DecidableEq K] in
lemma side_everywhere {ε₁ ε₂ S : Type*} {P : Lasers ε₁ S} {Q : Lasers ε₂ S} (hP : P.Everywhere) (hQ : Q.Everywhere) : (P.side Q).Everywhere := fun i j => by
  rcases i with i | i <;> rcases j with j | j
  exacts [hP i j, ⟨0, fun _ => rfl⟩, ⟨0, fun _ => rfl⟩, hQ i j]

lemma around_everywhere {F : LightFields} {φ₁ φ₂ T s₀ D : ℝ} {photon : Space3} : (M.around (N := N) x γ F φ₁ φ₂ T s₀ (fun _ => 1) A photon D).Everywhere := fun i j => by
  rcases i with i | i <;> rcases j with j | j
  exacts [⟨0, fun _ => rfl⟩, ⟨1, fun v => by simp [FieldModes.around]⟩, ⟨1, fun v => by simp [FieldModes.around]⟩, ⟨0, fun _ => rfl⟩]

lemma levels_everywhere {F : LightFields} {φ₁ φ₂ T s₀ D : ℝ} {photon : Space3} : (M.levels level F φ₁ φ₂ T s₀ (fun _ => 1) A photon D ω).Everywhere := fun i j => ⟨1, fun v => by simp [FieldModes.levels]⟩

omit [Fintype K] [DecidableEq K] in
lemma light_everywhere {S ε : Type*} {F : LightFields} {φ₁ φ₂ T s₀ : ℝ} {E : Fin 2 ⊕ ρ → S → ℝ} {Q : Lasers ε S} {m : ε → Option ℤ} (hQ : Q.Everywhere) : (lightLasers F φ₁ φ₂ E Q r m T s₀ fun _ => 1).Everywhere := fun i j => by
  rcases i with i | i | i <;> rcases j with j | j | j
  all_goals first | exact hQ i j | exact ⟨((1 : ℝ) : ℂ), fun _ => rfl⟩

/-- It is the same everywhere. -/
lemma onTheWay_everywhere (s₀ s₁ : ℝ) : (ℓ.onTheWay γ level M ω s₀ s₁).Everywhere := by
  have one : (ℓ.emission γ level M ω).Everywhere := light_everywhere (side_everywhere around_everywhere levels_everywhere)
  intro i j
  by_cases c : M.virtual (atomLevel r x γ level) i j = 0
  · obtain ⟨y, hy⟩ := one i j
    exact ⟨y, fun v => by simp [onTheWay, Lasers.withFar, c, hy]⟩
  · exact ⟨1, fun v => by simp [onTheWay, Lasers.withFar, c]⟩

variable [Fintype ρ] [Fintype X] [Fintype Γ] [Fintype J]

/-- The emission of photons is a proper motion of one atom. -/
lemma emission_oneAtom : ∃ B, (ℓ.emission γ level M ω).OneAtom B 1 := by
  obtain ⟨M₁, h₁⟩ := M.around_oneAtom (N := N) (x := x) (γ := γ) (F := ℓ.mirror) (φ₁ := 0) (φ₂ := 0) (T := 0) (s₀ := 0) (A := A) (photon := ℓ.photon) (D := ℓ.mirror.D) (B := 1) (h := fun _ => 1) le_rfl continuous_const fun _ => by simp
  obtain ⟨M₂, h₂⟩ := M.levels_oneAtom (level := level) (F := ℓ.mirror) (φ₁ := 0) (φ₂ := 0) (T := 0) (s₀ := 0) (A := A) (photon := ℓ.photon) (D := ℓ.mirror.D) (ω := ω) (B := 1) (h := fun _ => 1) le_rfl continuous_const fun _ => by simp
  have h := ((h₁.mono (le_max_left M₁ M₂) (le_max_left 1 1)).side (h₂.mono (le_max_right M₁ M₂) (le_max_left 1 1)))
  obtain ⟨B, hB⟩ := Beams.oneAtom (B := 1) (F := ℓ.mirror) (A := A) h ℓ.rungs.join (φ := 0) (T := 0) (s₀ := 0) (g := fun _ => 1) continuous_const fun _ => le_rfl
  simp only [Real.sqrt_one, max_self] at hB
  exact ⟨B, hB⟩

/-- **On the way all of this is a proper motion.** -/
lemma onTheWay_wayLasers (out : ∀ f, (level f).block ≠ 0) (s₀ s₁ : ℝ) : WayLasers (ℓ.onTheWay γ level M ω s₀ s₁) := by
  obtain ⟨B, h⟩ := ℓ.emission_oneAtom (γ := γ) (level := level) (M := M) (ω := ω)
  obtain ⟨B', h'⟩ := (emission_apart out).oneAtom (p := fun _ => 1) (s₀ := s₀) (T := s₁ - s₀) (h := fun _ => 1) h continuous_const continuous_const fun _ => by simp
  exact ⟨⟨B', 1, h'⟩, onTheWay_everywhere s₀ s₁⟩

omit [Fintype ρ] [Fintype X] [Fintype Γ] [Fintype J] in
/-- The energies are those of the atom in the light. -/
lemma InField.emission_energy {photon : Space3} (e : ℓ.InField M γ photon) (i : Fin 2 ⊕ (ρ ⊕ (Dressed X Γ K N ⊕ J))) (κ : Space3) : (ℓ.emission γ level M ω).energy i κ = M.levelEnergy A ℓ.photon ℓ.mirror.D ω (atomLevel r x γ level i) κ := by
  have k : ℓ.around.energy = M.energies x γ A ℓ.photon ℓ.mirror.D := by rw [e.around_eq.1]; rfl
  refine Eq.trans ?_ (e.energy_eq (level := level) (ω := ω) i κ)
  change allEnergies (A.rungEnergy r) (Sum.elim (M.energies x γ A ℓ.photon ℓ.mirror.D) _) i κ = allEnergies (A.rungEnergy r) (Sum.elim ℓ.around.energy _) i κ
  rw [k]
  rfl

variable [DecidableEq (ρ ⊕ (Dressed X Γ K N ⊕ J))]

/-- **The same frequency is high enough for all light within `q`** with the detuning `D`: from there on the field changes the atom on the way as little as we like. -/
theorem exists_frequency_way_all (D q : ℝ) {D₁ : Set Space3} {R z : ℝ} (hR : ∀ κ ∈ D₁, ‖κ‖ ≤ R) (level : J → Level K N) (out : ∀ f, (level f).block ≠ 0) (hz : 0 < z) (T : ℝ) :
    ∃ ω₀ : ℝ, ∀ {M : FieldModes K} {photon : Space3} {ℓ : LightAtom A r (dressedRung (Γ := Γ) (K := K) (N := N) x)}, ℓ.InField M γ photon → ℓ.mirror.D = D → M.Within photon q →
      ∀ ω ≥ ω₀, ∀ s₀ s₁ : ℝ, s₀ ≤ s₁ → s₁ - s₀ ≤ T → IdleWay (ℓ.onTheWay γ level M ω s₀ s₁) D₁ s₀ s₁ z := by
  obtain ⟨Q, eQ⟩ : ∃ Q, Q = |q| * √(N + 1) := ⟨_, rfl⟩
  have Q0 : 0 ≤ Q := by rw [eQ]; positivity
  obtain ⟨k₀, hk₀⟩ := FieldModes.exists_energy_le A D R q (atomLevel r x γ level)
  obtain ⟨v, hv⟩ : ∃ v, v = (Fintype.card (Fin 2 ⊕ (ρ ⊕ (Dressed X Γ K N ⊕ J))) : ℝ) * (2 * Q) := ⟨_, rfl⟩
  have v0 : 0 ≤ v := by rw [hv]; positivity
  obtain ⟨n, hn⟩ : ∃ n, n = 2 * v + |T| * ((2 * v + v) * v + 0) := ⟨_, rfl⟩
  have n0 : 0 ≤ n := by rw [hn]; positivity
  refine ⟨k₀ + (n / z + 1) / 2, fun {M photon ℓ} e hD within ω hω s₀ s₁ hs hT => ⟨1, norm_one, fun a => ?_⟩⟩
  have hQ : ∀ n n' : Photons K N, ‖M.emit n n'‖ ≤ Q := fun n n' => (within.emit_le n n').trans (by rw [eQ]; exact mul_le_mul_of_nonneg_right (le_abs_self q) (Real.sqrt_nonneg _))
  have fall : ∀ a b : Level K N, ‖M.fall a b‖ ≤ Q := fun a b => by
    unfold FieldModes.fall; split_ifs
    · exact hQ _ _
    · simpa using Q0
  have hk : ∀ i, ∀ κ ∈ D₁, |M.levelEnergy A ℓ.photon ℓ.mirror.D 0 (atomLevel r x γ level i) κ| ≤ k₀ := fun i κ hκ => by
    have hp : ℓ.photon = photon := by obtain ⟨_, _, _, _, _, _, rfl⟩ := e; rfl
    rw [hp, hD]; exact hk₀ M photon within i κ (hR κ hκ)
  have G1 : n / z + 1 ≤ 2 * ω - 2 * k₀ := by linarith
  have G0 : 0 < 2 * ω - 2 * k₀ := lt_of_lt_of_le (by positivity) G1
  obtain ⟨B, h⟩ := ℓ.emission_oneAtom (γ := γ) (level := level) (M := M) (ω := ω)
  have near := NearIdeal.withFar (p := fun _ => 1) (p' := fun _ => 0) (h := fun _ => 1) (s₀ := s₀) (T := s₁ - s₀) (w₀ := v) (a := v) (b := v) (b' := 0) (G := 2 * ω - 2 * k₀) (emission_apart out) h (fun s => hasDerivAt_const s 1) continuous_const (fun _ => by simp) (u := fun _ => 0) measurable_const (sub_nonneg.2 hs) le_rfl (by linarith) v0
    (fun i => by rw [hv]; exact M.sum_virtual_le (fun n n' => hQ n' n) i) v0 G0 (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp) (fun κ hκ i j c => by
      rw [e.emission_energy, e.emission_energy]
      rcases M.virtual_ne_zero c with c | c
      · exact M.gap_of_block (M.rise_ne_zero c).2.2.1 (hk _ κ hκ) (hk _ κ hκ)
      · rw [abs_sub_comm]
        exact M.gap_of_block (M.rise_ne_zero c).2.2.1 (hk _ κ hκ) (hk _ κ hκ)) (fun s _ κ _ x => by
      rw [hv]
      refine Lasers.norm_turnRate_le (by positivity) (fun i j s v => ?_) _ s κ x
      rw [emission_apply out, two_mul]
      refine (norm_add_le _ _).trans (add_le_add (fall _ _) ?_)
      rw [RCLike.norm_conj]; exact fall _ _) (NearIdeal.of_stays h hs D₁ a fun i s => emission_eq_zero i a s)
  have small : 0 + farOff v v 0 (2 * ω - 2 * k₀) (s₁ - s₀) ≤ z := by
    rw [zero_add, farOff, div_le_iff₀ G0]
    have h1 : 2 * v + (s₁ - s₀) * ((2 * v + v) * v + 0) ≤ n := by
      rw [hn]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hT.trans (le_abs_self T)) (by positivity))
    have h2 : n = z * (n / z) := by field_simp
    refine h1.trans (h2.le.trans (mul_le_mul_of_nonneg_left (by linarith) hz.le))
  obtain ⟨W, tW, W0, hW⟩ := near
  exact ⟨W, tW, W0, fun κ hκ => (hW κ hκ).trans small⟩

/-- **For light with a high enough frequency the field changes the atom on the way as little as we like**, for a way that takes at most the time `T`. The energy that a virtual photon lacks is about twice that of the light, so it shifts the atom only a little, but this shift adds up over the flight. So a longer flight needs a higher frequency. -/
theorem InField.exists_frequency_way {photon : Space3} (e : ℓ.InField M γ photon) {D₁ : Set Space3} {R z : ℝ} (hR : ∀ κ ∈ D₁, ‖κ‖ ≤ R) (level : J → Level K N) (out : ∀ f, (level f).block ≠ 0) (hz : 0 < z) (T : ℝ) :
    ∃ ω₀ : ℝ, ∀ ω ≥ ω₀, ∀ s₀ s₁ : ℝ, s₀ ≤ s₁ → s₁ - s₀ ≤ T → IdleWay (ℓ.onTheWay γ level M ω s₀ s₁) D₁ s₀ s₁ z := by
  obtain ⟨q, hq⟩ := M.exists_within photon
  obtain ⟨ω₀, h⟩ := exists_frequency_way_all (A := A) (r := r) (x := x) (γ := γ) ℓ.mirror.D q hR level out hz T
  exact ⟨ω₀, h e rfl hq⟩

end Field

end LightAtom

end PhyslibColdAtoms.Scattering
