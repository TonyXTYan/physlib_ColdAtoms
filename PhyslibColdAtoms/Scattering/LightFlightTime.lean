/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.PlaneLight

/-!
# The flight time for atoms with the whole electric dipole coupling

## Overview

`DipoleAtom` takes the atoms with their whole electric dipole coupling up to `S`, in the limit of long flights. This file gives the flight a time. The error falls like `1/√t`, and what is left is how far the light is from ideal pulses.

## Key results

* `AtomLasers.Waves.exists_cover`, `exists_covers` : lasers that are sums of plane waves have finite numbers.
* `LightAtom.InField.waves` : **the whole electric dipole coupling is such a sum**, to the beams and to the modes of the field.
* `BraggBeams.IsGaussian.waves`, `BraggBeams.IsGaussian.exists_flightNumbers` : pulses in Gaussian beams meet all that is asked of the beams.
* `LongTail.exists_light_flight_time` : **there is a number `C`, and every flight of at least the time `(C (1 + 1/ε))²` has an `S` within `ε + 32 Z (2 + Z) ‖f‖²/P` of that of the model.**
* `exists_dipole_beams_flight_time` : **for any `Z > 0` such light exists.**

## Hypotheses

Those of `DipoleAtom` for the light and of `BeamFlight` for the pair. There is one pair per trial, and no force between the two atoms after the collision. The number `C` exists, but no value is given for it.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate ENNReal

/-! ## A. The numbers of the lasers of an atom -/

/-- **The lasers of an atom are sums of plane waves**, and all its states have the kinetic energy of the atom. -/
structure AtomLasers.Waves {A : FlyingAtom} {ρ : Type} [Fintype ρ] {B : ℝ} (k : AtomLasers A ρ Unit B) : Prop where
  kinetic : ∀ i, FlyingAtom.Kinetic₁ A.c (k.energy i)
  mirror : Planar fun _ : Unit => k.mirror ()
  split : Planar (k.split ())

/-- The energies of finitely many states with the same kinetic energy differ by slopes that are bounded. -/
lemma exists_kick {c : ℝ} (hc : 0 < c) {ι : Type*} [Finite ι] {E : ι → Space3 → ℝ} (h : ∀ i, FlyingAtom.Kinetic₁ c (E i)) :
    ∃ q, 0 ≤ q ∧ ∀ i j κ κ', |(E i κ - E j κ) - (E i κ' - E j κ')| ≤ 2 * c * q * ‖κ - κ'‖ := by
  choose b d e using h
  obtain ⟨q, hq⟩ := Finite.exists_le fun n : ι × ι => ‖b n.1 - b n.2‖
  refine ⟨|q| / (2 * c), by positivity, fun i j κ κ' => ?_⟩
  have e1 : (E i κ - E j κ) - (E i κ' - E j κ') = ⟪b i - b j, κ - κ'⟫_ℝ := by
    simp only [e, inner_sub_left, inner_sub_right]; ring
  rw [e1, mul_div_cancel₀ _ (by positivity : 2 * c ≠ 0)]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ((hq (i, j)).trans (le_abs_self q)) (norm_nonneg _))

/-- The sums of a row and of a column of strengths. -/
lemma sum_strength_le {ι : Type*} [Fintype ι] {S : Type*} {L : Lasers ι S} {M : ℝ} (h : ∀ i j s, ‖L.strength i j s‖ ≤ M) :
    (∀ i s, ∑ j, ‖L.strength i j s‖ ≤ Fintype.card ι * M) ∧ ∀ j s, ∑ i, ‖L.strength i j s‖ ≤ Fintype.card ι * M := by
  constructor <;> intro i s
  · refine (Finset.sum_le_sum fun j _ => h i j s).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · refine (Finset.sum_le_sum fun j _ => h j i s).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **Such lasers have finite numbers.** All numbers that are large enough cover them. -/
lemma AtomLasers.Waves.exists_cover {A : FlyingAtom} {ρ : Type} [Fintype ρ] {B : ℝ} {k : AtomLasers A ρ Unit B} (h : k.Waves) :
    ∃ a m n q : ℝ, ∀ K : FlightNumbers, a ≤ K.a → m ≤ K.m → n ≤ K.n → q ≤ K.q → A.c ≤ K.r → K.Cover k () := by
  obtain ⟨q, q0, hq⟩ := exists_kick A.c_pos h.kinetic
  obtain ⟨⟨a₁, h₁⟩, m₁, n₁, w₁⟩ := h.mirror
  obtain ⟨⟨a₂, h₂⟩, m₂, n₂, w₂⟩ := h.split
  refine ⟨max (Fintype.card (Fin 2 ⊕ ρ) * a₁) (Fintype.card (Fin 2 ⊕ ρ) * a₂), max m₁ m₂, max n₁ n₂, q, fun K ha hm hn hK hr => ?_⟩
  have t₁ := sum_strength_le (h₁ ())
  have t₂ := fun φ => sum_strength_le (h₂ φ)
  have a1 := (le_max_left _ _).trans ha
  have a2 := (le_max_right _ _).trans ha
  refine ⟨h.kinetic, fun i j κ κ' => (hq i j κ κ').trans ?_, fun i s => (t₁.1 i s).trans a1, fun i s => (t₁.2 i s).trans a1, fun i j => (w₁ () i j).mono ((le_max_left _ _).trans hm) ((le_max_left _ _).trans hn),
    fun φ i s => ((t₂ φ).1 i s).trans a2, fun φ i s => ((t₂ φ).2 i s).trans a2, fun φ i j => (w₂ φ i j).mono ((le_max_right _ _).trans hm) ((le_max_right _ _).trans hn)⟩
  have c0 := A.c_pos
  exact mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) hK q0 (by linarith)) (norm_nonneg _)

/-- Larger numbers bound an atom as well. -/
lemma FlightNumbers.Bound.larger {K : FlightNumbers} {A : FlyingAtom} (b : K.Bound A) {a m n q : ℝ} (ha : K.a ≤ a) (hm : K.m ≤ m) (hn : K.n ≤ n) (hq : K.q ≤ q) : ({ K with a := a, m := m, n := n, q := q } : FlightNumbers).Bound A :=
  ⟨fun s => (b.mirror_le s).trans (by linarith), fun s => (b.split_le s).trans (by linarith), b.mirror_waves.mono hm hn, b.split_waves.mono hm hn, b.c_le, b.kick_le.trans hq, b.part, b.mirror_end, b.split_start, b.split_end⟩

/-- **Numbers for both atoms of a pair and all their lasers**, with the same times. -/
lemma exists_covers {A₁ A₂ : FlyingAtom} {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] {B₁ B₂ : ℝ} {k₁ : AtomLasers A₁ ρ₁ Unit B₁} {k₂ : AtomLasers A₂ ρ₂ Unit B₂} (h₁ : k₁.Waves) (h₂ : k₂.Waves) {K : FlightNumbers} (o : K.Ordered) (b₁ : K.Bound A₁) (b₂ : K.Bound A₂) :
    ∃ K' : FlightNumbers, (K'.σ = K.σ ∧ K'.ρ₀ = K.ρ₀ ∧ K'.ρ₁ = K.ρ₁ ∧ K'.τ = K.τ) ∧ K'.Ordered ∧ K'.Bound A₁ ∧ K'.Bound A₂ ∧ K'.Cover k₁ () ∧ K'.Cover k₂ () := by
  obtain ⟨a₁, m₁, n₁, q₁, c₁⟩ := h₁.exists_cover
  obtain ⟨a₂, m₂, n₂, q₂, c₂⟩ := h₂.exists_cover
  have l : ∀ x y z : ℝ, x ≤ max x (max y z) := fun x y z => le_max_left _ _
  have r : ∀ x y z : ℝ, y ≤ max x (max y z) := fun x y z => (le_max_left _ _).trans (le_max_right _ _)
  have r' : ∀ x y z : ℝ, z ≤ max x (max y z) := fun x y z => (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨{ K with a := max K.a (max a₁ a₂), m := max K.m (max m₁ m₂), n := max K.n (max n₁ n₂), q := max K.q (max q₁ q₂) }, ⟨rfl, rfl, rfl, rfl⟩, ⟨o.w_pos, o.σ_le, o.ρ₀_nonneg, o.ρ_le, o.ρ₁_le⟩, b₁.larger (l _ _ _) (l _ _ _) (l _ _ _) (l _ _ _),
    b₂.larger (l _ _ _) (l _ _ _) (l _ _ _) (l _ _ _), c₁ _ (r _ _ _) (r _ _ _) (r _ _ _) (r _ _ _) b₁.c_le, c₂ _ (r' _ _ _) (r' _ _ _) (r' _ _ _) (r' _ _ _) b₂.c_le⟩

/-! ## B. The lasers of the light -/

lemma AtomLasers.Waves.always {A : FlyingAtom} {ρ : Type} [Fintype ρ] {B : ℝ} {k : AtomLasers A ρ Unit B} (h : k.Waves) {C : Fin 2 ⊕ ρ → Fin 2 ⊕ ρ → ℂ} {σ ρ₀ ρ' : ℝ} {hB : 1 ≤ B} {hM : (k.mirror ()).Apart C} {hS : ∀ φ, (k.split () φ).Apart C} :
    (k.always C σ ρ₀ ρ' hB hM hS).Waves := by
  obtain ⟨c, hc⟩ := Finite.exists_le fun n : (Fin 2 ⊕ ρ) × (Fin 2 ⊕ ρ) => ‖C n.1 n.2‖
  have one : WaveSum (fun _ : Space3 => ((1 : ℝ) : ℂ)) 1 0 := by simpa using waveSum_one (S := Space3) le_rfl le_rfl
  exact ⟨h.kinetic, h.mirror.withFar (C := fun _ => C) (fun _ i j => hc (i, j)) continuous_const _ _ one, h.split.withFar (C := fun _ => C) (fun _ i j => hc (i, j)) continuous_const _ _ one⟩

namespace LightAtom

variable {A : FlyingAtom}

/-- **The beams of an atom are sums of plane waves in their fields**, the roots of their profiles. -/
structure PlaneFields (A : FlyingAtom) (m n : ℝ) : Prop where
  mirror : WaveSum (fun v => ((√(A.mirrorProfile v) : ℝ) : ℂ)) m n
  split : WaveSum (fun v => ((√(A.splitProfile v) : ℝ) : ℂ)) m n

variable {ρ ε : Type} [Fintype ρ] [Fintype ε] [DecidableEq ρ] [DecidableEq ε] {r : ρ → ℤ} {q : ε → Option ℤ} {ℓ : LightAtom A r q} {D₁ : Set Space3} {B w w' V β Y gM gS a G m n : ℝ}

omit [DecidableEq ρ] [DecidableEq ε] in
/-- **The lasers of the whole atom, with the part of the light that turns against it, are sums of plane waves.** -/
lemma Counter.waves {x : ℓ.Counter} (hA : PlaneFields A m n) (f : x.Fast D₁ a G) (h : Planar fun _ : Unit => ℓ.around) (h' : Planar ℓ.around') (c : ℓ.Beams D₁ B w w' V β Y gM gS) : (x.lasers c).Waves := by
  have one : ∀ {y : Fin 2 ⊕ (ρ ⊕ ε) → Fin 2 ⊕ (ρ ⊕ ε) → ℂ} {z : ℝ}, (∀ i, ∑ j, ‖y i j‖ ≤ z) → ∀ i j, ‖y i j‖ ≤ z := fun h i j => (Finset.single_le_sum (fun j _ => norm_nonneg _) (Finset.mem_univ j)).trans (h i)
  refine ⟨ℓ.kinetic₁_energies, ?_, ?_⟩
  · exact (planar_light (φ₁ := fun _ => A.χ) h r q hA.mirror).withFar (C := fun _ => x.mirror) (fun _ => one f.mirror_row) (ℓ.mirror.continuous_shape.div_const 2) _ _ hA.mirror
  · exact (planar_light (φ₁ := fun φ => φ + A.freq * A.delay) h' r q hA.split).withFar (C := x.split) (fun φ => one (f.split_row φ)) (ℓ.split.continuous_shape.div_const 2) _ _ hA.split

/-- **How far the light of one atom is off**, with further couplings such as those of the virtual photons: `z` for the mirror pulse and `w` for the splitting pulse. -/
lemma Counter.exists_ideal {x : ℓ.Counter} (c : ℓ.Careful D₁ B w w' V β Y gM gS) (f : x.Fast D₁ a G) {σ ρ₀ ρ' : ℝ} (h₁ : A.mirror.duration ≤ σ) (h₂ : ρ₀ ≤ A.mirror.duration + A.delay) (h₃ : A.mirror.duration + A.delay + A.split.duration ≤ ρ')
    {C : Fin 2 ⊕ (ρ ⊕ ε) → Fin 2 ⊕ (ρ ⊕ ε) → ℂ} (i : ((x.lasers c.toBeams).mirror ()).Apart C) (i' : ∀ φ, ((x.lasers c.toBeams).split () φ).Apart C) {b v G' : ℝ} (S : (x.lasers c.toBeams).Shaken C D₁ b v G') :
    ∃ z u : ℝ, 0 ≤ z ∧ 0 ≤ u ∧ 2 * z + 4 * u = wholeOff ℓ w w' V β Y a G b v G' σ (ρ' - ρ₀) ∧ ((x.lasers c.toBeams).always C σ ρ₀ ρ' (le_max_left _ _) i i').Ideal D₁ σ ρ₀ ρ' z u := by
  have hσ : 0 ≤ σ := A.mirror.duration_nonneg.trans h₁
  have hρ : ρ₀ ≤ ρ' := h₂.trans ((le_add_of_nonneg_right A.split.duration_nonneg).trans h₃)
  have p := c.lightOff_nonneg A.mirror.duration_nonneg
  have p' := c.lightOff_nonneg A.split.duration_nonneg
  have s := c.shift_nonneg
  have k := farOff_nonneg c f A.mirror.duration_nonneg
  have k' := farOff_nonneg c f A.split.duration_nonneg
  have n := PhyslibColdAtoms.Scattering.farOff_nonneg S.a_nonneg S.v_nonneg le_rfl S.G_pos hσ
  have n' := PhyslibColdAtoms.Scattering.farOff_nonneg S.a_nonneg S.v_nonneg le_rfl S.G_pos (sub_nonneg.2 hρ)
  exact ⟨_, _, by positivity, by positivity, by rw [wholeOff, off, LightAtom.off]; ring, (ideal c f h₁ h₂ h₃).always (hB := le_max_left _ _) (hM := i) (hS := i') hσ hρ S⟩

section Levels

variable {X Γ K J : Type} [Fintype X] [Fintype Γ] [Fintype K] [Fintype J] [DecidableEq X] [DecidableEq Γ] [DecidableEq K] [DecidableEq J] {N : ℕ} {x : X → ℤ} {γ : Γ → ℤ} {M : FieldModes K} {photon : Space3} {ℓ : LightAtom A r (dressedRung (Γ := Γ) (K := K) (N := N) x)}

omit [Fintype ρ] [Fintype X] [Fintype Γ] [Fintype J] [DecidableEq ρ] [DecidableEq X] [DecidableEq Γ] [DecidableEq J] in
/-- All that couples the excited states and the further levels is a sum of plane waves. -/
lemma InField.planar (e : ℓ.InField M γ photon) (hA : PlaneFields A m n) (level : J → Level K N) (ω : ℝ) : (Planar fun _ : Unit => (ℓ.whole level M ω).around) ∧ Planar (ℓ.whole level M ω).around' := by
  obtain ⟨F, F', same, R, h, h', rfl⟩ := e
  exact ⟨(M.planar_around (φ₁ := fun _ => A.χ) x γ hA.mirror).side (M.planar_levels (φ₁ := fun _ => A.χ) level hA.mirror),
    (M.planar_around (φ₁ := fun φ => φ + A.freq * A.delay) x γ hA.split).side (M.planar_levels (φ₁ := fun φ => φ + A.freq * A.delay) level hA.split)⟩

omit [DecidableEq ρ] [DecidableEq X] [DecidableEq Γ] [DecidableEq J] in
/-- **The whole electric dipole coupling is a sum of plane waves**: to the beams, and to the modes of the field. -/
theorem InField.waves (e : ℓ.InField M γ photon) (hA : PlaneFields A m n) {level : J → Level K N} {ω : ℝ} {out : ∀ f, (level f).block ≠ 0} (f : (ℓ.wholeCounter γ level M ω out).Fast D₁ a G) (c : (ℓ.whole level M ω).Beams D₁ B w w' V β Y gM gS) (σ ρ₀ ρ' : ℝ) :
    (dipoleLasers γ out c σ ρ₀ ρ').Waves := by
  obtain ⟨h, h'⟩ := e.planar hA level ω
  exact (Counter.waves hA f h h' c).always

end Levels

end LightAtom

/-! ## C. Gaussian beams -/

/-- The field of a Gaussian beam is a Gaussian as well, wider by `√2`. -/
lemma sqrt_gaussian (κ₀ : Space3) (b : ℝ) (κ : Space3) : √((BeamProfile.gaussian κ₀ b).strength κ) = (BeamProfile.gaussian κ₀ (√2 * b)).strength κ := by
  simp only [BeamProfile.gaussian]
  rw [Real.sqrt_eq_rpow, ← Real.exp_mul, mul_pow, Real.sq_sqrt zero_le_two]
  congr 1; ring

/-- **A Gaussian beam is a sum of plane waves**, in its strength and in its field. -/
lemma BraggBeams.IsGaussian.waves {B : BraggBeams} {M : TwoMasses} {P₀ p p' : Space3} (h : B.IsGaussian M P₀ p p') (T₁ T₂ : ℝ) :
    ∃ m n : ℝ, (LightAtom.PlaneFields (B.flying₁ M P₀ p p' T₁) m n ∧ LightAtom.PlaneFields (B.flying₂ M P₀ p p' T₂) m n) ∧
      (WaveSum (fun v => ((B.flying₁ M P₀ p p' T₁).mirrorProfile v : ℂ)) m n ∧ WaveSum (fun v => ((B.flying₁ M P₀ p p' T₁).splitProfile v : ℂ)) m n) ∧
      WaveSum (fun v => ((B.flying₂ M P₀ p p' T₂).mirrorProfile v : ℂ)) m n ∧ WaveSum (fun v => ((B.flying₂ M P₀ p p' T₂).splitProfile v : ℂ)) m n := by
  obtain ⟨l, b, -, hb, -, rfl⟩ := h
  have s2 : 0 < √2 * b := by positivity
  have all : ∀ {c : ℝ}, 0 < c → ∃ m n : ℝ, ∀ κ₀ : Space3, WaveSum (fun v : Space3 => (((BeamProfile.gaussian κ₀ b).strength ((2 * c)⁻¹ • v) : ℝ) : ℂ)) m n ∧ WaveSum (fun v : Space3 => ((√((BeamProfile.gaussian κ₀ b).strength ((2 * c)⁻¹ • v)) : ℝ) : ℂ)) m n := fun {c} hc => by
    refine ⟨max (1 + √6 / (2 * c * b)) (1 + √6 / (2 * c * (√2 * b))), max (6 / (2 * c * b) ^ 2) (6 / (2 * c * (√2 * b)) ^ 2), fun κ₀ => ⟨(waveSum_gaussian_profile κ₀ hb hc).mono (le_max_left _ _) (le_max_left _ _), ?_⟩⟩
    simp only [sqrt_gaussian]
    exact (waveSum_gaussian_profile κ₀ s2 hc).mono (le_max_right _ _) (le_max_right _ _)
  obtain ⟨m₁, n₁, h₁⟩ := all ((BraggBeams.gaussian l M P₀ p p' b).flying₁ M P₀ p p' T₁).c_pos
  obtain ⟨m₂, n₂, h₂⟩ := all ((BraggBeams.gaussian l M P₀ p p' b).flying₂ M P₀ p p' T₂).c_pos
  have l' := fun {g : Space3 → ℂ} (h : WaveSum g m₁ n₁) => h.mono (le_max_left m₁ m₂) (le_max_left n₁ n₂)
  have r' := fun {g : Space3 → ℂ} (h : WaveSum g m₂ n₂) => h.mono (le_max_right m₁ m₂) (le_max_right n₁ n₂)
  exact ⟨max m₁ m₂, max n₁ n₂, ⟨⟨l' (h₁ _).2, l' (h₁ _).2⟩, r' (h₂ _).2, r' (h₂ _).2⟩, ⟨l' (h₁ _).1, l' (h₁ _).1⟩, r' (h₂ _).1, r' (h₂ _).1⟩

/-- **Pulses in Gaussian beams have finite numbers**, for any times `σ`, `ρ₀` and `ρ'` around them. -/
theorem BraggBeams.IsGaussian.exists_flightNumbers {B : BraggBeams} {M : TwoMasses} {P₀ p p' : Space3} (h : B.IsGaussian M P₀ p p') (hp : p ≠ p') {T₁ T₂ σ ρ₀ ρ' : ℝ} (r0 : 0 ≤ ρ₀)
    (g₁ : B.lasers.mirror₁.duration ≤ σ) (g₂ : B.lasers.mirror₂.duration ≤ σ) (j₁ : ρ₀ ≤ B.lasers.mirror₁.duration + T₁) (j₂ : ρ₀ ≤ B.lasers.mirror₂.duration + T₂)
    (g₃ : B.lasers.mirror₁.duration + T₁ + B.lasers.split₁.duration ≤ ρ') (g₄ : B.lasers.mirror₂.duration + T₂ + B.lasers.split₂.duration ≤ ρ') :
    ∃ K : FlightNumbers, (K.σ = σ ∧ K.ρ₀ = ρ₀ ∧ K.ρ₁ = ρ' ∧ K.τ = max σ ρ') ∧ K.Ordered ∧ K.Bound (B.flying₁ M P₀ p p' T₁) ∧ K.Bound (B.flying₂ M P₀ p p' T₂) := by
  obtain ⟨m, n, -, ⟨w₁, w₂⟩, w₃, w₄⟩ := h.waves T₁ T₂
  obtain ⟨l, b, c, hb, hc, rfl⟩ := h
  have c₁ := ((BraggBeams.gaussian l M P₀ p p' b).flying₁ M P₀ p p' T₁).c_pos
  have c₂ := ((BraggBeams.gaussian l M P₀ p p' b).flying₂ M P₀ p p' T₂).c_pos
  have q0 : 0 < ‖p - p'‖ := norm_pos_iff.2 (sub_ne_zero.2 hp)
  have e : ‖-p - -p'‖ = ‖p - p'‖ := by rw [← norm_neg]; congr 1; abel
  obtain ⟨u, hu⟩ : ∃ u, u = min (2 * ((BraggBeams.gaussian l M P₀ p p' b).flying₁ M P₀ p p' T₁).c * ‖p - p'‖) (2 * ((BraggBeams.gaussian l M P₀ p p' b).flying₂ M P₀ p p' T₂).c * ‖p - p'‖) := ⟨_, rfl⟩
  refine ⟨⟨c / 2, m, n, max ((BraggBeams.gaussian l M P₀ p p' b).flying₁ M P₀ p p' T₁).c ((BraggBeams.gaussian l M P₀ p p' b).flying₂ M P₀ p p' T₂).c, ‖p - p'‖, u, σ, ρ₀, ρ', max σ ρ', 1, 1⟩, ⟨rfl, rfl, rfl, rfl⟩,
    ⟨?_, le_max_left _ _, r0, ?_, le_max_right _ _⟩, ⟨fun s => ?_, fun s => ?_, w₁, w₂, le_max_left _ _, le_rfl, ?_, g₁, j₁, g₃⟩, fun s => ?_, fun s => ?_, w₃, w₄, le_max_right _ _, e.le, ?_, g₂, j₂, g₄⟩
  · rw [hu]; exact lt_min (by positivity) (by positivity)
  · exact j₁.trans ((le_add_of_nonneg_right (BraggBeams.gaussian l M P₀ p p' b).lasers.split₁.duration_nonneg).trans g₃)
  · exact (hc s).1.trans_eq (by ring)
  · exact (hc s).2.2.1.trans_eq (by ring)
  · rw [hu]; exact min_le_left _ _
  · exact (hc s).2.1.trans_eq (by ring)
  · exact (hc s).2.2.2.trans_eq (by ring)
  · rw [hu]
    refine (min_le_right _ _).trans_eq ?_
    change _ = 2 * _ * ‖-p - -p'‖
    rw [e]

/-! ## D. After a collision -/

namespace LongTail

variable {L : LongTail} {D R : ℝ} (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6) (M : TwoMasses)
  {F : Space3 → SquareIntegrable} (hF2 : Integrable fun P => ‖F P‖ ^ 2) {G : Space3 → Space3 → ℂ} (hG : IsFinal hR hD M F G)

/-- **The flight time for lasers that are sums of plane waves.** -/
theorem exists_waves_flight_time {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂] {κ₁ κ₂ A : ℝ} (hF : SmoothBeam κ₁ κ₂ A F) {K : FlightNumbers} (o : K.Ordered) (B : BraggBeams) (P₀ p p' : Space3) (T₁ T₂ : ℝ)
    (b₁ : K.Bound (B.flying₁ M P₀ p p' T₁)) (b₂ : K.Bound (B.flying₂ M P₀ p p' T₂)) {E : Fin 2 × Fin 2 → Set (Space3 × Space3)} (mE : ∀ i, MeasurableSet (E i))
    {S : Set (Both Space3 Space3)} (mS : MeasurableSet S) {β : ℝ} (hβ : 0 ≤ β) (aE : ∀ i, EdgeArea (bothIn (E i)) β) (aS : EdgeArea S β)
    {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (hf : f = fun i => (memLp_near_final hR hD M hF2 hG p p' (mE i) i).toLp _) (hP : 0 < pairsIn S f)
    {B₁ B₂ : ℝ} {k₁ : AtomLasers (B.flying₁ M P₀ p p' T₁) ρ₁ Unit B₁} {k₂ : AtomLasers (B.flying₂ M P₀ p p' T₂) ρ₂ Unit B₂} (h₁ : k₁.Waves) (h₂ : k₂.Waves) {D₁ D₂ : Set Space3} {z₁ z₂ w₁ w₂ Z : ℝ} (z0 : 0 ≤ z₁ + z₂) (w0 : 0 ≤ w₁ + w₂)
    (hZ : 2 * (z₁ + z₂) + 4 * (w₁ + w₂) ≤ Z) (i₁ : k₁.Ideal D₁ K.σ K.ρ₀ K.ρ₁ z₁ w₁) (i₂ : k₂.Ideal D₂ K.σ K.ρ₀ K.ρ₁ z₂ w₂) (window : ∀ i, ∀ κ ∈ bothIn (E i), κ.fst ∈ D₁ ∧ κ.snd ∈ D₂) :
    ∃ C, 0 ≤ C ∧ ∀ {ε t : ℝ}, 0 < ε → K.τ ≤ t → (C * (1 + 1 / ε)) ^ 2 ≤ t →
    ∀ {Φ : Space3 → Space3 → ℂ}, IsWaveOfPair M t (fun P => flight hR hD M.c_pos t (F P)) Φ → ∀ {ψ : Fin 2 × Fin 2 → Packet (Both Space3 Space3)},
    (∀ i, ψ i =ᵐ[volume] fun κ => ph (t * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) * nearSelected p p' (E i) Φ i κ) →
    ∀ {a b : ℝ → ℝ → ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)}, (∀ φ₁ φ₂, k₁.Flight k₂ () () t K.σ K.ρ₀ K.ρ₁ φ₁ φ₂ (a φ₁ φ₂) (b φ₁ φ₂)) → (∀ φ₁ φ₂, a φ₁ φ₂ 0 = extend ψ) →
    ∀ a₀ a₁ b₀ b₁ : ℝ, |countCHSH (fun φ₁ φ₂ i j => countIn S (b φ₁ φ₂ K.ρ₁ (rung₂ (i, j)))) a₀ a₁ b₀ b₁ -
      countCHSH (fun φ₁ φ₂ i j => ∫ κ in S, modelCount (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) φ₁ φ₂ (fun n => f n) 0 i j κ) a₀ a₁ b₀ b₁| ≤ ε + 32 * (Z * (2 + Z) * sizeOf₂ f ^ 2) / pairsIn S f := by
  obtain ⟨K', ⟨eσ, e₀, e₁, eτ⟩, o', b₁', b₂', c₁, c₂⟩ := exists_covers h₁ h₂ o b₁ b₂
  rw [← eσ, ← e₀, ← e₁] at i₁ i₂
  have k := exists_near_flight_time hR hD M hF2 hG hF o' B P₀ p p' T₁ T₂ b₁' b₂' mE mS hβ aE aS hf hP c₁ c₂ z0 w0 hZ i₁ i₂ window
  rwa [eσ, e₀, e₁, eτ] at k

/-- **The flight time for atoms with the whole electric dipole coupling** to the beams of light and to the modes of the quantum field. `Z` is how far the light of both atoms is off, `P = pairsIn S f` is the number of selected pairs per trial, and `f` is the final wave of the collision near the paths. -/
theorem exists_light_flight_time {ρ₁ ρ₂ X₁ X₂ Γ₁ Γ₂ K₁ K₂ J₁ J₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [Fintype X₁] [Fintype X₂] [Fintype Γ₁] [Fintype Γ₂] [Fintype K₁] [Fintype K₂] [Fintype J₁] [Fintype J₂] [DecidableEq K₁] [DecidableEq K₂]
    {N₁ N₂ : ℕ} [DecidableEq (ρ₁ ⊕ (Dressed X₁ Γ₁ K₁ N₁ ⊕ J₁))] [DecidableEq (ρ₂ ⊕ (Dressed X₂ Γ₂ K₂ N₂ ⊕ J₂))] {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {x₁ : X₁ → ℤ} {x₂ : X₂ → ℤ} {γ₁ : Γ₁ → ℤ} {γ₂ : Γ₂ → ℤ} {M₁ : FieldModes K₁} {M₂ : FieldModes K₂} {photon₁ photon₂ : Space3}
    {κ₁ κ₂ A : ℝ} (hF : SmoothBeam κ₁ κ₂ A F) {K : FlightNumbers} (o : K.Ordered) (B : BraggBeams) (P₀ p p' : Space3) (T₁ T₂ : ℝ)
    (b₁ : K.Bound (B.flying₁ M P₀ p p' T₁)) (b₂ : K.Bound (B.flying₂ M P₀ p p' T₂)) {E : Fin 2 × Fin 2 → Set (Space3 × Space3)} (mE : ∀ i, MeasurableSet (E i))
    {S : Set (Both Space3 Space3)} (mS : MeasurableSet S) {β : ℝ} (hβ : 0 ≤ β) (aE : ∀ i, EdgeArea (bothIn (E i)) β) (aS : EdgeArea S β)
    {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (hf : f = fun i => (memLp_near_final hR hD M hF2 hG p p' (mE i) i).toLp _) (hP : 0 < pairsIn S f)
    {ℓ₁ : LightAtom (B.flying₁ M P₀ p p' T₁) r₁ (dressedRung (Γ := Γ₁) (K := K₁) (N := N₁) x₁)} {ℓ₂ : LightAtom (B.flying₂ M P₀ p p' T₂) r₂ (dressedRung (Γ := Γ₂) (K := K₂) (N := N₂) x₂)} (e₁ : ℓ₁.InField M₁ γ₁ photon₁) (e₂ : ℓ₂.InField M₂ γ₂ photon₂)
    {m₁ n₁ m₂ n₂ : ℝ} (l₁ : LightAtom.PlaneFields (B.flying₁ M P₀ p p' T₁) m₁ n₁) (l₂ : LightAtom.PlaneFields (B.flying₂ M P₀ p p' T₂) m₂ n₂) {level₁ : J₁ → Level K₁ N₁} {level₂ : J₂ → Level K₂ N₂} {ω₁ ω₂ : ℝ} {out₁ : ∀ f, (level₁ f).block ≠ 0} {out₂ : ∀ f, (level₂ f).block ≠ 0}
    {D₁ D₂ : Set Space3} {C₁ C₂ w₁ w₁' V₁ β₁ Y₁ gM₁ gS₁ a₁ G₁ d₁ v₁ G₁' w₂ w₂' V₂ β₂ Y₂ gM₂ gS₂ a₂ G₂ d₂ v₂ G₂' : ℝ}
    (c₁ : (ℓ₁.whole level₁ M₁ ω₁).Careful D₁ C₁ w₁ w₁' V₁ β₁ Y₁ gM₁ gS₁) (c₂ : (ℓ₂.whole level₂ M₂ ω₂).Careful D₂ C₂ w₂ w₂' V₂ β₂ Y₂ gM₂ gS₂) (f₁ : (ℓ₁.wholeCounter γ₁ level₁ M₁ ω₁ out₁).Fast D₁ a₁ G₁) (f₂ : (ℓ₂.wholeCounter γ₂ level₂ M₂ ω₂ out₂).Fast D₂ a₂ G₂)
    (S₁ : ((ℓ₁.wholeCounter γ₁ level₁ M₁ ω₁ out₁).lasers c₁.toBeams).Shaken (M₁.virtual (LightAtom.atomLevel r₁ x₁ γ₁ level₁)) D₁ d₁ v₁ G₁')
    (S₂ : ((ℓ₂.wholeCounter γ₂ level₂ M₂ ω₂ out₂).lasers c₂.toBeams).Shaken (M₂.virtual (LightAtom.atomLevel r₂ x₂ γ₂ level₂)) D₂ d₂ v₂ G₂') {Z : ℝ}
    (hZ : LightAtom.Counter.wholeOff (ℓ₁.whole level₁ M₁ ω₁) w₁ w₁' V₁ β₁ Y₁ a₁ G₁ d₁ v₁ G₁' K.σ (K.ρ₁ - K.ρ₀) + LightAtom.Counter.wholeOff (ℓ₂.whole level₂ M₂ ω₂) w₂ w₂' V₂ β₂ Y₂ a₂ G₂ d₂ v₂ G₂' K.σ (K.ρ₁ - K.ρ₀) ≤ Z)
    (window : ∀ i, ∀ κ ∈ bothIn (E i), κ.fst ∈ D₁ ∧ κ.snd ∈ D₂) :
    ∃ C, 0 ≤ C ∧ ∀ {ε t : ℝ}, 0 < ε → K.τ ≤ t → (C * (1 + 1 / ε)) ^ 2 ≤ t →
    ∀ {Φ : Space3 → Space3 → ℂ}, IsWaveOfPair M t (fun P => flight hR hD M.c_pos t (F P)) Φ → ∀ {ψ : Fin 2 × Fin 2 → Packet (Both Space3 Space3)},
    (∀ i, ψ i =ᵐ[volume] fun κ => ph (t * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) * nearSelected p p' (E i) Φ i κ) →
    ∀ {a b : ℝ → ℝ → ℝ → (Fin 2 ⊕ (ρ₁ ⊕ (Dressed X₁ Γ₁ K₁ N₁ ⊕ J₁))) × (Fin 2 ⊕ (ρ₂ ⊕ (Dressed X₂ Γ₂ K₂ N₂ ⊕ J₂))) → Packet (Both Space3 Space3)},
      (∀ φ₁ φ₂, (LightAtom.dipoleLasers γ₁ out₁ c₁.toBeams K.σ K.ρ₀ K.ρ₁).Flight (LightAtom.dipoleLasers γ₂ out₂ c₂.toBeams K.σ K.ρ₀ K.ρ₁) () () t K.σ K.ρ₀ K.ρ₁ φ₁ φ₂ (a φ₁ φ₂) (b φ₁ φ₂)) → (∀ φ₁ φ₂, a φ₁ φ₂ 0 = extend ψ) →
    ∀ a₀ a₁ b₀ b₁ : ℝ, |countCHSH (fun φ₁ φ₂ i j => countIn S (b φ₁ φ₂ K.ρ₁ (rung₂ (i, j)))) a₀ a₁ b₀ b₁ -
      countCHSH (fun φ₁ φ₂ i j => ∫ κ in S, modelCount (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) φ₁ φ₂ (fun n => f n) 0 i j κ) a₀ a₁ b₀ b₁| ≤ ε + 32 * (Z * (2 + Z) * sizeOf₂ f ^ 2) / pairsIn S f := by
  classical
  have same : ∀ {ρ : Type} [Fintype ρ] {d d' : DecidableEq ρ} {A' : FlyingAtom} {C : ℝ} {k : AtomLasers A' ρ Unit C} {D : Set Space3} {z u : ℝ}, @AtomLasers.Ideal ρ _ d A' C k D K.σ K.ρ₀ K.ρ₁ z u → @AtomLasers.Ideal ρ _ d' A' C k D K.σ K.ρ₀ K.ρ₁ z u :=
    fun {_ _ d d' _ _ _ _ _ _} h => by rwa [Subsingleton.elim d d'] at h
  obtain ⟨z₁, u₁, z0, u0, s₁, i₁⟩ := LightAtom.Counter.exists_ideal c₁ f₁ b₁.mirror_end b₁.split_start b₁.split_end (LightAtom.virtual_apart_mirror out₁) (LightAtom.virtual_apart_split out₁) S₁
  obtain ⟨z₂, u₂, z0', u0', s₂, i₂⟩ := LightAtom.Counter.exists_ideal c₂ f₂ b₂.mirror_end b₂.split_start b₂.split_end (LightAtom.virtual_apart_mirror out₂) (LightAtom.virtual_apart_split out₂) S₂
  exact exists_waves_flight_time hR hD M hF2 hG hF o B P₀ p p' T₁ T₂ b₁ b₂ mE mS hβ aE aS hf hP (e₁.waves l₁ f₁ c₁.toBeams _ _ _) (e₂.waves l₂ f₂ c₂.toBeams _ _ _) (add_nonneg z0 z0') (add_nonneg u0 u0') (by linarith) (same i₁) (same i₂) window

end LongTail

/-! ## E. Such light exists -/

/-- **Light that is good enough for flights of a finite time exists**, for any `ε > 0`. The first part is that of `exists_dipole_beams`: pulses in Gaussian beams, and atoms with the whole electric dipole coupling to these beams and to the modes `M₁` and `M₂`. From some frequency `ω₀` on the lasers of both atoms are off by at most `ε`.
Then for any smooth beam of pairs and any selections in the window with an edge of finite area there is a number `C`, and every flight of a time `t ≥ (C (1 + 1/ε'))²` has an `S` within `ε' + 32 ε (2 + ε) ‖f‖²/P` of that of the model for the final momenta. `P` is the number of selected pairs per trial, and `‖f‖²` that of all pairs near the paths. -/
theorem exists_dipole_beams_flight_time {ε : ℝ} (hε : 0 < ε) : ∃ θ₀ > (0 : ℝ), ∀ (M : TwoMasses) (P₀ : Space3) {p p' : Space3} {w : ℝ}, p ≠ p' → 0 < w → w ≤ θ₀ * ‖p' - p‖ →
    ∃ E : PulseErrors, E.cost (M.ħ * ‖p' - p‖ * w / M.total) ≤ ε ∧ E.mismatch ^ 2 ≤ ε ∧
      ∀ {r₀ : ℝ}, 0 < r₀ → ∀ {η : ℝ}, 2 * (w + η) ≤ ‖p' - p‖ → ∀ (photon₁ photon₂ : Space3) (red₁ red₂ : Bool) {K₁ K₂ : Type} [Fintype K₁] [Fintype K₂] [DecidableEq K₁] [DecidableEq K₂] (M₁ : FieldModes K₁) (M₂ : FieldModes K₂), ∃ B : BraggBeams, (B.sequence M).Fits E 0 P₀ p p' (Metric.ball P₀ w) r₀ ∧
        ∀ {T₁ T₂ σ ρ₀ ρ' : ℝ}, 0 ≤ ρ₀ → B.lasers.mirror₁.duration ≤ σ → B.lasers.mirror₂.duration ≤ σ → ρ₀ ≤ B.lasers.mirror₁.duration + T₁ → ρ₀ ≤ B.lasers.mirror₂.duration + T₂ →
          B.lasers.mirror₁.duration + T₁ + B.lasers.split₁.duration ≤ ρ' → B.lasers.mirror₂.duration + T₂ + B.lasers.split₂.duration ≤ ρ' →
        ∀ {ρ₁ ρ₂ X₁ X₂ Γ₁ Γ₂ J₁ J₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [Fintype X₁] [Fintype X₂] [Fintype Γ₁] [Fintype Γ₂] [Fintype J₁] [Fintype J₂] {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {x₁ : X₁ → ℤ} {x₂ : X₂ → ℤ} {γ₁ : Γ₁ → ℤ} {γ₂ : Γ₂ → ℤ} (N₁ N₂ : ℕ)
          [DecidableEq (ρ₁ ⊕ (Dressed X₁ Γ₁ K₁ N₁ ⊕ J₁))] [DecidableEq (ρ₂ ⊕ (Dressed X₂ Γ₂ K₂ N₂ ⊕ J₂))] (level₁ : J₁ → Level K₁ N₁) (level₂ : J₂ → Level K₂ N₂) (out₁ : ∀ f, (level₁ f).block ≠ 0) (out₂ : ∀ f, (level₂ f).block ≠ 0),
          Rungs r₁ (fun b => some (x₁ b)) → Rungs r₂ (fun b => some (x₂ b)) → Function.Injective γ₁ → Function.Injective γ₂ → Function.Injective level₁ → Function.Injective level₂ →
          ∃ (ℓ₁ : LightAtom (B.flying₁ M P₀ p p' T₁) r₁ (dressedRung (Γ := Γ₁) (K := K₁) (N := N₁) x₁)) (ℓ₂ : LightAtom (B.flying₂ M P₀ p p' T₂) r₂ (dressedRung (Γ := Γ₂) (K := K₂) (N := N₂) x₂)) (w₁ V₁ Y w₂ V₂ ω₀ : ℝ),
            ℓ₁.InField M₁ γ₁ photon₁ ∧ ℓ₂.InField M₂ γ₂ photon₂ ∧ (ℓ₁.mirror.D < 0 ↔ red₁ = true) ∧ (ℓ₂.mirror.D < 0 ↔ red₂ = true) ∧ ∀ ω₁ ≥ ω₀, ∀ ω₂ ≥ ω₀,
              ∃ (c₁ : (ℓ₁.whole level₁ M₁ ω₁).Beams ((fun κ => κ.fst) '' bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) 1 w₁ 0 V₁ M₁.rate Y 1 1)
                (c₂ : (ℓ₂.whole level₂ M₂ ω₂).Beams ((fun κ => κ.snd) '' bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) 1 w₂ 0 V₂ M₂.rate Y 1 1),
              ∀ {L : LongTail} {D R : ℝ} (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6) {F : Space3 → SquareIntegrable} (hF2 : Integrable fun P => ‖F P‖ ^ 2) {G : Space3 → Space3 → ℂ} (hG : LongTail.IsFinal hR hD M F G) {κ₁ κ₂ A : ℝ}, SmoothBeam κ₁ κ₂ A F →
              ∀ {E' : Fin 2 × Fin 2 → Set (Space3 × Space3)} (mE : ∀ i, MeasurableSet (E' i)), (∀ i, bothIn (E' i) ⊆ bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) → ∀ {S : Set (Both Space3 Space3)}, MeasurableSet S → ∀ {β : ℝ}, 0 ≤ β → (∀ i, EdgeArea (bothIn (E' i)) β) → EdgeArea S β →
              ∀ {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)}, f = (fun i => (LongTail.memLp_near_final hR hD M hF2 hG p p' (mE i) i).toLp _) → 0 < pairsIn S f →
              ∃ C, 0 ≤ C ∧ ∀ {ε' t : ℝ}, 0 < ε' → max σ ρ' ≤ t → (C * (1 + 1 / ε')) ^ 2 ≤ t →
              ∀ {Φ : Space3 → Space3 → ℂ}, IsWaveOfPair M t (fun P => LongTail.flight hR hD M.c_pos t (F P)) Φ → ∀ {ψ : Fin 2 × Fin 2 → Packet (Both Space3 Space3)},
              (∀ i, ψ i =ᵐ[volume] fun κ => ph (t * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) * nearSelected p p' (E' i) Φ i κ) →
              ∀ {a b : ℝ → ℝ → ℝ → (Fin 2 ⊕ (ρ₁ ⊕ (Dressed X₁ Γ₁ K₁ N₁ ⊕ J₁))) × (Fin 2 ⊕ (ρ₂ ⊕ (Dressed X₂ Γ₂ K₂ N₂ ⊕ J₂))) → Packet (Both Space3 Space3)},
                (∀ φ₁ φ₂, (LightAtom.dipoleLasers γ₁ out₁ c₁ σ ρ₀ ρ').Flight (LightAtom.dipoleLasers γ₂ out₂ c₂ σ ρ₀ ρ') () () t σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂) (b φ₁ φ₂)) → (∀ φ₁ φ₂, a φ₁ φ₂ 0 = extend ψ) →
              ∀ a₀ a₁ b₀ b₁ : ℝ, |countCHSH (fun φ₁ φ₂ i j => countIn S (b φ₁ φ₂ ρ' (rung₂ (i, j)))) a₀ a₁ b₀ b₁ -
                countCHSH (fun φ₁ φ₂ i j => ∫ κ in S, modelCount (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) φ₁ φ₂ (fun n => f n) 0 i j κ) a₀ a₁ b₀ b₁| ≤ ε' + 32 * (ε * (2 + ε) * sizeOf₂ f ^ 2) / pairsIn S f := by
  obtain ⟨θ₀, hθ, h⟩ := exists_dipole_beams hε
  refine ⟨θ₀, hθ, fun M P₀ p p' w hp hw hwq => ?_⟩
  obtain ⟨E, cost, mis, h⟩ := h M P₀ hp hw hwq
  refine ⟨E, cost, mis, fun {r₀} hr₀ η hη photon₁ photon₂ red₁ red₂ K₁ K₂ _ _ _ _ M₁ M₂ => ?_⟩
  obtain ⟨B, gB, -, fits, h⟩ := h hr₀ η photon₁ photon₂ red₁ red₂ M₁ M₂
  refine ⟨B, fits, fun {T₁ T₂ σ ρ₀ ρ'} r0 g₁ g₂ j₁ j₂ g₃ g₄ ρ₁ ρ₂ X₁ X₂ Γ₁ Γ₂ J₁ J₂ _ _ _ _ _ _ _ _ r₁ r₂ x₁ x₂ γ₁ γ₂ N₁ N₂ _ _ level₁ level₂ out₁ out₂ R₁ R₂ inj₁ inj₂ il₁ il₂ => ?_⟩
  obtain ⟨ℓ₁, ℓ₂, w₁, V₁, Y, w₂, V₂, ω₀, e₁, e₂, d₁, d₂, h⟩ := h T₁ T₂ σ ρ₀ ρ' N₁ N₂ level₁ level₂ out₁ out₂ R₁ R₂ inj₁ inj₂ il₁ il₂
  refine ⟨ℓ₁, ℓ₂, w₁, V₁, Y, w₂, V₂, ω₀, e₁, e₂, d₁, d₂, fun ω₁ h₁ ω₂ h₂ => ?_⟩
  obtain ⟨-, -, c₁, c₂, a₁, G₁, a₂, G₂, b₁, v₁, G₁', b₂, v₂, G₂', f₁, f₂, S₁, S₂, off⟩ := h ω₁ h₁ ω₂ h₂
  obtain ⟨u₁, u₂⟩ := careful_of_beams hp hη c₁ c₂
  obtain ⟨m, n, ⟨l₁, l₂⟩, -⟩ := gB.waves T₁ T₂
  obtain ⟨K, ⟨rfl, rfl, rfl, eτ⟩, o, k₁, k₂⟩ := gB.exists_flightNumbers hp r0 g₁ g₂ j₁ j₂ g₃ g₄
  refine ⟨c₁, c₂, fun {L D R} hR hD F hF2 G hG κ₁ κ₂ A hF E' mE sub S mS β hβ aE aS f hf hP => ?_⟩
  have key := LongTail.exists_light_flight_time hR hD M hF2 hG hF o B P₀ p p' T₁ T₂ k₁ k₂ mE mS hβ aE aS hf hP e₁ e₂ l₁ l₂ u₁ u₂ f₁ f₂ S₁ S₂ off fun i κ hκ => ⟨⟨κ, sub i hκ, rfl⟩, κ, sub i hκ, rfl⟩
  rwa [eτ] at key

end PhyslibColdAtoms.Scattering
