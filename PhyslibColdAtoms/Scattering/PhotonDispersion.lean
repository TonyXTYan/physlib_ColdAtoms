/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.FieldFlightTime

/-!
# Photons with the frequency `ω = c k`

## Overview

In `FieldFlightTime` the frequency of the light, the momentum of its photons and the detuning are numbers of their own. For real photons they aren't: a photon with the momentum `k` has the frequency `c‖k‖/ħ`. This file joins them, for both beams of each atom and for all modes of the quantum field. The momentum `k₀` of a photon at the resonance of the
atom is given. The speed of light `c` is a number that may be large, and the resonance then has the frequency `ck₀/ħ`.

The two beams have different frequencies, so their photons have momenta of different lengths, and the difference of the two momenta is the kick `p' - p` of the pulse. Two such momenta exist when `‖p' - p‖ < 2k₀`.

## Key results

* `exists_two_norms` : two spheres in space meet.
* `FlyingAtom.Dispersion` : **all photons have the frequency `c‖k‖/ħ`.** `FlyingAtom.exists_dispersion` : for fast enough light there are such beams and such modes when `‖p' - p‖ < 2k₀`, with modes in any directions.
* `exists_flight_time_dispersion` : **for any `ε > 0` there are such pulses and a number `C`. For every flight of at least the time `(C (1 + 1/ε'))²` there is a speed, and for all light that is faster `S` is within `ε' + 32 ε (2 + ε) ‖f‖²/P` of that of the model.**

## Hypotheses

Those of `FieldFlightTime`. The speed of light that is enough has no value here, and it depends on the flight time; `ShiftFlightTime` removes that, with a field that also acts on the first flight. It is large against the other speeds only, so this is a limit of slow atoms and not a statement on the light of one atom. The rate of the emission and the distance of the modes from the resonance are at most `q`, whatever `c` is. Each beam is a
wave with one photon momentum and a profile of its strength across space. Its profile isn't derived from Maxwell's equations.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate ENNReal

/-! ## A. Two photon momenta -/

/-- Every vector in space has a unit vector at a right angle to it. -/
lemma exists_unit_orthogonal (d : Space3) : ∃ n : Space3, ‖n‖ = 1 ∧ ⟪d, n⟫_ℝ = 0 := by
  have h1 : Module.finrank ℝ (ℝ ∙ d) ≤ 1 := by simpa using finrank_span_le_card (R := ℝ) ({d} : Set Space3)
  have h2 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ d)
  have h3 : Module.finrank ℝ Space3 = 3 := by simp [Space3]
  have h4 : 0 < Module.finrank ℝ (ℝ ∙ d)ᗮ := by omega
  have := Module.finrank_pos_iff.1 h4
  obtain ⟨⟨n, hn⟩, h0⟩ := exists_ne (0 : (ℝ ∙ d)ᗮ)
  have n0 : n ≠ 0 := fun h => h0 (Subtype.ext h)
  refine ⟨(‖n‖⁻¹ : ℝ) • n, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 n0)], ?_⟩
  rw [real_inner_smul_right, (Submodule.mem_orthogonal_singleton_iff_inner_right.1 hn), mul_zero]

/-- **Two spheres meet** when the distance of their centres is between the difference and the sum of their radii. -/
lemma exists_two_norms {d : Space3} {r₁ r₂ : ℝ} (h₁ : 0 ≤ r₁) (h₂ : 0 ≤ r₂) (hd : 0 < ‖d‖) (h : |r₁ - r₂| ≤ ‖d‖) (h' : ‖d‖ ≤ r₁ + r₂) : ∃ k : Space3, ‖k‖ = r₁ ∧ ‖k - d‖ = r₂ := by
  obtain ⟨n, n1, hn⟩ := exists_unit_orthogonal d
  obtain ⟨x, hx⟩ : ∃ x, x = (r₁ ^ 2 - r₂ ^ 2 + ‖d‖ ^ 2) / (2 * ‖d‖) := ⟨_, rfl⟩
  have e0 : 2 * ‖d‖ * x = r₁ ^ 2 - r₂ ^ 2 + ‖d‖ ^ 2 := by rw [hx]; field_simp
  have b : 0 ≤ r₁ ^ 2 - x ^ 2 := by
    have a := abs_le.1 h
    have p1 : 0 ≤ 2 * ‖d‖ * (r₁ - x) := by nlinarith [mul_nonneg (show 0 ≤ r₂ - (‖d‖ - r₁) by linarith) (show 0 ≤ r₂ + (‖d‖ - r₁) + 0 by linarith)]
    have p2 : 0 ≤ 2 * ‖d‖ * (r₁ + x) := by nlinarith [mul_nonneg (show 0 ≤ ‖d‖ + r₁ - r₂ by linarith) (show 0 ≤ ‖d‖ + r₁ + r₂ by linarith)]
    have q1 := nonneg_of_mul_nonneg_right p1 (by positivity)
    have q2 := nonneg_of_mul_nonneg_right p2 (by positivity)
    nlinarith
  have s := Real.sq_sqrt b
  have hdn : ⟪n, d⟫_ℝ = 0 := by rw [real_inner_comm]; exact hn
  refine ⟨(x / ‖d‖) • d + √(r₁ ^ 2 - x ^ 2) • n, ?_, ?_⟩
  · rw [← sq_eq_sq₀ (norm_nonneg _) h₁, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, hn, n1, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, sq_abs, s, mul_pow, sq_abs]
    field_simp; ring
  · rw [← sq_eq_sq₀ (norm_nonneg _) h₂, show (x / ‖d‖) • d + √(r₁ ^ 2 - x ^ 2) • n - d = (x / ‖d‖ - 1) • d + √(r₁ ^ 2 - x ^ 2) • n by module, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, hn, n1, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, sq_abs, s, mul_pow, sq_abs]
    field_simp; nlinarith

/-! ## B. The dispersion relation -/

/-- **All photons have the frequency `ω = v‖k‖`**, with `v = c/ħ` for the speed of light `c` and the momentum `k` of a photon. The resonance of the atom has the frequency `vk₀`. The first beam is `D` above it, with the photon momentum `photon`. The second beam has the photon momentum `photon - (p' - p)`, and its frequency is lower by that of the
Bragg resonance. The mode `k` is above the resonance by its `offset`. -/
structure FlyingAtom.Dispersion {K : Type} (A : FlyingAtom) (M : FieldModes K) (photon : Space3) (v k₀ D : ℝ) : Prop where
  first : v * k₀ + D = v * ‖photon‖
  second : v * k₀ + D - A.freq = v * ‖photon - (A.p' - A.p)‖
  modes : ∀ k, v * k₀ + M.offset k = v * ‖M.momentum k‖

/-- **For fast enough light such photons exist**, if the photon at the resonance has more than half of the momentum `‖p' - p‖` that both beams together give to the atom. The modes may have any couplings `g`, any directions `n` and any frequencies up to `b` from the resonance. -/
theorem FlyingAtom.exists_dispersion (A : FlyingAtom) {k₀ : ℝ} (D b : ℝ) (hd : A.p ≠ A.p') (hk : ‖A.p' - A.p‖ < 2 * k₀) :
    ∃ v₀ > (0 : ℝ), ∀ v ≥ v₀, ∀ {K : Type} (g : K → ℂ) (offset : K → ℝ) (n : K → Space3), (∀ k, |offset k| ≤ b) → (∀ k, ‖n k‖ = 1) →
      ∃ (M : FieldModes K) (photon : Space3), A.Dispersion M photon v k₀ D ∧ M.g = g ∧ M.offset = offset ∧ ∀ k, ∃ r : ℝ, 0 ≤ r ∧ M.momentum k = r • n k := by
  have d0 : 0 < ‖A.p' - A.p‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hd))
  have k0 : 0 < k₀ := by linarith
  obtain ⟨s, hs⟩ : ∃ s, s = min (‖A.p' - A.p‖) (min (2 * k₀ - ‖A.p' - A.p‖) k₀) := ⟨_, rfl⟩
  have s0 : 0 < s := by rw [hs]; exact lt_min d0 (lt_min (by linarith) k0)
  have s1 : s ≤ ‖A.p' - A.p‖ := by rw [hs]; exact min_le_left _ _
  have s2 : s ≤ 2 * k₀ - ‖A.p' - A.p‖ := by rw [hs]; exact (min_le_right _ _).trans (min_le_left _ _)
  have s3 : s ≤ k₀ := by rw [hs]; exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨(2 * |D| + |A.freq| + |b| + 1) / s, by positivity, fun v hv => ?_⟩
  have v0 : 0 < v := lt_of_lt_of_le (by positivity) hv
  rw [ge_iff_le, div_le_iff₀ s0] at hv
  have small : ∀ {y : ℝ}, |y| ≤ 2 * |D| + |A.freq| + |b| → |y / v| ≤ s := fun {y} hy => by
    rw [abs_div, abs_of_pos v0, div_le_iff₀ v0]; linarith
  have e : ∀ y : ℝ, v * k₀ + y = v * (k₀ + y / v) := fun y => by field_simp
  have beams : ∃ photon : Space3, v * k₀ + D = v * ‖photon‖ ∧ v * k₀ + D - A.freq = v * ‖photon - (A.p' - A.p)‖ := by
    have a1 := abs_nonneg D; have a2 := abs_nonneg A.freq; have a3 := abs_nonneg b
    have c1 := abs_le.1 (small (y := D) (by linarith))
    have c2 := abs_le.1 (small (y := D - A.freq) ((abs_sub _ _).trans (by linarith)))
    have c3 := abs_le.1 (small (y := A.freq) (by linarith))
    have c4 := abs_le.1 (small (y := 2 * D - A.freq) ((abs_sub _ _).trans (by rw [abs_mul, abs_two]; linarith)))
    have e3 : D / v - (D - A.freq) / v = A.freq / v := by ring
    have e4 : D / v + (D - A.freq) / v = (2 * D - A.freq) / v := by ring
    obtain ⟨k, h1, h2⟩ := exists_two_norms (d := A.p' - A.p) (r₁ := k₀ + D / v) (r₂ := k₀ + (D - A.freq) / v) (by linarith) (by linarith) d0 (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith)
    exact ⟨k, by rw [h1, e], by rw [h2, ← e]; ring⟩
  intro K g offset n ho hn
  obtain ⟨photon, h1, h2⟩ := beams
  refine ⟨⟨fun k => (k₀ + offset k / v) • n k, offset, g⟩, photon, ⟨h1, h2, fun k => ?_⟩, rfl, rfl, fun k => ⟨k₀ + offset k / v, ?_, rfl⟩⟩
  all_goals have c := abs_le.1 (small (y := offset k) ((ho k).trans (by linarith [le_abs_self b, abs_nonneg D, abs_nonneg A.freq])))
  · change v * k₀ + offset k = v * ‖(k₀ + offset k / v) • n k‖
    rw [norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_nonneg (by linarith), e]
  · linarith

/-- The bounds on such light. -/
lemma FlyingAtom.Dispersion.within {K : Type} [Fintype K] {A : FlyingAtom} {M : FieldModes K} {photon : Space3} {v k₀ D b : ℝ} (h : A.Dispersion M photon v k₀ D) (k0 : 0 ≤ k₀) (v0 : 0 < v) (hD : |D| ≤ v) (hb : b ≤ v) (b0 : 0 ≤ b) (ho : ∀ k, |M.offset k| ≤ b) (hr : M.rate ≤ b) : ‖photon‖ ≤ k₀ + 1 ∧ M.Within photon (k₀ + 1 + b) := by
  have one : ∀ {x y : ℝ}, v * k₀ + y = v * x → |y| ≤ v → x ≤ k₀ + 1 := fun {x y} e hy => by
    refine le_of_mul_le_mul_left ?_ v0
    linarith [le_abs_self y]
  have h1 := one h.first hD
  exact ⟨h1, by linarith, fun k => (one (h.modes k) ((ho k).trans hb)).trans (by linarith), fun k => (ho k).trans (by linarith), hr.trans (by linarith)⟩

/-- Fast enough light has frequencies above any `Ω`. -/
lemma exists_fast (Ω D₁ D₂ q : ℝ) {k₁ k₂ : ℝ} (h₁ : 0 < k₁) (h₂ : 0 < k₂) : ∃ v₀ > (0 : ℝ), |D₁| ≤ v₀ ∧ |D₂| ≤ v₀ ∧ q ≤ v₀ ∧ (∀ v, v₀ ≤ v → Ω ≤ v * k₁ + D₁) ∧ ∀ v, v₀ ≤ v → Ω ≤ v * k₂ + D₂ := by
  have big : ∀ {v₀ D k : ℝ}, 0 < k → (|Ω| + |D|) / k ≤ v₀ → ∀ v, v₀ ≤ v → Ω ≤ v * k + D := fun {v₀ D k} hk h v hv => by
    have := (div_le_iff₀ hk).1 (h.trans hv)
    linarith [le_abs_self Ω, neg_abs_le D]
  have p₁ : 0 ≤ (|Ω| + |D₁|) / k₁ := by positivity
  have p₂ : 0 ≤ (|Ω| + |D₂|) / k₂ := by positivity
  have a₁ := abs_nonneg D₁; have a₂ := abs_nonneg D₂; have a₃ := abs_nonneg q; have a₄ := le_abs_self q
  exact ⟨|D₁| + |D₂| + |q| + 1 + (|Ω| + |D₁|) / k₁ + (|Ω| + |D₂|) / k₂, by positivity, by linarith, by linarith, by linarith, big h₁ (by linarith), big h₂ (by linarith)⟩

/-! ## C. The flight time -/

/-- **`S` after a finite flight for two atoms in the quantum field, when all photons have the frequency `ω = c k`.** The first part is that of `exists_light_beams`. `k₁` and `k₂` are the momenta of a photon at the resonance of the two atoms, and `D₁` and `D₂` the detunings of their first beams. `C` depends neither on the speed of light `c` nor on the
modes. For all light that is faster than some `c₀`, `S` is within `ε' + 32 ε (2 + ε) ‖f‖²/P` of that of the model, for all beams and modes with the dispersion relation, a rate of emission up to `q` and frequencies up to `q` from the resonance. Such beams and modes exist for each `c` above `c₀`, with any couplings and any directions of the modes. -/
theorem exists_flight_time_dispersion {ε : ℝ} (hε : 0 < ε) : ∃ θ₀ > (0 : ℝ), ∀ (M : TwoMasses) (P₀ : Space3) {p p' : Space3} {w : ℝ}, p ≠ p' → 0 < w → w ≤ θ₀ * ‖p' - p‖ →
    ∃ E : PulseErrors, E.cost (M.ħ * ‖p' - p‖ * w / M.total) ≤ ε ∧ E.mismatch ^ 2 ≤ ε ∧
      ∀ {r₀ : ℝ}, 0 < r₀ → ∀ {η : ℝ}, 2 * (w + η) ≤ ‖p' - p‖ → ∀ {k₁ k₂ q : ℝ}, ‖p' - p‖ < 2 * k₁ → ‖p' - p‖ < 2 * k₂ → 0 ≤ q → ∀ (red₁ red₂ : Bool), ∃ B : BraggBeams, (B.sequence M).Fits E 0 P₀ p p' (Metric.ball P₀ w) r₀ ∧
        ∀ {T₁ T₂ σ ρ₀ ρ' : ℝ}, 0 ≤ ρ₀ → B.lasers.mirror₁.duration ≤ σ → B.lasers.mirror₂.duration ≤ σ → ρ₀ ≤ B.lasers.mirror₁.duration + T₁ → ρ₀ ≤ B.lasers.mirror₂.duration + T₂ →
          B.lasers.mirror₁.duration + T₁ + B.lasers.split₁.duration ≤ ρ' → B.lasers.mirror₂.duration + T₂ + B.lasers.split₂.duration ≤ ρ' →
        ∃ D₁ D₂ w₁ V₁ Y w₂ V₂ : ℝ, (D₁ < 0 ↔ red₁ = true) ∧ (D₂ < 0 ↔ red₂ = true) ∧
        ∀ {ρ₁ ρ₂ X₁ X₂ Γ₁ Γ₂ K₁ K₂ J₁ J₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [Fintype X₁] [Fintype X₂] [Fintype Γ₁] [Fintype Γ₂] [Fintype K₁] [Fintype K₂] [Fintype J₁] [Fintype J₂] [DecidableEq K₁] [DecidableEq K₂] {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {x₁ : X₁ → ℤ} {x₂ : X₂ → ℤ} {γ₁ : Γ₁ → ℤ} {γ₂ : Γ₂ → ℤ} (N₁ N₂ : ℕ)
          [DecidableEq (ρ₁ ⊕ (Dressed X₁ Γ₁ K₁ N₁ ⊕ J₁))] [DecidableEq (ρ₂ ⊕ (Dressed X₂ Γ₂ K₂ N₂ ⊕ J₂))] (level₁ : J₁ → Level K₁ N₁) (level₂ : J₂ → Level K₂ N₂) (out₁ : ∀ f, (level₁ f).block ≠ 0) (out₂ : ∀ f, (level₂ f).block ≠ 0),
          Rungs r₁ (fun b => some (x₁ b)) → Rungs r₂ (fun b => some (x₂ b)) → Function.Injective γ₁ → Function.Injective γ₂ → Function.Injective level₁ → Function.Injective level₂ →
              ∀ {L : LongTail} {D R : ℝ} (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6) {F : Space3 → SquareIntegrable} (hF2 : Integrable fun P => ‖F P‖ ^ 2) {G : Space3 → Space3 → ℂ} (hG : LongTail.IsFinal hR hD M F G) {κ₁ κ₂ A : ℝ}, SmoothBeam κ₁ κ₂ A F →
              ∀ {E' : Fin 2 × Fin 2 → Set (Space3 × Space3)} (mE : ∀ i, MeasurableSet (E' i)), (∀ i, bothIn (E' i) ⊆ bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) → ∀ {S : Set (Both Space3 Space3)}, MeasurableSet S → ∀ {β : ℝ}, 0 ≤ β → (∀ i, EdgeArea (bothIn (E' i)) β) → EdgeArea S β →
              ∀ {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)}, f = (fun i => (LongTail.memLp_near_final hR hD M hF2 hG p p' (mE i) i).toLp _) → 0 < pairsIn S f →
              ∃ C, 0 ≤ C ∧ ∀ {ε' t : ℝ}, 0 < ε' → max σ ρ' ≤ t → (C * (1 + 1 / ε')) ^ 2 ≤ t → ∃ c₀ > (0 : ℝ), ∀ c ≥ c₀,
              (∀ (g : K₁ → ℂ) (offset : K₁ → ℝ) (n : K₁ → Space3), (∀ k, |offset k| ≤ q) → (∀ k, ‖n k‖ = 1) → ∃ (M₁ : FieldModes K₁) (photon₁ : Space3), (B.flying₁ M P₀ p p' T₁).Dispersion M₁ photon₁ (c / M.ħ) k₁ D₁ ∧ M₁.g = g ∧ M₁.offset = offset ∧ ∀ k, ∃ r : ℝ, 0 ≤ r ∧ M₁.momentum k = r • n k) ∧
              (∀ (g : K₂ → ℂ) (offset : K₂ → ℝ) (n : K₂ → Space3), (∀ k, |offset k| ≤ q) → (∀ k, ‖n k‖ = 1) → ∃ (M₂ : FieldModes K₂) (photon₂ : Space3), (B.flying₂ M P₀ p p' T₂).Dispersion M₂ photon₂ (c / M.ħ) k₂ D₂ ∧ M₂.g = g ∧ M₂.offset = offset ∧ ∀ k, ∃ r : ℝ, 0 ≤ r ∧ M₂.momentum k = r • n k) ∧
              ∀ {M₁ : FieldModes K₁} {M₂ : FieldModes K₂} {photon₁ photon₂ : Space3},
              (B.flying₁ M P₀ p p' T₁).Dispersion M₁ photon₁ (c / M.ħ) k₁ D₁ → (B.flying₂ M P₀ p p' T₂).Dispersion M₂ photon₂ (c / M.ħ) k₂ D₂ → (∀ k, |M₁.offset k| ≤ q) → (∀ k, |M₂.offset k| ≤ q) → M₁.rate ≤ q → M₂.rate ≤ q →
              ∃ (ℓ₁ : LightAtom (B.flying₁ M P₀ p p' T₁) r₁ (dressedRung (Γ := Γ₁) (K := K₁) (N := N₁) x₁)) (ℓ₂ : LightAtom (B.flying₂ M P₀ p p' T₂) r₂ (dressedRung (Γ := Γ₂) (K := K₂) (N := N₂) x₂)), ℓ₁.InField M₁ γ₁ photon₁ ∧ ℓ₂.InField M₂ γ₂ photon₂ ∧ ℓ₁.mirror.D = D₁ ∧ ℓ₂.mirror.D = D₂ ∧
              ∃ (c₁ : (ℓ₁.whole level₁ M₁ (c / M.ħ * k₁ + D₁)).Beams ((fun κ => κ.fst) '' bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) 1 w₁ 0 V₁ q Y 1 1)
                (c₂ : (ℓ₂.whole level₂ M₂ (c / M.ħ * k₂ + D₂)).Beams ((fun κ => κ.snd) '' bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) 1 w₂ 0 V₂ q Y 1 1),
              ∀ {Φ : Space3 → Space3 → ℂ}, IsWaveOfPair M t (fun P => LongTail.flight hR hD M.c_pos t (F P)) Φ → ∀ {ψ : Fin 2 × Fin 2 → Packet (Both Space3 Space3)},
              (∀ i, ψ i =ᵐ[volume] fun κ => ph (t * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) * nearSelected p p' (E' i) Φ i κ) →
              ∀ {a e b : ℝ → ℝ → ℝ → (Fin 2 ⊕ (ρ₁ ⊕ (Dressed X₁ Γ₁ K₁ N₁ ⊕ J₁))) × (Fin 2 ⊕ (ρ₂ ⊕ (Dressed X₂ Γ₂ K₂ N₂ ⊕ J₂))) → Packet (Both Space3 Space3)},
                (∀ φ₁ φ₂, WayPulses ((LightAtom.dipoleLasers γ₁ out₁ c₁ σ ρ₀ ρ').mirror ()) (ℓ₁.onTheWay γ₁ level₁ M₁ (c / M.ħ * k₁ + D₁) σ (t + ρ₀)) ((LightAtom.dipoleLasers γ₁ out₁ c₁ σ ρ₀ ρ').split () φ₁)
                  ((LightAtom.dipoleLasers γ₂ out₂ c₂ σ ρ₀ ρ').mirror ()) (ℓ₂.onTheWay γ₂ level₂ M₂ (c / M.ħ * k₂ + D₂) σ (t + ρ₀)) ((LightAtom.dipoleLasers γ₂ out₂ c₂ σ ρ₀ ρ').split () φ₂) t (2 * t) σ ρ₀ ρ' (a φ₁ φ₂) (e φ₁ φ₂) (b φ₁ φ₂)) → (∀ φ₁ φ₂, a φ₁ φ₂ 0 = extend ψ) →
              ∀ a₀ a₁ b₀ b₁ : ℝ, |countCHSH (fun φ₁ φ₂ i j => countIn S (b φ₁ φ₂ ρ' (rung₂ (i, j)))) a₀ a₁ b₀ b₁ -
                countCHSH (fun φ₁ φ₂ i j => ∫ κ in S, modelCount (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) φ₁ φ₂ (fun n => f n) 0 i j κ) a₀ a₁ b₀ b₁| ≤ ε' + 32 * (ε * (2 + ε) * sizeOf₂ f ^ 2) / pairsIn S f := by
  classical
  obtain ⟨θ₀, hθ, h⟩ := exists_light_beams_all (ε := ε / 4) (by positivity)
  refine ⟨θ₀, hθ, fun M P₀ p p' w hp hw hwq => ?_⟩
  obtain ⟨E, cost, mis, h⟩ := h M P₀ hp hw hwq
  refine ⟨E, by linarith, by linarith, fun {r₀} hr₀ {η} hη {k₁ k₂ q} kick₁ kick₂ q0 red₁ red₂ => ?_⟩
  have k0₁ : 0 < k₁ := by linarith [norm_nonneg (p' - p)]
  have k0₂ : 0 < k₂ := by linarith [norm_nonneg (p' - p)]
  obtain ⟨B, gB, -, fits, h⟩ := h hr₀ η (q := max k₁ k₂ + 1) (β₁ := q) (β₂ := q) (by positivity) q0 q0 red₁ red₂
  refine ⟨B, fits, fun {T₁ T₂ σ ρ₀ ρ'} r0 g₁ g₂ j₁ j₂ g₃ g₄ => ?_⟩
  obtain ⟨F₁, F₂, w₁, V₁, Y, w₂, V₂, d₁, d₂, h⟩ := h T₁ T₂
  refine ⟨F₁.D, F₂.D, w₁, V₁, Y, w₂, V₂, d₁, d₂, ?_⟩
  intro ρ₁ ρ₂ X₁ X₂ Γ₁ Γ₂ K₁ K₂ J₁ J₂ _ _ _ _ _ _ _ _ _ _ _ _ r₁ r₂ x₁ x₂ γ₁ γ₂ N₁ N₂ _ _ level₁ level₂ out₁ out₂ R₁ R₂ inj₁ inj₂ il₁ il₂ L D R hR hD F hF2 G hG κ₁ κ₂ A hF E' mE sub S mS β hβ aE aS f hf hP
  obtain ⟨m, n, ⟨l₁, l₂⟩, -⟩ := gB.waves T₁ T₂
  obtain ⟨K, ⟨rfl, rfl, rfl, eτ⟩, o, n₁, n₂⟩ := gB.exists_flightNumbers hp r0 g₁ g₂ j₁ j₂ g₃ g₄
  rw [← eτ]
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = max k₁ k₂ + 1 + q := ⟨_, rfl⟩
  have ball₁ : ∀ κ ∈ (fun κ : Both Space3 Space3 => κ.fst) '' bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)), ‖κ‖ ≤ ‖P₀‖ + w + |η| := by rintro _ ⟨κ, hκ, rfl⟩; exact (M.norm_selected_le hκ).1
  have ball₂ : ∀ κ ∈ (fun κ : Both Space3 Space3 => κ.snd) '' bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)), ‖κ‖ ≤ ‖P₀‖ + w + |η| := by rintro _ ⟨κ, hκ, rfl⟩; exact (M.norm_selected_le hκ).2
  obtain ⟨C, C0, main⟩ := LongTail.exists_field_flight hR hD M hF2 hG (r₁ := r₁) (r₂ := r₂) (x₁ := x₁) (x₂ := x₂) (γ₁ := γ₁) (γ₂ := γ₂) hF o B P₀ p p' T₁ T₂ n₁ n₂ mE mS hβ aE aS hf hP l₁ l₂ out₁ out₂ ball₁ ball₂ (fun i κ hκ => ⟨⟨κ, sub i hκ, rfl⟩, κ, sub i hκ, rfl⟩) F₁ F₁ F₂ F₂ Q 1 1 w₁ 0 V₁ q Y 1 1 w₂ 0 V₂ q Y 1 1 hε
  obtain ⟨o₁, a₁⟩ := LightAtom.exists_frequency_all (A := B.flying₁ M P₀ p p' T₁) (r := r₁) (x := x₁) (γ := γ₁) (level := level₁) (B := 1) (w := w₁) (w' := 0) (V := V₁) (β := q) (Y := Y) (gM := 1) (gS := 1) (z := ε / 16) F₁ F₁ Q ball₁ inj₁ il₁ out₁ (by positivity)
  obtain ⟨o₂, a₂⟩ := LightAtom.exists_frequency_all (A := B.flying₂ M P₀ p p' T₂) (r := r₂) (x := x₂) (γ := γ₂) (level := level₂) (B := 1) (w := w₂) (w' := 0) (V := V₂) (β := q) (Y := Y) (gM := 1) (gS := 1) (z := ε / 16) F₂ F₂ Q ball₂ inj₂ il₂ out₂ (by positivity)
  obtain ⟨u₁, b₁⟩ := LightAtom.exists_frequency_dipole_all (A := B.flying₁ M P₀ p p' T₁) (r := r₁) (x := x₁) (γ := γ₁) (B := 1) (w := w₁) (w' := 0) (V := V₁) (β := q) (Y := Y) (gM := 1) (gS := 1) (z := ε / 16) F₁ F₁ Q ball₁ level₁ out₁ (by positivity) K.σ K.ρ₀ K.ρ₁
  obtain ⟨u₂, b₂⟩ := LightAtom.exists_frequency_dipole_all (A := B.flying₂ M P₀ p p' T₂) (r := r₂) (x := x₂) (γ := γ₂) (B := 1) (w := w₂) (w' := 0) (V := V₂) (β := q) (Y := Y) (gM := 1) (gS := 1) (z := ε / 16) F₂ F₂ Q ball₂ level₂ out₂ (by positivity) K.σ K.ρ₀ K.ρ₁
  refine ⟨C, C0, fun {ε' t} hε' hτ ht => ?_⟩
  obtain ⟨ω', main⟩ := main hε' hτ ht
  obtain ⟨Ω, hΩ⟩ : ∃ Ω, Ω = max ω' (max (max o₁ o₂) (max u₁ u₂)) := ⟨_, rfl⟩
  have Ω0 : ω' ≤ Ω := by rw [hΩ]; exact le_max_left _ _
  have Ω1 : o₁ ≤ Ω := by rw [hΩ]; exact ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have Ω2 : o₂ ≤ Ω := by rw [hΩ]; exact ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have Ω3 : u₁ ≤ Ω := by rw [hΩ]; exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have Ω4 : u₂ ≤ Ω := by rw [hΩ]; exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  obtain ⟨v₀, v0, vD₁, vD₂, vq, big₁, big₂⟩ := exists_fast Ω F₁.D F₂.D q k0₁ k0₂
  obtain ⟨v₁, v1, lit₁⟩ := (B.flying₁ M P₀ p p' T₁).exists_dispersion F₁.D q hp kick₁
  obtain ⟨v₂, v2, lit₂⟩ := (B.flying₂ M P₀ p p' T₂).exists_dispersion (k₀ := k₂) F₂.D q (fun h => hp (neg_injective h)) (by
    change ‖-p' - -p‖ < _; rwa [neg_sub_neg, norm_sub_rev])
  refine ⟨M.ħ * max v₀ (max v₁ v₂), mul_pos M.ħ_pos (lt_max_of_lt_left v0), fun c hc => ?_⟩
  obtain ⟨v, hv⟩ : ∃ v, v = c / M.ħ := ⟨_, rfl⟩
  have big : max v₀ (max v₁ v₂) ≤ v := by rw [hv, le_div_iff₀ M.ħ_pos, mul_comm]; exact hc
  have vv := (le_max_left _ _).trans big
  rw [← hv]
  refine ⟨lit₁ v (((le_max_left _ _).trans (le_max_right _ _)).trans big), lit₂ v (((le_max_right _ _).trans (le_max_right _ _)).trans big), fun {M₁ M₂ photon₁ photon₂} s₁ s₂ of₁ of₂ hr₁ hr₂ => ?_⟩
  obtain ⟨m₁, i₁⟩ := s₁.within k0₁.le (v0.trans_le vv) (vD₁.trans vv) (vq.trans vv) q0 of₁ hr₁
  obtain ⟨m₂, i₂⟩ := s₂.within k0₂.le (v0.trans_le vv) (vD₂.trans vv) (vq.trans vv) q0 of₂ hr₂
  have i₁ : M₁.Within photon₁ Q := i₁.mono (by rw [hQ]; linarith [le_max_left k₁ k₂])
  have i₂ : M₂.Within photon₂ Q := i₂.mono (by rw [hQ]; linarith [le_max_right k₁ k₂])
  obtain ⟨ℓ₁, ℓ₂, e₁, e₂, f₁, f₂, c₁, c₂, off⟩ := h N₁ N₂ M₁ M₂ (m₁.trans (by linarith [le_max_left k₁ k₂])) (m₂.trans (by linarith [le_max_right k₁ k₂])) hr₁ hr₂ R₁ R₂ inj₁ inj₂
  refine ⟨ℓ₁, ℓ₂, e₁, e₂, by rw [f₁.1], by rw [f₂.1], c₁.whole level₁ _, c₂.whole level₂ _, ?_⟩
  have big₁ := big₁ v vv
  have big₂ := big₂ v vv
  obtain ⟨y₁, G₁, r₁, t₁⟩ := a₁ e₁ f₁.1 f₁.2 i₁ c₁ _ (Ω1.trans big₁)
  obtain ⟨y₂, G₂, r₂, t₂⟩ := a₂ e₂ f₂.1 f₂.2 i₂ c₂ _ (Ω2.trans big₂)
  obtain ⟨y₁', v₁, G₁', S₁, t₁'⟩ := b₁ e₁ f₁.1 f₁.2 i₁ c₁ _ (Ω3.trans big₁)
  obtain ⟨y₂', v₂, G₂', S₂, t₂'⟩ := b₂ e₂ f₂.1 f₂.2 i₂ c₂ _ (Ω4.trans big₂)
  obtain ⟨h₁, h₂⟩ := careful_of_beams hp hη (c₁.whole level₁ (v * k₁ + F₁.D)) (c₂.whole level₂ (v * k₂ + F₂.D))
  obtain ⟨z₁, z₁', q₁, good₁⟩ := LightAtom.exists_good h₁ r₁ S₁ n₁.mirror_end n₁.split_start n₁.split_end
  obtain ⟨z₂, z₂', q₂, good₂⟩ := LightAtom.exists_good h₂ r₂ S₂ n₂.mirror_end n₂.split_start n₂.split_end
  unfold LightAtom.Counter.wholeOff at q₁ q₂
  have total : 2 * (z₁ + z₂) + 4 * (z₁' + z₂') ≤ ε / 2 := by linarith
  intro Φ hΦ ψ start a e b fly begins
  exact main _ (Ω0.trans big₁) _ (Ω0.trans big₂) e₁ e₂ f₁.1 f₁.2 f₂.1 f₂.2 i₁ i₂ _ _ good₁ good₂ total hΦ start fly begins

end PhyslibColdAtoms.Scattering
