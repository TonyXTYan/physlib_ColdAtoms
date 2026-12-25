/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.OutcomeLimit
import PhyslibColdAtoms.Scattering.SquareCounts
import PhyslibColdAtoms.Scattering.LadderPairBell
import PhyslibColdAtoms.Scattering.SweptFlight

/-!
# Pulse errors cost `S` only their square

## Overview

Real pulses also reach other rungs of the momentum ladder, and their laser phases may wander. After both pulses the amplitudes of a pair then differ from the ideal ones by a part of at most `Z`. This alone could cost `S` a
part of the order `Z`. But the lasers of one atom never change what the outcome of the other atom says about the pair at the start. So `S` is that of four vectors at the start, two for each atom, which are off by
at most the order `Z`. Near `2√2` such vectors lose only the order `Z²`.

## Key results

* `eventually_swept_close` : how far the amplitudes on all rungs are off.
* `eventually_square` : **`S > 2√2 - δ` for `Z² ≤ δ/50`**, for `S` from the mean counts over all trials.

## Hypotheses

Those of `LadderCounts` and `SweptFlight`. The wander of the lasers of one atom doesn't depend on the laser phase that is chosen for the other atom.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate

/-! ## A. The lasers of one atom -/

/-- The wander of the lasers of one atom. -/
structure Drift where
  mirror : ℝ → ℝ
  split : ℝ → ℝ

/-- The wander of both atoms. -/
def Drift.both (d₁ d₂ : Drift) : Wander := ⟨d₁.mirror, d₂.mirror, d₁.split, d₂.split⟩

variable {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂]

omit [DecidableEq ρ₁] in
lemma swept_oneAtom {A : FlyingAtom} {r : ρ₁ → ℤ} {B X K : ℝ} (c : A.Careful r B X K) (φ : ℝ) {ϑ ϑ' : ℝ → ℝ} (h : Continuous ϑ) (h' : Continuous ϑ') :
    ∃ M, (A.mirrorSwept r ϑ).OneAtom M B ∧ (A.splitSwept r φ ϑ').OneAtom M B := by
  have B0 : 0 ≤ B := (A.mirrorBeam.nonneg 0).trans (c.mirror_le 0)
  obtain ⟨a1, a1', q1⟩ := ladder_regular (rung := r) (P := A.mirror) (s₀ := 0) (φ := A.χ) (A.continuous_rungEnergy r) A.continuous_mirrorProfile A.mirrorProfile_nonneg (B := B)
    (fun v => c.mirror_le _)
  obtain ⟨a2, a2', q2⟩ := ladder_regular (rung := r) (P := A.split) (s₀ := A.mirror.duration + A.delay) (φ := φ + A.freq * A.delay) (A.continuous_rungEnergy r)
    A.continuous_splitProfile A.splitProfile_nonneg (B := B) (fun v => c.split_le _)
  have d : ∀ (energy : Fin 2 ⊕ ρ₁ → Space3 → ℝ) P s₀ g φ ϑ i s, (swept energy r P s₀ g φ ϑ).strength i i s = 0 := fun energy P s₀ g φ ϑ i s => by
    simp only [swept, hop_eq_zero (show rungs r i ≠ rungs r i + 1 by omega) (show rungs r i ≠ rungs r i + 1 by omega), zero_mul]
  exact ⟨a1 + a2, ⟨⟨(swept_regular q1).mono (by linarith) le_rfl, by linarith, swept_hermitian, switched_swept h⟩, B0, d _ _ _ _ _ _⟩,
    ⟨⟨(swept_regular q2).mono (by linarith) le_rfl, by linarith, swept_hermitian, switched_swept h'⟩, B0, d _ _ _ _ _ _⟩⟩

section Flight

variable {A₁ A₂ : FlyingAtom} {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {d₁ d₂ : Drift} {t σ ρ₀ ρ' φ₁ φ₂ : ℝ} {a b : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)}

lemma SweptFlight.pulses (h : SweptFlight A₁ A₂ r₁ r₂ (d₁.both d₂) t σ ρ₀ ρ' φ₁ φ₂ a b) :
    PairPulses (A₁.mirrorSwept r₁ d₁.mirror) (A₁.splitSwept r₁ φ₁ d₁.split) (A₂.mirrorSwept r₂ d₂.mirror) (A₂.splitSwept r₂ φ₂ d₂.split) t (2 * t) σ ρ₀ ρ' a b := ⟨h.mirror, h.split, h.flight⟩

/-! ## B. The amplitudes on all rungs -/

omit [DecidableEq ρ₁] [DecidableEq ρ₂] in
lemma sizeOf₂_smul_le {S ι : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] [Fintype ι] {c : ι → ℂ} (hc : ∀ i, ‖c i‖ ≤ 1)
    (x : ι → Packet S) : sizeOf₂ (fun i => c i • x i) ≤ sizeOf₂ x := by
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
  rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) (hc i)

lemma sizeOf₂_sub_comm {S ι : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] [Fintype ι] (x y : ι → Packet S) : sizeOf₂ (x - y) = sizeOf₂ (y - x) := by
  simp only [sizeOf₂, Pi.sub_apply, norm_sub_rev]

/-- The size settles with the amplitudes. -/
lemma tendsto_sizeOf₂ {S ι : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] [Fintype ι] {x y : ℕ → ι → Packet S} {s : ℝ}
    (h : Tendsto (fun n => ‖x n - y n‖) atTop (𝓝 0)) (hy : ∀ n, sizeOf₂ (y n) = s) : Tendsto (fun n => sizeOf₂ (x n)) atTop (𝓝 s) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (by simpa using h.const_mul (Fintype.card ι : ℝ)))
  rw [Real.norm_eq_abs, ← hy n, abs_le]
  have h1 := sizeOf₂_add_le (x n - y n) (y n)
  have h2 := sizeOf₂_add_le (y n - x n) (x n)
  rw [sub_add_cancel] at h1 h2
  rw [sizeOf₂_sub_comm] at h2
  have h3 := Lasers.sizeOf₂_le_card (x n - y n)
  constructor <;> linarith

lemma sizeOf₂_freeStart (t : ℝ) (x : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) : sizeOf₂ (freeStart A₁ A₂ t x) = sizeOf₂ x :=
  sizeOf₂_phase (θ := fun i κ => -(t * (pairMirror A₁ A₂).energy i κ)) (fun i => by
    have c : Continuous ((pairMirror A₁ A₂).energy i) := by
      change Continuous fun κ : Both Space3 Space3 => A₁.energy i.1 κ.fst + A₂.energy i.2 κ.snd
      exact ((A₁.continuous_energy _).comp (by fun_prop)).add ((A₂.continuous_energy _).comp (by fun_prop))
    exact (c.measurable.const_mul _).neg) x

/-- The start on the ladders, as a vector: it keeps the scalar product. -/
noncomputable def startVector (A₁ A₂ : FlyingAtom) (ρ₁ ρ₂ : Type) [Fintype ρ₁] [Fintype ρ₂] (t : ℝ) (x : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) :
    PiLp 2 fun _ : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) => Packet (Both Space3 Space3) := asVector (extend (freeStart A₁ A₂ t x))

omit [DecidableEq ρ₁] [DecidableEq ρ₂] [Fintype ρ₁] [Fintype ρ₂] in
lemma extend_add (x y : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) : extend (ρ₁ := ρ₁) (ρ₂ := ρ₂) (x + y) = extend x + extend y := by
  funext j; obtain ⟨a | q, b | q'⟩ := j <;> simp [extend]

omit [DecidableEq ρ₁] [DecidableEq ρ₂] [Fintype ρ₁] [Fintype ρ₂] in
lemma extend_sub (x y : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) : extend (ρ₁ := ρ₁) (ρ₂ := ρ₂) (x - y) = extend x - extend y := by
  funext j; obtain ⟨a | q, b | q'⟩ := j <;> simp [extend]

omit [DecidableEq ρ₁] [DecidableEq ρ₂] in
lemma norm_startVector (t : ℝ) (x : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) : ‖startVector A₁ A₂ ρ₁ ρ₂ t x‖ = sizeOf₂ x := by
  rw [startVector, norm_asVector, sizeOf₂_extend, sizeOf₂_freeStart]

omit [DecidableEq ρ₁] [DecidableEq ρ₂] in
lemma inner_startVector (t : ℝ) (x y : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) : ⟪startVector A₁ A₂ ρ₁ ρ₂ t x, startVector A₁ A₂ ρ₁ ρ₂ t y⟫_ℝ = ⟪asVector x, asVector y⟫_ℝ := by
  rw [startVector, startVector, inner_asVector, inner_asVector, ← extend_add, ← extend_sub, ← freeStart_add, ← freeStart_sub, sizeOf₂_extend, sizeOf₂_extend, sizeOf₂_freeStart, sizeOf₂_freeStart]

omit [DecidableEq ρ₁] [DecidableEq ρ₂] in
/-- The atoms on other rungs, from how far all amplitudes are off. -/
lemma sum_two_ge (y : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)) (x : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) :
    sizeOf₂ y ^ 2 ≤ (∑ i, ‖y (rung₂ i)‖ ^ 2) + sizeOf₂ (y - extend x) ^ 2 := by
  have e : ∑ i, ‖y (rung₂ i)‖ ^ 2 = sizeOf₂ (extend (ρ₁ := ρ₁) (ρ₂ := ρ₂) fun i => y (rung₂ i)) ^ 2 := by rw [sizeOf₂_extend, sizeOf₂_sq]
  rw [e, sizeOf₂_sq, sizeOf₂_sq, sizeOf₂_sq, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  obtain ⟨a | q, b | q'⟩ := j <;> simp [extend, rung₂]

omit [DecidableEq ρ₁] [DecidableEq ρ₂] in
/-- What a map `P` that adds no atoms leaves of the two states. -/
lemma size_part_le {P : Packet (Both Space3 Space3) →L[ℂ] Packet (Both Space3 Space3)} (nP : ∀ g, ‖P g‖ ≤ ‖g‖) (y : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3))
    (x : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) : sizeOf₂ (fun i => P (y (rung₂ i))) ≤ sizeOf₂ (y - extend x) + sizeOf₂ fun i => P (x i) := by
  obtain ⟨w, hw⟩ : ∃ w : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3), w = y - extend x := ⟨_, rfl⟩
  have e : (fun i => P (y (rung₂ i))) = (fun i => P (w (rung₂ i))) + fun i => P (x i) := by
    funext i
    have : w (rung₂ i) = y (rung₂ i) - x i := by rw [hw]; rfl
    rw [Pi.add_apply, this, map_sub, sub_add_cancel]
  rw [e, ← hw]
  refine (sizeOf₂_add_le _ _).trans (add_le_add_left ?_ _)
  exact (Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (nP _) 2)).trans (sizeOf₂_two_le w)

omit [DecidableEq ρ₁] [DecidableEq ρ₂] in
/-- Two ends, compared by way of the two states `x` and `y`. -/
lemma size_ends_le {c : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → ℂ} (hc : ∀ j, ‖c j‖ ≤ 1) {s : Fin 2 × Fin 2 → ℂ} (cs : ∀ i, c (rung₂ i) = s i) {b b' e : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)}
    (ends : ∀ j, b' j = c j • b j) (x y : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) :
    sizeOf₂ (b' - e) ≤ sizeOf₂ (b - extend x) + sizeOf₂ ((fun i => s i • x i) - y) + sizeOf₂ (e - extend y) := by
  obtain ⟨w, hw⟩ : ∃ w : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3), w = b - extend x := ⟨_, rfl⟩
  have k : (fun j => c j • extend x j) = extend (ρ₁ := ρ₁) (ρ₂ := ρ₂) fun i => s i • x i := by
    funext ⟨p, q⟩
    rcases p with p | p <;> rcases q with q | q
    · exact congrArg (· • x (p, q)) (cs (p, q))
    all_goals simp [extend]
  have split : b' - e = ((fun j => c j • w j) + extend ((fun i => s i • x i) - y)) + (extend y - e) := by
    rw [extend_sub, ← k, hw]
    funext j
    simp only [Pi.add_apply, Pi.sub_apply, ends, smul_sub]; abel
  rw [split, ← hw]
  refine (sizeOf₂_add_le _ _).trans (add_le_add ((sizeOf₂_add_le _ _).trans (add_le_add (sizeOf₂_smul_le hc w) (by rw [sizeOf₂_extend]))) (by rw [sizeOf₂_sub_comm]))

end Flight

section Close

variable {A₁ A₂ : FlyingAtom} {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {B X K Y : ℝ} {σ ρ₀ ρ' : ℝ}

/-- What the theorems below ask of the pulses. -/
structure Sequence (A₁ A₂ : FlyingAtom) (r₁ : ρ₁ → ℤ) (r₂ : ρ₂ → ℤ) (B X K Y σ ρ₀ ρ' : ℝ) (D : Set (Both Space3 Space3)) : Prop where
  time : InTime A₁ A₂ B σ ρ₀ ρ'
  first : A₁.Careful r₁ B X K
  second : A₂.Careful r₂ B X K
  recoil₁ : 0 < A₁.recoil
  recoil₂ : 0 < A₂.recoil
  spill_nonneg : 0 ≤ X
  spill_le : X ≤ 1
  area_nonneg : 0 ≤ Y
  window : ∀ κ ∈ D, |A₁.detuning κ.fst| ≤ A₁.recoil ∧ |A₂.detuning κ.snd| ≤ A₂.recoil

/-- **How far the amplitudes are off**, as a part of the whole: for other rungs and for a wander of the laser phases. -/
noncomputable def offBy (B X K Y : ℝ) : ℝ := (30 * K + 20) * X * (1 + 2 * X) + 4 * (B * Y)

variable {D : Set (Both Space3 Space3)} (Q : Sequence A₁ A₂ r₁ r₂ B X K Y σ ρ₀ ρ' D) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) {φ₁ φ₂ : ℝ}
include Q ht

/-- **The amplitudes on all rungs**, for any wander of the laser phases: they differ from those of the ideal pulses by at most the part `offBy`. -/
theorem eventually_swept_close {x : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (hx : ∀ i, ∀ᵐ κ, κ ∉ D → x i κ = 0) {a₂ b₂ : ℕ → ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)}
    (h : ∀ n, PairFlight A₁ A₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a₂ n) (b₂ n)) (start : Tendsto (fun n => ‖a₂ n 0 - freeStart A₁ A₂ (t n) x‖) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ {W : Wander} {a b : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)}, W.Within A₁ A₂ Y → SweptFlight A₁ A₂ r₁ r₂ W (t n) σ ρ₀ ρ' φ₁ φ₂ a b → a 0 = extend (a₂ n 0) →
      sizeOf₂ (b ρ' - extend (b₂ n ρ')) ≤ offBy B X K Y * sizeOf₂ x + ε := by
  obtain ⟨I, c₁, c₂, R₁, R₂, X0, X1, Y0, hD⟩ := Q
  have T0 : 0 ≤ σ := A₁.mirror.duration_nonneg.trans I.mirror₁
  have R0 : ρ₀ ≤ ρ' := by linarith [A₁.split.duration_nonneg, I.before₁, I.after₁]
  have B0 : 0 ≤ B := (A₁.mirrorBeam.nonneg 0).trans (c₁.mirror_le 0)
  choose a' b' fly first using fun n => exists_ladderFlight c₁ c₂ (t n) T0 R0 φ₁ φ₂ (extend (a₂ n 0))
  have k1 := eventually_ladder_close_all c₁ c₂ R₁ R₂ X0 X1 hD I.mirror₁ I.mirror₂ I.before₁ I.before₂ I.after₁ I.after₂ hx ht fly h first start (half_pos hε)
  have k2 := ((tendsto_sizeOf₂ start fun n => sizeOf₂_freeStart (t n) x).const_mul (4 * (B * Y))).eventually (gt_mem_nhds (show 4 * (B * Y) * sizeOf₂ x < 4 * (B * Y) * sizeOf₂ x + ε / 2 by linarith))
  filter_upwards [k1, k2] with n h1 h2 W a b hW hs h0
  have s := hs.sizeOf₂_sub_le c₁ c₂ hW T0 R0 (fly n) (h0.trans (first n).symm)
  rw [first n, sizeOf₂_extend] at s
  have e : b ρ' - extend (b₂ n ρ') = (b ρ' - b' n ρ') + (b' n ρ' - extend (b₂ n ρ')) := by abel
  rw [e, offBy, add_mul]
  exact (sizeOf₂_add_le _ _).trans (by linarith [h1.2])

/-- **Most pairs stay in the two states and keep the selected momenta.** The others are a part of the order `Z²`. -/
theorem eventually_few_lost (mD : MeasurableSet D) {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (hf : ∀ i, ∀ᵐ κ, κ ∉ D → f i κ = 0) (f0 : 0 < sizeOf₂ f) {Z : ℝ} (hZ : offBy B X K Y < Z)
    {a₂ b₂ : ℕ → ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (h : ∀ n, PairFlight A₁ A₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a₂ n) (b₂ n))
    (start : Tendsto (fun n => ‖a₂ n 0 - freeStart A₁ A₂ (t n) f‖) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ {d₁ d₂ : Drift} {a b : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)}, (d₁.both d₂).Within A₁ A₂ Y → SweptFlight A₁ A₂ r₁ r₂ (d₁.both d₂) (t n) σ ρ₀ ρ' φ₁ φ₂ a b →
      a 0 = extend (a₂ n 0) → sizeOf₂ f ^ 2 - ∑ i, ‖b ρ' (rung₂ i)‖ ^ 2 ≤ Z ^ 2 * sizeOf₂ f ^ 2 ∧ ∑ i, countIn Dᶜ (b ρ' (rung₂ i)) ≤ Z ^ 2 * sizeOf₂ f ^ 2 := by
  classical
  obtain ⟨T, hT⟩ : ∃ T, T = sizeOf₂ f := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = offBy B X K Y := ⟨_, rfl⟩
  rw [← hz] at hZ
  have T0 : 0 ≤ σ := A₁.mirror.duration_nonneg.trans Q.time.mirror₁
  have R0 : ρ₀ ≤ ρ' := by linarith [A₁.split.duration_nonneg, Q.time.before₁, Q.time.after₁]
  have z0 : 0 ≤ z := by
    have B0 : 0 ≤ B := (A₁.mirrorBeam.nonneg 0).trans (Q.first.mirror_le 0)
    obtain ⟨m, m', g, -, k⟩ := Q.first.mirror
    have K0 : 0 ≤ K := le_trans (mul_nonneg B0 (mul_nonneg g.nonneg A₁.mirror.duration_nonneg)) k
    have := Q.spill_nonneg; have := Q.area_nonneg
    rw [hz, offBy]; positivity
  rw [← hT] at f0
  have gap : 0 < (Z - z) * T := mul_pos (by linarith) f0
  have gap2 : 0 < (Z ^ 2 - (z + (Z - z) / 2) ^ 2) * T ^ 2 := by
    refine mul_pos ?_ (by positivity)
    have : Z ^ 2 - (z + (Z - z) / 2) ^ 2 = (Z - z) / 2 * (Z + z + (Z - z) / 2) := by ring
    rw [this]; exact mul_pos (by linarith) (by linarith)
  have k1 := eventually_swept_close Q ht hf h start (half_pos gap)
  have k2 := ((tendsto_sizeOf₂ start fun n => sizeOf₂_freeStart (t n) f).pow 2).eventually (lt_mem_nhds (show T ^ 2 - (Z ^ 2 - (z + (Z - z) / 2) ^ 2) * T ^ 2 < sizeOf₂ f ^ 2 by rw [← hT]; linarith))
  -- outside the selected momenta
  obtain ⟨P, hP⟩ : ∃ P : Packet (Both Space3 Space3) →L[ℂ] Packet (Both Space3 Space3), P = mult (Dᶜ.indicator fun _ => (1 : ℂ)) := ⟨_, rfl⟩
  have eP : ∀ g, countIn Dᶜ g = ‖P g‖ ^ 2 := fun g => by rw [hP, countIn_eq mD.compl]
  have nP : ∀ g, ‖P g‖ ≤ ‖g‖ := fun g => by
    rw [hP]
    exact (norm_mult_le (measurable_const.indicator mD.compl) (C := 1) (fun x => by by_cases h : x ∈ Dᶜ <;> simp [h]) g).trans_eq (one_mul _)
  have k3 : Tendsto (fun n => sizeOf₂ fun i => P (b₂ n ρ' i)) atTop (𝓝 0) := by
    have s := tendsto_finsetSum (Finset.univ : Finset (Fin 2 × Fin 2)) fun i _ => tendsto_outside Q.time ht mD hf h start i.1 i.2
    simp only [Finset.sum_const_zero, eP] at s
    simpa only [Real.sqrt_zero, sizeOf₂] using s.sqrt
  filter_upwards [k1, k2, k3.eventually (gt_mem_nhds (half_pos gap))] with n h1 h2 h3 d₁ d₂ a b hW hs h0
  have close := h1 hW hs h0
  rw [← hz, ← hT] at close
  obtain ⟨M₁, m₁, n₁⟩ := swept_oneAtom Q.first φ₁ hW.cont.1 hW.cont.2.2.1
  obtain ⟨M₂, m₂, n₂⟩ := swept_oneAtom Q.second φ₂ hW.cont.2.1 hW.cont.2.2.2
  have same := hs.pulses.size_eq m₁ n₁ m₂ n₂ T0 R0
  rw [h0, sizeOf₂_extend] at same
  have two := sum_two_ge (b ρ') (b₂ n ρ')
  rw [same] at two
  have c1 := pow_le_pow_left₀ (sizeOf₂_nonneg _) close 2
  have e1 : (z * T + (Z - z) * T / 2) ^ 2 = (z + (Z - z) / 2) ^ 2 * T ^ 2 := by ring
  rw [e1] at c1
  rw [← hT]
  refine ⟨by linarith, ?_⟩
  have out : sizeOf₂ (fun i => P (b ρ' (rung₂ i))) ≤ Z * T := (size_part_le nP (b ρ') (b₂ n ρ')).trans (by linarith)
  have o := pow_le_pow_left₀ (sizeOf₂_nonneg _) out 2
  rw [sizeOf₂_sq, mul_pow] at o
  simpa only [eP] using o

/-- A start `u` that ends as the pair with the numbers `c` for its outcomes is near the start `q` that does so for ideal pulses. -/
theorem eventually_start_close {f q : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (hf : ∀ i, ∀ᵐ κ, κ ∉ D → f i κ = 0) (hq : ∀ i, ∀ᵐ κ, κ ∉ D → q i κ = 0) (f0 : 0 < sizeOf₂ f) {Z : ℝ} (hZ : offBy B X K Y < Z)
    {a₂ b₂ a₃ b₃ : ℕ → ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (h : ∀ n, PairFlight A₁ A₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a₂ n) (b₂ n))
    (start : Tendsto (fun n => ‖a₂ n 0 - freeStart A₁ A₂ (t n) f‖) atTop (𝓝 0)) (h' : ∀ n, PairFlight A₁ A₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a₃ n) (b₃ n)) (start' : ∀ n, a₃ n 0 = freeStart A₁ A₂ (t n) q)
    {c : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → ℂ} (hc : ∀ j, ‖c j‖ ≤ 1) {s : Fin 2 × Fin 2 → ℂ} (cs : ∀ i, c (rung₂ i) = s i)
    (lim : Tendsto (fun n => sizeOf₂ ((fun i => s i • b₂ n ρ' i) - b₃ n ρ') ^ 2) atTop (𝓝 (sizeOf₂ f ^ 2 - sizeOf₂ q ^ 2))) :
    sizeOf₂ q ^ 2 ≤ sizeOf₂ f ^ 2 ∧
    ∀ᶠ n in atTop, ∀ {d₁ d₂ : Drift} {a b a' b' : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)}, (d₁.both d₂).Within A₁ A₂ Y → SweptFlight A₁ A₂ r₁ r₂ (d₁.both d₂) (t n) σ ρ₀ ρ' φ₁ φ₂ a b →
      SweptFlight A₁ A₂ r₁ r₂ (d₁.both d₂) (t n) σ ρ₀ ρ' φ₁ φ₂ a' b' → a 0 = extend (a₂ n 0) → (∀ j, b' ρ' j = c j • b ρ' j) →
        ‖asVector (a' 0) - startVector A₁ A₂ ρ₁ ρ₂ (t n) q‖ ≤ √(sizeOf₂ f ^ 2 - sizeOf₂ q ^ 2) + 2 * Z * sizeOf₂ f := by
  have qf : 0 ≤ sizeOf₂ f ^ 2 - sizeOf₂ q ^ 2 := ge_of_tendsto' lim fun n => sq_nonneg _
  refine ⟨by linarith, ?_⟩
  obtain ⟨T, hT⟩ : ∃ T, T = sizeOf₂ f := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = offBy B X K Y := ⟨_, rfl⟩
  have T0 : 0 ≤ σ := A₁.mirror.duration_nonneg.trans Q.time.mirror₁
  have R0 : ρ₀ ≤ ρ' := by linarith [A₁.split.duration_nonneg, Q.time.before₁, Q.time.after₁]
  have qT : sizeOf₂ q ≤ T := by rw [hT]; exact le_of_sq_le_sq (by linarith) (sizeOf₂_nonneg _)
  have z0 : 0 ≤ z := by
    have B0 : 0 ≤ B := (A₁.mirrorBeam.nonneg 0).trans (Q.first.mirror_le 0)
    obtain ⟨m, m', g, -, k⟩ := Q.first.mirror
    have K0 : 0 ≤ K := le_trans (mul_nonneg B0 (mul_nonneg g.nonneg A₁.mirror.duration_nonneg)) k
    have := Q.spill_nonneg; have := Q.area_nonneg
    rw [hz, offBy]; positivity
  rw [← hz] at hZ
  rw [← hT] at f0
  have gap : 0 < (Z - z) * T := mul_pos (by linarith) f0
  have gap3 : 0 < (Z - z) * T / 2 := half_pos gap
  have s' : Tendsto (fun n => ‖a₃ n 0 - freeStart A₁ A₂ (t n) q‖) atTop (𝓝 0) := by simp [start']
  have k1 := eventually_swept_close Q ht hf h start gap3
  have k2 := eventually_swept_close Q ht hq h' s' gap3
  have k3 := (lim.sqrt).eventually (gt_mem_nhds (show √(sizeOf₂ f ^ 2 - sizeOf₂ q ^ 2) < √(sizeOf₂ f ^ 2 - sizeOf₂ q ^ 2) + (Z - z) * T by linarith))
  filter_upwards [k1, k2, k3] with n h1 h2 h3 d₁ d₂ a b a' b' hW hs hs' h0 ends
  rw [Real.sqrt_sq (sizeOf₂_nonneg _)] at h3
  obtain ⟨M₁, m₁, n₁⟩ := swept_oneAtom Q.first φ₁ hW.cont.1 hW.cont.2.2.1
  obtain ⟨M₂, m₂, n₂⟩ := swept_oneAtom Q.second φ₂ hW.cont.2.1 hW.cont.2.2.2
  obtain ⟨g, e, hg, g0⟩ := exists_sweptFlight Q.first Q.second hW (t n) T0 R0 φ₁ φ₂ (extend (freeStart A₁ A₂ (t n) q))
  have l1 := h1 hW hs h0
  have l2 := h2 hW hg (by rw [g0, start'])
  have same := (hs'.pulses.sub hg.pulses).size_eq m₁ n₁ m₂ n₂ T0 R0
  simp only [Pi.sub_apply] at same
  rw [startVector, ← asVector_sub, norm_asVector, ← g0, ← same]
  have p := size_ends_le (e := e ρ') hc cs ends (b₂ n ρ') (b₃ n ρ')
  have p4 := mul_le_mul_of_nonneg_left qT z0
  rw [← hz] at l1 l2
  rw [← hT] at l1 h3 ⊢
  linarith

end Close

end PhyslibColdAtoms.Scattering
