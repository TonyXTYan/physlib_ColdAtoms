/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.AtomPlaces
import PhyslibColdAtoms.Scattering.SeveralPairsBell

/-!
# The wave of a colliding pair before its pulses

## Overview

Long after a collision the momenta of the pair are fixed and its four amplitudes only get phases. This file proves it for the wave of all total momenta together, and that the counts of
the model don't mind a small error of the wave.

## Key results

* `modelWave` : the four outcomes of the model for a wave.
* `abs_modelWave_sub_le` : **a small error of the wave makes a small error of the counts.**
* `flight_phase` : the free phases of two atoms are those of the centre of mass and of the relative motion.
* `nearSelected` : the four amplitudes near the selected momenta.
* `LongTail.IsFinal`, `LongTail.exists_isFinal` : the final momenta of the pair, as one function of the momenta of its two atoms.
* `LongTail.tendsto_waveGap` : **the whole wave settles to them**, in the mean square.

## Hypotheses

Those of `TwoGaussianBell`: the pair starts with a square-integrable wave that is continuous in the total momentum, and the potential has a hard core and a `1/r⁶` tail.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate ENNReal

/-! ## A. The counts of the model for waves that change with time -/

section Close

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S]

/-- Close packets have close counts. -/
lemma abs_countIn_sub_le {D : Set S} (mD : MeasurableSet D) (f g : Packet S) : |countIn D f - countIn D g| ≤ ‖f - g‖ * (‖f‖ + ‖g‖) := by
  classical
  obtain ⟨P, hP⟩ : ∃ P : Packet S →L[ℂ] Packet S, P = mult (D.indicator fun _ => (1 : ℂ)) := ⟨_, rfl⟩
  have nP : ∀ x, ‖P x‖ ≤ ‖x‖ := fun x => by
    rw [hP]
    exact (norm_mult_le (measurable_const.indicator mD) (C := 1) (fun x => by by_cases h : x ∈ D <;> simp [h]) x).trans_eq (one_mul _)
  rw [countIn_eq mD, countIn_eq mD, ← hP, sq_sub_sq, abs_mul, mul_comm]
  refine mul_le_mul ?_ ?_ (abs_nonneg _) (norm_nonneg _)
  · refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [← map_sub]; exact nP _
  · rw [abs_of_nonneg (by positivity)]; exact add_le_add (nP f) (nP g)

/-- The norm of a packet as an integral of extended numbers. -/
lemma ofReal_norm_sq_packet (f : Packet S) : ENNReal.ofReal (‖f‖ ^ 2) = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  rw [norm_sq_packet, ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq_packet f) (ae_of_all _ fun _ => sq_nonneg _)]
  exact lintegral_congr fun x => (enorm_sq_eq _).symm

end Close

section Model

variable (A₁ A₂ : FlyingAtom)

/-- The outcome `(i, j)` for the four amplitudes `ψ`, when the mirror pulses come at the time `t`. -/
noncomputable def modelWave (φ₁ φ₂ t : ℝ) (ψ : Fin 2 × Fin 2 → Both Space3 Space3 → ℂ) (i j : Fin 2) (κ : Both Space3 Space3) : ℝ :=
  branchProb (A₁.branches t φ₁ κ.fst) (A₂.branches t φ₂ κ.snd) (fun n => ψ n κ) i j

lemma modelCount_eq (φ₁ φ₂ t : ℝ) (f : Fin 2 × Fin 2 → Both Space3 Space3 → ℂ) (i j : Fin 2) :
    modelCount A₁ A₂ φ₁ φ₂ f t i j = modelWave A₁ A₂ φ₁ φ₂ t (fun n κ => pairAt A₁ A₂ f t κ n) i j := rfl

namespace FlyingAtom

variable (A : FlyingAtom)

lemma branches_complete (t φ : ℝ) (κ : Space3) : (A.branches t φ κ).Complete := pathPulses_complete _ _ _ _ _ (norm_energyPhase _ _ _) (norm_energyPhase _ _ _) _

lemma continuous_detuning : Continuous A.detuning := (A.continuous_energy 0).sub (A.continuous_energy 1)

lemma tame_branches (t φ : ℝ) (k : Fin 3) (i j : Fin 2) : Tame fun κ => A.branches t φ κ k i j :=
  ⟨(BraggBeams.continuous_atom _ _ _ _ _ _ A.continuous_detuning _ _ _ _ _ _ _).measurable, 1, fun κ => (A.branches_complete t φ κ).norm_entry_le k i j⟩

end FlyingAtom

/-- The amplitude of the outcome `(i, j)` for the places `k` and `l`. -/
noncomputable def placeWave (φ₁ φ₂ t : ℝ) (ψ : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) (i j : Fin 2) (k l : Fin 3) : Packet (Both Space3 Space3) :=
  ∑ n, mult (fun κ => A₁.branches t φ₁ κ.fst k i n.1 * A₂.branches t φ₂ κ.snd l j n.2) (ψ n)

variable (φ₁ φ₂ t : ℝ)

lemma tame_place (i j : Fin 2) (k l : Fin 3) (n : Fin 2 × Fin 2) :
    Tame fun κ : Both Space3 Space3 => A₁.branches t φ₁ κ.fst k i n.1 * A₂.branches t φ₂ κ.snd l j n.2 :=
  ((A₁.tame_branches t φ₁ k i n.1).comp measurable_both.1).mul ((A₂.tame_branches t φ₂ l j n.2).comp measurable_both.2)

lemma norm_placeWave_le (ψ : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) (i j : Fin 2) (k l : Fin 3) : ‖placeWave A₁ A₂ φ₁ φ₂ t ψ i j k l‖ ≤ 4 * ‖ψ‖ := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ ‖ψ‖ fun n _ => ?_).trans_eq (by simp))
  refine ((norm_mult_le (tame_place A₁ A₂ φ₁ φ₂ t i j k l n).meas (C := 1) (fun κ => ?_) _).trans_eq (one_mul _)).trans (norm_le_pi_norm ψ n)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) ((A₁.branches_complete _ _ _).norm_entry_le _ _ _)).trans ((A₂.branches_complete _ _ _).norm_entry_le _ _ _)

lemma placeWave_sub (ψ ψ' : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) (i j : Fin 2) (k l : Fin 3) :
    placeWave A₁ A₂ φ₁ φ₂ t ψ i j k l - placeWave A₁ A₂ φ₁ φ₂ t ψ' i j k l = placeWave A₁ A₂ φ₁ φ₂ t (ψ - ψ') i j k l := by
  simp only [placeWave, ← Finset.sum_sub_distrib, Pi.sub_apply, map_sub]

lemma modelWave_ae (ψ : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) (i j : Fin 2) :
    ∀ᵐ κ, modelWave A₁ A₂ φ₁ φ₂ t (fun n => ψ n) i j κ = ∑ k, ∑ l, ‖placeWave A₁ A₂ φ₁ φ₂ t ψ i j k l κ‖ ^ 2 := by
  have one : ∀ k l, ∀ᵐ κ, placeWave A₁ A₂ φ₁ φ₂ t ψ i j k l κ = ∑ n, A₁.branches t φ₁ κ.fst k i n.1 * A₂.branches t φ₂ κ.snd l j n.2 * ψ n κ := fun k l => by
    obtain ⟨g, hg⟩ : ∃ g : Fin 2 × Fin 2 → Packet (Both Space3 Space3), g = fun n =>
      mult (fun κ => A₁.branches t φ₁ κ.fst k i n.1 * A₂.branches t φ₂ κ.snd l j n.2) (ψ n) := ⟨_, rfl⟩
    have c1 := Lp.coeFn_finsetSum (s := Finset.univ) (f := g)
    have c2 : ∀ᵐ κ, ∀ n, g n κ = A₁.branches t φ₁ κ.fst k i n.1 * A₂.branches t φ₂ κ.snd l j n.2 * ψ n κ := ae_all_iff.2 fun n => by
      rw [hg]; exact coeFn_mult (tame_place A₁ A₂ φ₁ φ₂ t i j k l n) (ψ n)
    have e : placeWave A₁ A₂ φ₁ φ₂ t ψ i j k l = ∑ n, g n := by rw [hg]; rfl
    filter_upwards [c1, c2] with κ h1 h2
    rw [e, h1, Finset.sum_apply]
    exact Finset.sum_congr rfl fun n _ => h2 n
  have all : ∀ᵐ κ, ∀ k l, placeWave A₁ A₂ φ₁ φ₂ t ψ i j k l κ = ∑ n, A₁.branches t φ₁ κ.fst k i n.1 * A₂.branches t φ₂ κ.snd l j n.2 * ψ n κ :=
    ae_all_iff.2 fun k => ae_all_iff.2 fun l => one k l
  filter_upwards [all] with κ h
  rw [modelWave, branchProb]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [h, outProb, Complex.normSq_eq_norm_sq, Matrix.mulVec, dotProduct]
  simp only [Matrix.kroneckerMap_apply]

/-- The counts of the model are finite. -/
lemma integrable_modelWave (ψ : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) (i j : Fin 2) :
    Integrable (modelWave A₁ A₂ φ₁ φ₂ t (fun n => ψ n) i j) := by
  refine Integrable.congr ?_ ((modelWave_ae A₁ A₂ φ₁ φ₂ t ψ i j).mono fun κ h => h.symm)
  exact integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => integrable_norm_sq_packet _

lemma integral_modelWave {D : Set (Both Space3 Space3)} (ψ : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) (i j : Fin 2) :
    ∫ κ in D, modelWave A₁ A₂ φ₁ φ₂ t (fun n => ψ n) i j κ = ∑ k, ∑ l, countIn D (placeWave A₁ A₂ φ₁ φ₂ t ψ i j k l) := by
  rw [integral_congr_ae (ae_restrict_of_ae (modelWave_ae A₁ A₂ φ₁ φ₂ t ψ i j)), integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
    (integrable_norm_sq_packet _).integrableOn]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun l _ => (integrable_norm_sq_packet _).integrableOn]
  rfl

/-- **The counts of the model don't mind a small error of the wave.** -/
theorem abs_modelWave_sub_le {D : Set (Both Space3 Space3)} (mD : MeasurableSet D) (ψ ψ' : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) (i j : Fin 2) :
    |(∫ κ in D, modelWave A₁ A₂ φ₁ φ₂ t (fun n => ψ n) i j κ) - ∫ κ in D, modelWave A₁ A₂ φ₁ φ₂ t (fun n => ψ' n) i j κ| ≤ 144 * (‖ψ - ψ'‖ * (‖ψ‖ + ‖ψ'‖)) := by
  rw [integral_modelWave, integral_modelWave, ← Finset.sum_sub_distrib]
  have one : ∀ k l, |countIn D (placeWave A₁ A₂ φ₁ φ₂ t ψ i j k l) - countIn D (placeWave A₁ A₂ φ₁ φ₂ t ψ' i j k l)| ≤ 16 * (‖ψ - ψ'‖ * (‖ψ‖ + ‖ψ'‖)) := fun k l => by
    refine (abs_countIn_sub_le mD _ _).trans ?_
    rw [placeWave_sub]
    have h1 := norm_placeWave_le A₁ A₂ φ₁ φ₂ t (ψ - ψ') i j k l
    have h2 := norm_placeWave_le A₁ A₂ φ₁ φ₂ t ψ i j k l
    have h3 := norm_placeWave_le A₁ A₂ φ₁ φ₂ t ψ' i j k l
    calc _ ≤ (4 * ‖ψ - ψ'‖) * (4 * ‖ψ‖ + 4 * ‖ψ'‖) := mul_le_mul h1 (add_le_add h2 h3) (by positivity) (by positivity)
      _ = _ := by ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => ?_).trans_eq
    (show ∑ _k : Fin 3, 48 * (‖ψ - ψ'‖ * (‖ψ‖ + ‖ψ'‖)) = _ by simp; ring))
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun l _ => one k l).trans_eq ?_)
  simp; ring

end Model

/-! ## B. The waves of the two atoms long after the collision -/

section Waves

variable (M : TwoMasses)

/-- The energies of the two atoms are those of the centre of mass and of the relative motion. -/
lemma flight_phase (t : ℝ) (k₁ k₂ : Space3) : ph (-(t * (M.ħ / (2 * M.m₁) * ‖k₁‖ ^ 2))) * ph (-(t * (M.ħ / (2 * M.m₂) * ‖k₂‖ ^ 2))) =
    energyPhase (M.ħ / (2 * M.total)) t ‖k₁ + k₂‖ * energyPhase M.c t ‖M.μ₂ • k₁ - M.μ₁ • k₂‖ := by
  have e : ∀ c k : ℝ, energyPhase c t k = ph (-(t * (c * k ^ 2))) := fun c k => by rw [energyPhase, ph]; congr 1; push_cast; ring
  rw [e, e, ← ph_add, ← ph_add]
  congr 1
  have h1 := M.m₁_pos
  have h2 := M.m₂_pos
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    TwoMasses.c, TwoMasses.μ₁, TwoMasses.μ₂, TwoMasses.total]
  have h3 : M.m₁ + M.m₂ ≠ 0 := by positivity
  field_simp
  ring

/-- The four waves of a pair near the selected momenta `±p`, `±p'`, as functions of the momenta `κ` in `D` up to these. -/
noncomputable def nearSelected (p p' : Space3) (D : Set (Space3 × Space3)) (Φ : Space3 → Space3 → ℂ) (n : Fin 2 × Fin 2) (κ : Both Space3 Space3) : ℂ :=
  open Classical in if (κ.fst, κ.snd) ∈ D then Φ (site p p' n.1 + κ.fst) (-site p p' n.2 + κ.snd) else 0

/-- The momenta of two atoms, each up to a fixed one. -/
lemma lintegral_both (a b : Space3) {g : Space3 × Space3 → ℝ≥0∞} (mg : Measurable g) : ∫⁻ κ : Both Space3 Space3, g (a + κ.fst, b + κ.snd) = ∫⁻ y, g y := by
  have m' : Measurable fun y : Space3 × Space3 => g (a + y.1, b + y.2) := mg.comp (by fun_prop)
  have h1 : ∫⁻ κ : Both Space3 Space3, g (a + κ.fst, b + κ.snd) = ∫⁻ y : Space3 × Space3, g (a + y.1, b + y.2) :=
    (WithLp.volume_preserving_ofLp Space3 Space3).lintegral_comp m'
  have h2 : ∫⁻ y : Space3 × Space3, g (a + y.1, b + y.2) = ∫⁻ y, g y :=
    ((measurePreserving_add_left (volume : Measure Space3) a).prod (measurePreserving_add_left (volume : Measure Space3) b)).lintegral_comp mg
  rw [h1, h2]

/-- Its integral is at most the one over all momenta. -/
lemma lintegral_near_le (p p' : Space3) (D : Set (Space3 × Space3)) {G : Space3 → Space3 → ℂ} (mG : Measurable (Function.uncurry G)) (n : Fin 2 × Fin 2) :
    ∫⁻ κ, ‖nearSelected p p' D G n κ‖ₑ ^ 2 ≤ ∫⁻ y : Space3 × Space3, ‖G (M.split y).1 (M.split y).2‖ₑ ^ 2 := by
  obtain ⟨g, hg⟩ : ∃ g : Space3 × Space3 → ℝ≥0∞, g = fun y => ‖G y.1 y.2‖ₑ ^ 2 := ⟨_, rfl⟩
  have m : Measurable g := by rw [hg]; exact (mG : Measurable fun y : Space3 × Space3 => G y.1 y.2).eNorm.pow_const 2
  have h3 : ∫⁻ y, g (M.split y) = ∫⁻ y, g y := (measurePreserving_split M).lintegral_comp m
  have e : ∀ y : Space3 × Space3, ‖G y.1 y.2‖ₑ ^ 2 = g y := fun y => by rw [hg]
  simp only [e]
  rw [h3, ← lintegral_both (site p p' n.1) (-site p p' n.2) m]
  refine lintegral_mono fun κ => ?_
  rw [nearSelected, ← e]
  split_ifs
  · exact le_rfl
  · simp

lemma measurable_near (p p' : Space3) {D : Set (Space3 × Space3)} (mD : MeasurableSet D) {G : Space3 → Space3 → ℂ} (mG : Measurable (Function.uncurry G)) (n : Fin 2 × Fin 2) :
    Measurable (nearSelected p p' D G n) := by
  classical
  obtain ⟨m1, m2⟩ := measurable_both (S₁ := Space3) (S₂ := Space3)
  have mm : Measurable fun κ : Both Space3 Space3 => (κ.fst, κ.snd) := m1.prodMk m2
  exact Measurable.ite (mD.preimage mm) (mG.comp ((measurable_const.add m1).prodMk (measurable_const.add m2))) measurable_const

end Waves

namespace LongTail

variable {L : LongTail} {D R : ℝ} (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6) (M : TwoMasses)
  {F : Space3 → SquareIntegrable} (hF : Continuous F) (hF2 : Integrable fun P => ‖F P‖ ^ 2)

/-- The momenta of a pair long after the collision, as one function of the momenta of its two atoms. -/
structure IsFinal (F : Space3 → SquareIntegrable) (G : Space3 → Space3 → ℂ) : Prop where
  measurable : Measurable (Function.uncurry G)
  ae : ∀ P, ∀ᵐ K : Space3, G (M.μ₁ • P + K) (M.μ₂ • P - K) = scatteringOperator hR hD (F P) K

include hF in
lemma exists_isFinal : ∃ G, IsFinal hR hD M F G := by
  have h3 : M.μ₂ = 1 - M.μ₁ := by linarith [M.μ_add]
  obtain ⟨G, mG, hG⟩ := exists_joint_version ((scatteringOperator hR hD).continuous.comp hF)
  refine ⟨fun k₁ k₂ => G (k₁ + k₂) (M.μ₂ • k₁ - M.μ₁ • k₂), mG.comp (by fun_prop : Measurable fun y : Space3 × Space3 => (y.1 + y.2, M.μ₂ • y.1 - M.μ₁ • y.2)), fun P => ?_⟩
  filter_upwards [hG P] with K a
  have e1 : M.μ₁ • P + K + (M.μ₂ • P - K) = P := by rw [h3]; module
  have e2 : M.μ₂ • (M.μ₁ • P + K) - M.μ₁ • (M.μ₂ • P - K) = K := by rw [h3]; module
  rw [e1, e2, a]; rfl

/-- How far the wave is from its final momenta with the free phases. -/
noncomputable def waveGap (t : ℝ) (Φ G : Space3 → Space3 → ℂ) (k₁ k₂ : Space3) : ℂ :=
  Φ k₁ k₂ - ph (-(t * (M.ħ / (2 * M.m₁) * ‖k₁‖ ^ 2))) * ph (-(t * (M.ħ / (2 * M.m₂) * ‖k₂‖ ^ 2))) * G k₁ k₂

variable {G : Space3 → Space3 → ℂ} (hG : IsFinal hR hD M F G)
include hG

/-- Its size, one total momentum after the other. -/
lemma lintegral_waveGap {t : ℝ} {Φ : Space3 → Space3 → ℂ} (hΦ : IsWaveOfPair M t (fun P => flight hR hD M.c_pos t (F P)) Φ) :
    ∫⁻ y : Space3 × Space3, ‖waveGap M t Φ G (M.split y).1 (M.split y).2‖ₑ ^ 2 = ∫⁻ P, ENNReal.ofReal (‖settled hR hD M.c_pos t (F P) - scatteringOperator hR hD (F P)‖ ^ 2) := by
  have h3 : M.μ₂ = 1 - M.μ₁ := by linarith [M.μ_add]
  have mg : Measurable fun y : Space3 × Space3 => ‖waveGap M t Φ G y.1 y.2‖ₑ ^ 2 := by
    have a : Measurable fun y : Space3 × Space3 => Φ y.1 y.2 := hΦ.measurable
    have b : Measurable fun y : Space3 × Space3 => G y.1 y.2 := hG.measurable
    have c : Measurable fun y : Space3 × Space3 => ph (-(t * (M.ħ / (2 * M.m₁) * ‖y.1‖ ^ 2))) * ph (-(t * (M.ħ / (2 * M.m₂) * ‖y.2‖ ^ 2))) := by unfold ph; fun_prop
    exact (a.sub (c.mul b)).eNorm.pow_const 2
  have ms : Measurable fun y : Space3 × Space3 => ‖waveGap M t Φ G (M.split y).1 (M.split y).2‖ₑ ^ 2 := mg.comp (measurePreserving_split M).measurable
  rw [Measure.volume_eq_prod, lintegral_prod _ ms.aemeasurable]
  refine lintegral_congr fun P => ?_
  rw [ofReal_norm_sq_packet]
  refine lintegral_congr_ae ?_
  filter_upwards [hΦ.ae P, hG.ae P, Lp.coeFn_sub (settled hR hD M.c_pos t (F P)) (scatteringOperator hR hD (F P)), (memLp_settled hR hD M.c_pos t (F P)).coeFn_toLp]
    with K a1 a2 a3 a4
  have e1 : M.μ₁ • P + K + (M.μ₂ • P - K) = P := by rw [h3]; module
  have e2 : M.μ₂ • (M.μ₁ • P + K) - M.μ₁ • (M.μ₂ • P - K) = K := by rw [h3]; module
  have h4 := conj_energyPhase_mul M.c t ‖K‖
  simp only [TwoMasses.split, waveGap]
  rw [a1, a2, flight_phase, atomWave, e1, e2, a3, Pi.sub_apply, settled, a4]
  have e : energyPhase (M.ħ / (2 * M.total)) t ‖P‖ * momenta (flight hR hD M.c_pos t (F P)) K -
      energyPhase (M.ħ / (2 * M.total)) t ‖P‖ * energyPhase M.c t ‖K‖ * scatteringOperator hR hD (F P) K =
      energyPhase (M.ħ / (2 * M.total)) t ‖P‖ * energyPhase M.c t ‖K‖ *
        (conj (energyPhase M.c t ‖K‖) * momenta (flight hR hD M.c_pos t (F P)) K - scatteringOperator hR hD (F P) K) := by
    linear_combination -(energyPhase (M.ħ / (2 * M.total)) t ‖P‖ * momenta (flight hR hD M.c_pos t (F P)) K) * h4
  rw [e, eNorm_mul, eNorm_mul, ← ofReal_norm (energyPhase _ _ _), ← ofReal_norm (energyPhase _ _ _), norm_energyPhase, norm_energyPhase, ENNReal.ofReal_one, one_mul, one_mul]

include hF hF2 in
/-- **The whole wave settles**, all total momenta together. -/
theorem tendsto_waveGap {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) {Φ : ℕ → Space3 → Space3 → ℂ}
    (hΦ : ∀ n, IsWaveOfPair M (t n) (fun P => flight hR hD M.c_pos (t n) (F P)) (Φ n)) :
    Tendsto (fun n => ∫⁻ y : Space3 × Space3, ‖waveGap M (t n) (Φ n) G (M.split y).1 (M.split y).2‖ₑ ^ 2) atTop (𝓝 0) := by
  simp only [fun n => lintegral_waveGap hR hD M hG (hΦ n)]
  rw [← lintegral_zero (α := Space3) (μ := volume)]
  have c : ∀ n, Continuous fun P => settled hR hD M.c_pos (t n) (F P) - scatteringOperator hR hD (F P) := fun n =>
    ((continuous_settled hR hD M.c_pos (t n)).comp hF).sub ((scatteringOperator hR hD).continuous.comp hF)
  refine tendsto_lintegral_of_dominated_convergence (fun P => ENNReal.ofReal (4 * ‖F P‖ ^ 2)) (fun n => ((c n).norm.pow 2).measurable.ennreal_ofReal) (fun n => ae_of_all _ fun P => ?_)
    ?_ (ae_of_all _ fun P => ?_)
  · refine ENNReal.ofReal_le_ofReal ?_
    have h := norm_sub_le (settled hR hD M.c_pos (t n) (F P)) (scatteringOperator hR hD (F P))
    rw [norm_settled, LinearIsometryEquiv.norm_map] at h
    calc _ ≤ (‖F P‖ + ‖F P‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = _ := by ring
  · exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun P => by positivity)).1 (hF2.const_mul 4).2 |>.ne
  · have h := ((tendsto_settled hR hD M.c_pos (F P)).comp ht).sub_const (scatteringOperator hR hD (F P))
    rw [sub_self] at h
    simpa using ENNReal.tendsto_ofReal (h.norm.pow 2)

end LongTail

end PhyslibColdAtoms.Scattering
