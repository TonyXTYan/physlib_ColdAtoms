/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.AloneCount
import PhyslibColdAtoms.Scattering.DerivedTrials

/-!
# The whole pair at the start of the pulses

## Overview

A pulse sees a pair as amplitudes on the states `p`, `p'` of the first atom and `-p`, `-p'` of the second, with an offset for each atom. A colliding pair has all momenta. Here each momentum is written with the state that is nearer. So the
start of the pulses holds the whole pair, the selected atoms and all others, with nothing left out and nothing counted twice.

The momenta after the collision then give the two numbers that the accidental coincidences need: how large the whole pair is, and how often two atoms of different pairs fit together.

## Key results

* `cell` : the offsets with which each momentum of a pair is written once.
* `LongTail.whole_settles` : **the whole pair settles to fixed momenta, up to phases**, with its selected part and its rest.
* `LongTail.wholeFinal_size` : the whole pair is as large as before the collision.
* `LongTail.wholeFinal_accidental` : **the accidental coincidences from the density of the momenta** of each atom alone.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate ENNReal

/-! ## A. Each momentum once -/

/-- The offsets for which the momentum is nearer to its own state than to the other one. `c` is the offset at the middle of the selection. -/
def nearer (c p p' : Space3) : Fin 2 → Set Space3 := ![{κ | ‖κ - c‖ < ‖κ - c + (p - p')‖}, {κ | ‖κ - c‖ ≤ ‖κ - c + (p' - p)‖}]

lemma measurableSet_nearer (c p p' : Space3) (i : Fin 2) : MeasurableSet (nearer c p p' i) := by
  fin_cases i
  · exact measurableSet_lt (by fun_prop) (by fun_prop)
  · exact measurableSet_le (by fun_prop) (by fun_prop)

/-- Every momentum has a state. -/
lemma exists_nearer (c p p' q : Space3) : ∃ i, q - site p p' i ∈ nearer c p p' i := by
  by_cases h : ‖q - p - c‖ < ‖q - p' - c‖
  · refine ⟨0, ?_⟩
    change ‖q - p - c‖ < ‖q - p - c + (p - p')‖
    rwa [show q - p - c + (p - p') = q - p' - c by abel]
  · refine ⟨1, ?_⟩
    change ‖q - p' - c‖ ≤ ‖q - p' - c + (p' - p)‖
    rw [show q - p' - c + (p' - p) = q - p - c by abel]
    exact not_lt.1 h

/-- Offsets near the middle of the selection belong to both states. -/
lemma mem_nearer {c p p' κ : Space3} {r : ℝ} (hκ : ‖κ - c‖ ≤ r) (h : 2 * r < ‖p' - p‖) (i : Fin 2) : κ ∈ nearer c p p' i := by
  have k1 : ‖p' - p‖ - ‖κ - c‖ ≤ ‖κ - c + (p - p')‖ := by
    have := norm_sub_norm_le (p' - p) (κ - c)
    rwa [← norm_neg (p' - p - (κ - c)), show -(p' - p - (κ - c)) = κ - c + (p - p') by abel] at this
  have k2 : ‖p' - p‖ - ‖κ - c‖ ≤ ‖κ - c + (p' - p)‖ := by
    have := norm_sub_norm_le (p' - p) (-(κ - c))
    rwa [norm_neg, sub_neg_eq_add, add_comm (p' - p)] at this
  fin_cases i
  · change ‖κ - c‖ < ‖κ - c + (p - p')‖; linarith
  · change ‖κ - c‖ ≤ ‖κ - c + (p' - p)‖; linarith

/-- **The offsets of the two atoms with which every pair of momenta is written once.** -/
noncomputable def cell (M : TwoMasses) (P₀ p p' : Space3) (i : Fin 2 × Fin 2) : Set (Space3 × Space3) := nearer (M.μ₁ • P₀) p p' i.1 ×ˢ nearer (M.μ₂ • P₀) (-p) (-p') i.2

lemma measurableSet_cell (M : TwoMasses) (P₀ p p' : Space3) (i : Fin 2 × Fin 2) : MeasurableSet (cell M P₀ p p' i) := (measurableSet_nearer _ _ _ _).prod (measurableSet_nearer _ _ _ _)

/-- The offsets of each atom alone in the closed selection. -/
lemma closed_selected_subset (M : TwoMasses) (P₀ : Space3) (w η : ℝ) :
    M.selected (Metric.closedBall P₀ w) (Metric.closedBall 0 η) ⊆ Metric.closedBall (M.μ₁ • P₀) (M.μ₁ * w + η) ×ˢ Metric.closedBall (M.μ₂ • P₀) (M.μ₂ * w + η) := by
  have h1 : 0 < M.μ₁ := div_pos M.m₁_pos M.total_pos
  have h2 : 0 < M.μ₂ := div_pos M.m₂_pos M.total_pos
  have h3 : M.μ₂ = 1 - M.μ₁ := by linarith [M.μ_add]
  rintro ⟨κ₁, κ₂⟩ hκ
  have a1 : ‖κ₁ + κ₂ - P₀‖ ≤ w := by rw [← dist_eq_norm]; exact hκ.1
  have a2 : ‖M.μ₂ • κ₁ - M.μ₁ • κ₂‖ ≤ η := by rw [← dist_zero_right]; exact hκ.2
  have e1 : κ₁ - M.μ₁ • P₀ = M.μ₁ • (κ₁ + κ₂ - P₀) + (M.μ₂ • κ₁ - M.μ₁ • κ₂) := by rw [h3]; module
  have e2 : κ₂ - M.μ₂ • P₀ = M.μ₂ • (κ₁ + κ₂ - P₀) - (M.μ₂ • κ₁ - M.μ₁ • κ₂) := by rw [h3]; module
  have b1 : ‖κ₁ - M.μ₁ • P₀‖ ≤ M.μ₁ * w + η := by
    rw [e1]; refine (norm_add_le _ _).trans (add_le_add ?_ a2)
    rw [norm_smul, Real.norm_of_nonneg h1.le]; gcongr
  have b2 : ‖κ₂ - M.μ₂ • P₀‖ ≤ M.μ₂ * w + η := by
    rw [e2]; refine (norm_sub_le _ _).trans (add_le_add ?_ a2)
    rw [norm_smul, Real.norm_of_nonneg h2.le]; gcongr
  exact ⟨by rw [Metric.mem_closedBall, dist_eq_norm]; exact b1, by rw [Metric.mem_closedBall, dist_eq_norm]; exact b2⟩

/-- The closed selection is in every cell. -/
lemma selected_subset_cell (M : TwoMasses) {P₀ p p' : Space3} {w η : ℝ} (hw : 0 < w) (hη : 2 * (w + η) ≤ ‖p' - p‖) (i : Fin 2 × Fin 2) : M.selected (Metric.closedBall P₀ w) (Metric.closedBall 0 η) ⊆ cell M P₀ p p' i := by
  have h1 : 0 < M.μ₁ := div_pos M.m₁_pos M.total_pos
  have h2 : 0 < M.μ₂ := div_pos M.m₂_pos M.total_pos
  have h3 := M.μ_add
  intro κ hκ
  obtain ⟨b1, b2⟩ := closed_selected_subset M P₀ w η hκ
  rw [Metric.mem_closedBall, dist_eq_norm] at b1 b2
  have b3 : ‖-p' - -p‖ = ‖p' - p‖ := by rw [neg_sub_neg, norm_sub_rev]
  exact ⟨mem_nearer b1 (by nlinarith) _, mem_nearer b2 (by rw [b3]; nlinarith) _⟩

/-- The closed selection is hardly larger than the open one. -/
lemma volume_selected (M : TwoMasses) (P₀ : Space3) (w η : ℝ) :
    volume (M.selected (Metric.closedBall P₀ w) (Metric.closedBall 0 η)) = volume (Metric.closedBall P₀ w) * volume (Metric.closedBall (0 : Space3) η) := by
  have m := measurableSet_selected M (measurableSet_closedBall (x := P₀) (ε := w)) (measurableSet_closedBall (x := (0 : Space3)) (ε := η))
  rw [← (measurePreserving_split M).measure_preimage m.nullMeasurableSet, show M.split ⁻¹' M.selected (Metric.closedBall P₀ w) (Metric.closedBall 0 η) = Metric.closedBall P₀ w ×ˢ Metric.closedBall 0 η from
    Set.ext fun y => split_mem M _ _ y, Measure.volume_eq_prod, Measure.prod_prod]

lemma ae_selected (M : TwoMasses) (P₀ : Space3) {w η : ℝ} :
    ∀ᵐ κ : Both Space3 Space3, κ ∈ bothIn (M.selected (Metric.closedBall P₀ w) (Metric.closedBall 0 η)) → κ ∈ bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) := by
  obtain ⟨C, hC⟩ : ∃ C, C = M.selected (Metric.closedBall P₀ w) (Metric.closedBall 0 η) := ⟨_, rfl⟩
  obtain ⟨O, hO⟩ : ∃ O, O = M.selected (Metric.ball P₀ w) (Metric.ball 0 η) := ⟨_, rfl⟩
  have mO : MeasurableSet O := by rw [hO]; exact measurableSet_selected M measurableSet_ball measurableSet_ball
  have sub : O ⊆ C := by rw [hO, hC]; exact fun _ h => ⟨Metric.ball_subset_closedBall h.1, Metric.ball_subset_closedBall h.2⟩
  have vO : volume O = volume C := by
    rw [hC, volume_selected, hO, ← (measurePreserving_split M).measure_preimage (hO ▸ mO).nullMeasurableSet, show M.split ⁻¹' M.selected (Metric.ball P₀ w) (Metric.ball 0 η) = Metric.ball P₀ w ×ˢ Metric.ball 0 η from
      Set.ext fun y => split_mem M _ _ y, Measure.volume_eq_prod, Measure.prod_prod, Measure.addHaar_closedBall_eq_addHaar_ball, Measure.addHaar_closedBall_eq_addHaar_ball]
  have fin : volume O ≠ ⊤ := by
    rw [vO, hC, volume_selected]; exact ENNReal.mul_ne_top measure_closedBall_lt_top.ne measure_closedBall_lt_top.ne
  have nul : volume (C \ O) = 0 := by rw [measure_sdiff sub mO.nullMeasurableSet fin, vO, tsub_self]
  have h : ∀ᵐ y : Space3 × Space3, y ∉ C \ O := measure_eq_zero_iff_ae_notMem.1 nul
  filter_upwards [(WithLp.volume_preserving_ofLp Space3 Space3).quasiMeasurePreserving.ae h] with κ hκ h'
  rw [← hC] at h'
  rw [← hO]
  by_contra h2
  exact hκ ⟨h', h2⟩

namespace LongTail

variable {L : LongTail} {D R : ℝ} (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6) (M : TwoMasses)
  {F : Space3 → SquareIntegrable} (hF : Continuous F) (hF2 : Integrable fun P => ‖F P‖ ^ 2) {G : Space3 → Space3 → ℂ} (hG : IsFinal hR hD M F G)
include hF hF2 hG

omit hF in
/-- **The whole pair long after the collision**, as amplitudes on the four states. -/
noncomputable def wholeFinal (P₀ p p' : Space3) (i : Fin 2 × Fin 2) : Packet (Both Space3 Space3) := (memLp_near_final hR hD M hF2 hG p p' (measurableSet_cell M P₀ p p' i) i).toLp _

/-- **The whole pair settles to fixed momenta, up to phases.** `χ` is the start of the pulses: the whole wave of the pair, with every momentum written once. It has a selected part `ψ`, which comes from the wave as before, and a rest,
which settles outside the closed selection. -/
theorem whole_settles {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] (B : BraggBeams) (P₀ p p' : Space3) (T₁ T₂ : ℝ) {w η : ℝ} (hw : 0 < w) (hη2 : 2 * (w + η) ≤ ‖p' - p‖)
    (mE : MeasurableSet (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (hf : f = fun i => (memLp_near_final hR hD M hF2 hG p p' mE i).toLp _)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) {Φ : ℕ → Space3 → Space3 → ℂ} (hΦ : ∀ n, IsWaveOfPair M (t n) (fun P => flight hR hD M.c_pos (t n) (F P)) (Φ n)) {χ : ℕ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)}
    (start : ∀ m i, χ m i =ᵐ[volume] fun κ => ph (t m * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) * nearSelected p p' (cell M P₀ p p' i) (Φ m) i κ) :
    ∃ (ψ : ℕ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)) (rest : ℕ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)) (Q : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)),
      (∀ m, extend (χ m) = extend (ψ m) + rest m) ∧
      (∀ m i, ψ m i =ᵐ[volume] fun κ => ph (t m * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) * nearSelected p p' (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) (Φ m) i κ) ∧
      Settles rest Q (bothIn (M.selected (Metric.closedBall P₀ w) (Metric.closedBall 0 η))) ∧ extend f + Q = extend (wholeFinal hR hD M hF2 hG P₀ p p') := by
  classical
  obtain ⟨E, hE⟩ : ∃ E, E = M.selected (Metric.ball P₀ w) (Metric.ball 0 η) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = wholeFinal hR hD M hF2 hG P₀ p p' := ⟨_, rfl⟩
  have mD := measurableSet_bothIn mE
  have sub : ∀ i, E ⊆ cell M P₀ p p' i := fun i κ h => selected_subset_cell M hw hη2 i (by rw [hE] at h; exact ⟨Metric.ball_subset_closedBall h.1, Metric.ball_subset_closedBall h.2⟩)
  have tI : Tame ((bothIn E).indicator fun _ => (1 : ℂ)) := ⟨measurable_const.indicator (by rw [hE]; exact mD), 1, fun x => by by_cases h : x ∈ bothIn E <;> simp [h]⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℕ → Fin 2 × Fin 2 → Packet (Both Space3 Space3), ψ = fun m i => mult ((bothIn E).indicator fun _ => (1 : ℂ)) (χ m i) := ⟨_, rfl⟩
  have sψ : ∀ m i, ψ m i =ᵐ[volume] fun κ => ph (t m * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) * nearSelected p p' E (Φ m) i κ := fun m i => by
    rw [hψ]
    filter_upwards [coeFn_mult tI (χ m i), start m i] with κ a1 a2
    rw [a1, a2]
    by_cases h : κ ∈ bothIn E
    · rw [indicator_of_mem h, one_mul, near_of_mem _ _ h, near_of_mem _ _ (show κ ∈ bothIn (cell M P₀ p p' i) from sub i h)]
    · rw [indicator_of_notMem h, zero_mul, near_of_notMem _ _ h, mul_zero]
  have l1 := tendsto_start hR hD M hF hF2 hG B P₀ p p' T₁ T₂ (fun i => measurableSet_cell M P₀ p p' i) ht hΦ (a₀ := χ) start (f := W) (by rw [hW]; rfl)
  have l2 := tendsto_start hR hD M hF hF2 hG B P₀ p p' T₁ T₂ (fun _ => mE) ht hΦ (a₀ := ψ) (by rw [← hE]; exact sψ) hf
  have mθ : ∀ n i, Measurable fun κ => -(t n * (pairMirror (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂)).energy i κ) := fun n i => by
    have c : Continuous ((pairMirror (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂)).energy i) :=
      (((B.flying₁ M P₀ p p' T₁).continuous_energy _).comp (by fun_prop)).add (((B.flying₂ M P₀ p p' T₂).continuous_energy _).comp (by fun_prop))
    exact (c.measurable.const_mul _).neg
  refine ⟨ψ, fun m => extend (χ m) - extend (ψ m), extend W - extend f, fun m => (add_sub_cancel _ _).symm, by rw [← hE]; exact sψ, ⟨fun j => ?_, fun n j => j.1.elim (fun a => j.2.elim (fun b κ => -(t n * (pairMirror (B.flying₁ M P₀ p p' T₁)
    (B.flying₂ M P₀ p p' T₂)).energy (a, b) κ)) fun _ _ => 0) fun _ _ => 0, fun n j => ?_, ?_⟩, by rw [← hW]; exact add_sub_cancel _ _⟩
  · have z0 : ∀ᵐ κ : Both Space3 Space3, ((0 : Packet (Both Space3 Space3)) : Both Space3 Space3 → ℂ) κ = 0 := by filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (Both Space3 Space3))] with κ h; exact h
    have one : ∀ i, ∀ᵐ κ, κ ∈ bothIn (M.selected (Metric.closedBall P₀ w) (Metric.closedBall 0 η)) → (W i - f i) κ = 0 := fun i => by
      have w1 : W i =ᵐ[volume] nearSelected p p' (cell M P₀ p p' i) G i := by rw [hW]; exact MemLp.coeFn_toLp _
      have f1 : f i =ᵐ[volume] nearSelected p p' E G i := by rw [hf, hE]; exact MemLp.coeFn_toLp _
      filter_upwards [Lp.coeFn_sub (W i) (f i), w1, f1, ae_selected M P₀] with κ a1 a2 a3 a4 hκ
      have hκ' : κ ∈ bothIn E := by rw [hE]; exact a4 hκ
      rw [a1, Pi.sub_apply, a2, a3, near_of_mem _ _ hκ', near_of_mem _ _ (show κ ∈ bothIn (cell M P₀ p p' i) from sub i hκ'), sub_self]
    obtain ⟨a | q, b | q'⟩ := j
    · exact one (a, b)
    all_goals
      filter_upwards [z0] with κ h _
      simp [extend]
  · obtain ⟨a | q, b | q'⟩ := j
    · exact mθ n (a, b)
    all_goals exact measurable_const
  · refine squeeze_zero (fun _ => sizeOf₂_nonneg _) (fun n => ?_) (by simpa using (l1.const_mul (4 : ℝ)).add (l2.const_mul (4 : ℝ)))
    have four : ∀ x : Fin 2 × Fin 2 → Packet (Both Space3 Space3), sizeOf₂ x ≤ 4 * ‖x‖ := fun x =>
      (sizeOf₂_le_sum _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => norm_le_pi_norm _ i).trans_eq (by simp [Fintype.card_prod]))
    obtain ⟨T, hT⟩ : ∃ T : Fin 2 × Fin 2 → Packet (Both Space3 Space3) →L[ℂ] Packet (Both Space3 Space3), T = fun i => mult fun κ => ph (-(t n * (pairMirror (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂)).energy i κ)) := ⟨_, rfl⟩
    have e : (extend (χ n) - extend (ψ n) - fun j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) => mult (fun κ => ph ((j.1.elim (fun a => j.2.elim (fun b κ => -(t n * (pairMirror (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂)).energy (a, b) κ)) fun _ _ => 0)
        fun _ _ => 0 : Both Space3 Space3 → ℝ) κ)) ((extend W - extend f : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)) j)) = extend ((χ n - fun i => T i (W i)) + fun i => -(ψ n - fun i => T i (f i)) i) := by
      funext j
      obtain ⟨a | q, b | q'⟩ := j
      · simp only [extend, Pi.sub_apply, Pi.add_apply, Sum.elim_inl, map_sub, hT]; abel
      all_goals simp [extend]
    rw [e, sizeOf₂_extend]
    refine (sizeOf₂_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [hT]; exact four _
    · have : sizeOf₂ (fun i => -(ψ n - fun i => T i (f i)) i) = sizeOf₂ (ψ n - fun i => T i (f i)) := by rw [sizeOf₂, sizeOf₂]; simp only [norm_neg]
      rw [this, hT]; exact four _

/-! ## C. How much there is -/

omit hR hD hF hF2 hG in
lemma ofReal_integral_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {g : X → ℝ} (h0 : ∀ x, 0 ≤ g x) : ENNReal.ofReal (∫ x, g x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂μ := by
  by_cases h : Integrable g μ
  · exact (ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ h0)).le
  · rw [integral_undef h, ENNReal.ofReal_zero]; exact zero_le

omit hF hR hD hF2 hG in
lemma sizeOf₂_sq_ofReal {ι : Type*} [Fintype ι] (x : ι → Packet (Both Space3 Space3)) : ENNReal.ofReal (sizeOf₂ x ^ 2) = ∑ j, ∫⁻ κ, ‖x j κ‖ₑ ^ 2 := by
  rw [sizeOf₂_sq, ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  exact Finset.sum_congr rfl fun j _ => ofReal_norm_sq_packet _

omit hF hR hD hF2 hG in
/-- A sum over all rungs of amplitudes on the four states. -/
lemma sum_extend {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] (W : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) {c : Packet (Both Space3 Space3) → ℝ≥0∞} (h0 : c 0 = 0) : ∑ j, c (extend (ρ₁ := ρ₁) (ρ₂ := ρ₂) W j) = ∑ i, c (W i) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_sum_type]
  simp [extend, h0]

omit hF in
/-- **The whole pair is as large as before the collision**: no momentum is left out. -/
theorem wholeFinal_size {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] (P₀ p p' : Space3) : ∫ P, ‖F P‖ ^ 2 ≤ sizeOf₂ (extend (ρ₁ := ρ₁) (ρ₂ := ρ₂) (wholeFinal hR hD M hF2 hG P₀ p p')) ^ 2 := by
  refine (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).1 ?_
  obtain ⟨g, hg⟩ : ∃ g : Space3 × Space3 → ℝ≥0∞, g = fun y => ‖G y.1 y.2‖ₑ ^ 2 := ⟨_, rfl⟩
  have mg : Measurable g := by rw [hg]; exact (hG.measurable : Measurable fun y : Space3 × Space3 => G y.1 y.2).eNorm.pow_const 2
  have total : ENNReal.ofReal (∫ P, ‖F P‖ ^ 2) = ∫⁻ y, g y := by
    rw [ofReal_integral_eq_lintegral_ofReal hF2 (ae_of_all _ fun _ => sq_nonneg _), ← (measurePreserving_split M).lintegral_comp mg, Measure.volume_eq_prod, lintegral_prod (fun y => g (M.split y)) (mg.comp (measurePreserving_split M).measurable).aemeasurable]
    refine lintegral_congr fun P => ?_
    rw [← (scatteringOperator hR hD).norm_map (F P), ofReal_norm_sq_packet]
    refine lintegral_congr_ae ?_
    filter_upwards [hG.ae P] with K a
    simp only [TwoMasses.split, hg]; rw [a]
  obtain ⟨C, hC⟩ : ∃ C : Fin 2 × Fin 2 → Set (Space3 × Space3), C = fun i => {y | (y.1 - site p p' i.1, y.2 + site p p' i.2) ∈ cell M P₀ p p' i} := ⟨_, rfl⟩
  have mC : ∀ i, MeasurableSet (C i) := fun i => by rw [hC]; exact (measurableSet_cell M P₀ p p' i).preimage (by fun_prop : Measurable fun y : Space3 × Space3 => (y.1 - site p p' i.1, y.2 + site p p' i.2))
  have one : ∀ i, ∫⁻ y, (C i).indicator g y = ∫⁻ κ, ‖wholeFinal hR hD M hF2 hG P₀ p p' i κ‖ₑ ^ 2 := fun i => by
    rw [← lintegral_both (site p p' i.1) (-site p p' i.2) (mg.indicator (mC i))]
    refine lintegral_congr_ae ?_
    have w1 : wholeFinal hR hD M hF2 hG P₀ p p' i =ᵐ[volume] nearSelected p p' (cell M P₀ p p' i) G i := MemLp.coeFn_toLp _
    filter_upwards [w1] with κ a
    rw [a]
    have e : (site p p' i.1 + κ.fst, -site p p' i.2 + κ.snd) ∈ C i ↔ κ ∈ bothIn (cell M P₀ p p' i) := by
      rw [hC, mem_ofPred_eq, add_sub_cancel_left, neg_add_cancel_comm]; rfl
    by_cases h : κ ∈ bothIn (cell M P₀ p p' i)
    · rw [indicator_of_mem (e.2 h), near_of_mem _ _ h, hg]
    · rw [indicator_of_notMem (fun h' => h (e.1 h')), near_of_notMem _ _ h]; simp
  rw [total, sizeOf₂_sq_ofReal, sum_extend (c := fun x => ∫⁻ κ, ‖x κ‖ₑ ^ 2) _ ?_, Finset.sum_congr rfl fun i _ => (one i).symm, ← lintegral_finsetSum _ fun i _ => mg.indicator (mC i)]
  · refine lintegral_mono fun y => ?_
    obtain ⟨a, ha⟩ := exists_nearer (M.μ₁ • P₀) p p' y.1
    obtain ⟨b, hb⟩ := exists_nearer (M.μ₂ • P₀) (-p) (-p') y.2
    have s : site (-p) (-p') b = -site p p' b := by fin_cases b <;> rfl
    rw [s, sub_neg_eq_add] at hb
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => (C i).indicator g y) (fun _ _ => zero_le) (Finset.mem_univ (a, b)))
    rw [indicator_of_mem (by rw [hC]; exact ⟨ha, hb⟩)]
  · rw [lintegral_congr_ae (g := fun _ => 0) (by filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (Both Space3 Space3))] with κ h; rw [h]; simp), lintegral_zero]

omit hF in
/-- **The selected part** holds at least the pairs in the two states of the Bell pair. -/
theorem selected_size (P₀ p p' : Space3) {w η : ℝ} (mE : MeasurableSet (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)}
    (hf : f = fun i => (memLp_near_final hR hD M hF2 hG p p' mE i).toLp _) : ∫ P in Metric.ball P₀ w, selWeight p p' (Metric.ball 0 η) (scatteringOperator hR hD (F P)) ≤ sizeOf₂ f ^ 2 := by
  refine (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).1 ?_
  obtain ⟨E, hE⟩ : ∃ E, E = M.selected (Metric.ball P₀ w) (Metric.ball 0 η) := ⟨_, rfl⟩
  have mp : MeasurePreserving (fun y : Space3 × Space3 => (WithLp.toLp 2 (M.split y) : Both Space3 Space3)) volume volume := (WithLp.volume_preserving_toLp Space3 Space3).comp (measurePreserving_split M)
  -- one state
  have one : ∀ a : Fin 2, ∫⁻ κ, ‖f (a, a) κ‖ₑ ^ 2 = ∫⁻ P in Metric.ball P₀ w, ∫⁻ x in Metric.ball (0 : Space3) η, ‖scatteringOperator hR hD (F P) (site p p' a + x)‖ₑ ^ 2 := fun a => by
    have m : Measurable (nearSelected p p' E G (a, a)) := measurable_near p p' (hE ▸ mE) hG.measurable _
    have f1 : f (a, a) =ᵐ[volume] nearSelected p p' E G (a, a) := by rw [hf, hE]; exact MemLp.coeFn_toLp _
    rw [lintegral_congr_ae (g := fun κ => ‖nearSelected p p' E G (a, a) κ‖ₑ ^ 2) (by filter_upwards [f1] with κ h; rw [h]), ← mp.lintegral_comp (m.eNorm.pow_const 2), Measure.volume_eq_prod,
      lintegral_prod (fun y => ‖nearSelected p p' E G (a, a) (WithLp.toLp 2 (M.split y))‖ₑ ^ 2) ((m.eNorm.pow_const 2).comp mp.measurable).aemeasurable, ← lintegral_indicator measurableSet_ball]
    refine lintegral_congr fun P => ?_
    have mem : ∀ x, (WithLp.toLp 2 (M.split (P, x)) : Both Space3 Space3) ∈ bothIn E ↔ P ∈ Metric.ball P₀ w ∧ x ∈ Metric.ball (0 : Space3) η := fun x => by rw [hE]; exact split_mem M _ _ (P, x)
    by_cases hP : P ∈ Metric.ball P₀ w
    · rw [indicator_of_mem hP, ← lintegral_indicator measurableSet_ball]
      have ae1 := (measurePreserving_add_left (volume : Measure Space3) (site p p' a)).quasiMeasurePreserving.ae (hG.ae P)
      refine lintegral_congr_ae ?_
      filter_upwards [ae1] with x h
      by_cases hx : x ∈ Metric.ball (0 : Space3) η
      · rw [indicator_of_mem hx, near_of_mem _ _ ((mem x).2 ⟨hP, hx⟩), ← h]
        congr 3
        · change site p p' a + (M.μ₁ • P + x) = _; abel
        · change -site p p' a + (M.μ₂ • P - x) = _; abel
      · rw [indicator_of_notMem hx, near_of_notMem _ _ fun h' => hx ((mem x).1 h').2]; simp
    · rw [indicator_of_notMem hP]
      simp only [near_of_notMem _ _ fun h' => hP ((mem _).1 h').1]; simp
  have mS : ∀ P a, Measurable fun x => ‖scatteringOperator hR hD (F P) (site p p' a + x)‖ₑ ^ 2 := fun P a =>
    ((Lp.stronglyMeasurable (scatteringOperator hR hD (F P))).measurable.comp (measurable_const_add _)).eNorm.pow_const 2
  have mA : ∀ a, Measurable fun P => ∫⁻ x in Metric.ball (0 : Space3) η, ‖scatteringOperator hR hD (F P) (site p p' a + x)‖ₑ ^ 2 := fun a => by
    have m : Measurable fun y : Space3 × Space3 => ‖G (M.μ₁ • y.1 + (site p p' a + y.2)) (M.μ₂ • y.1 - (site p p' a + y.2))‖ₑ ^ 2 :=
      ((hG.measurable : Measurable fun y : Space3 × Space3 => G y.1 y.2).comp (by fun_prop : Measurable fun y : Space3 × Space3 => (M.μ₁ • y.1 + (site p p' a + y.2), M.μ₂ • y.1 - (site p p' a + y.2)))).eNorm.pow_const 2
    convert m.lintegral_prod_right' (ν := volume.restrict (Metric.ball (0 : Space3) η)) using 2 with P
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [(measurePreserving_add_left (volume : Measure Space3) (site p p' a)).quasiMeasurePreserving.ae (hG.ae P)] with x h
    rw [h]
  calc _ ≤ ∫⁻ P in Metric.ball P₀ w, ENNReal.ofReal (selWeight p p' (Metric.ball 0 η) (scatteringOperator hR hD (F P))) := ofReal_integral_le fun P => integral_nonneg fun x => by positivity
    _ ≤ ∫⁻ P in Metric.ball P₀ w, (∫⁻ x in Metric.ball (0 : Space3) η, ‖scatteringOperator hR hD (F P) (site p p' 0 + x)‖ₑ ^ 2) + ∫⁻ x in Metric.ball (0 : Space3) η, ‖scatteringOperator hR hD (F P) (site p p' 1 + x)‖ₑ ^ 2 := by
        refine lintegral_mono fun P => (ofReal_integral_le fun x => by positivity).trans (le_of_eq ?_)
        rw [← lintegral_add_left (mS P 0)]
        refine lintegral_congr fun x => ?_
        rw [ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← enorm_sq_eq, ← enorm_sq_eq]; rfl
    _ ≤ (∫⁻ κ, ‖f (0, 0) κ‖ₑ ^ 2) + ∫⁻ κ, ‖f (1, 1) κ‖ₑ ^ 2 := by
        rw [one 0, one 1]
        exact (lintegral_add_left (mA 0) _).le
    _ ≤ _ := by
        rw [sizeOf₂_sq_ofReal, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
        exact add_le_add le_self_add le_add_self

/-! ## D. How often two atoms of different pairs fit together -/

section Density

variable {b : Space3 × Space3 → ℝ≥0∞} (mb : Measurable b) (hb : ∀ P, ∀ᵐ K, ‖scatteringOperator hR hD (F P) K‖ₑ ≤ b (P, K))
include mb hb

omit hF mb in
/-- One of the four states, with a set for a momentum of one atom. `s` gives the momentum of that atom from `(P, K)`. -/
private lemma state_le (P₀ p p' : Space3) {A : Set Space3} (mA : MeasurableSet A) (i : Fin 2 × Fin 2) {s : Space3 × Space3 → Space3} {c : Both Space3 Space3 → Space3} (mc : Measurable c)
    (hs : ∀ P K, c (WithLp.toLp 2 (M.μ₁ • P + K - site p p' i.1, M.μ₂ • P - K + site p p' i.2)) = s (P, K)) :
    ∫⁻ κ in c ⁻¹' A, ‖wholeFinal hR hD M hF2 hG P₀ p p' i κ‖ₑ ^ 2 ≤ ∫⁻ P, ∫⁻ K, (s ⁻¹' A).indicator (fun y => b y ^ 2) (P, K) := by
  have w1 : wholeFinal hR hD M hF2 hG P₀ p p' i =ᵐ[volume] nearSelected p p' (cell M P₀ p p' i) G i := MemLp.coeFn_toLp _
  obtain ⟨g, hg⟩ : ∃ g : Space3 × Space3 → ℝ≥0∞, g = fun y => ((fun y : Space3 × Space3 => c (WithLp.toLp 2 (y.1 - site p p' i.1, y.2 + site p p' i.2))) ⁻¹' A).indicator (fun y => ‖G y.1 y.2‖ₑ ^ 2) y := ⟨_, rfl⟩
  have mg : Measurable g := by
    rw [hg]
    refine Measurable.indicator ((hG.measurable : Measurable fun y : Space3 × Space3 => G y.1 y.2).eNorm.pow_const 2) (mA.preimage (mc.comp ?_))
    exact (WithLp.measurable_toLp 2 _).comp (by fun_prop : Measurable fun y : Space3 × Space3 => (y.1 - site p p' i.1, y.2 + site p p' i.2))
  calc _ = ∫⁻ κ, (c ⁻¹' A).indicator (fun κ => ‖wholeFinal hR hD M hF2 hG P₀ p p' i κ‖ₑ ^ 2) κ := (lintegral_indicator (mA.preimage mc) _).symm
    _ ≤ ∫⁻ κ : Both Space3 Space3, g (site p p' i.1 + κ.fst, -site p p' i.2 + κ.snd) := by
        refine lintegral_mono_ae ?_
        filter_upwards [w1] with κ a
        by_cases h : κ ∈ c ⁻¹' A
        · have h' : (site p p' i.1 + κ.fst, -site p p' i.2 + κ.snd) ∈ (fun y : Space3 × Space3 => c (WithLp.toLp 2 (y.1 - site p p' i.1, y.2 + site p p' i.2))) ⁻¹' A := by
            change c (WithLp.toLp 2 (site p p' i.1 + κ.fst - site p p' i.1, -site p p' i.2 + κ.snd + site p p' i.2)) ∈ A
            rw [add_sub_cancel_left, neg_add_cancel_comm]; exact h
          rw [indicator_of_mem h, hg, a]
          simp only [indicator_of_mem h']
          by_cases h2 : κ ∈ bothIn (cell M P₀ p p' i)
          · rw [near_of_mem _ _ h2]
          · rw [near_of_notMem _ _ h2]; simp
        · rw [indicator_of_notMem h]; exact zero_le
    _ = ∫⁻ y, g y := lintegral_both _ _ mg
    _ = ∫⁻ P, ∫⁻ K, g (M.split (P, K)) := by
        rw [← (measurePreserving_split M).lintegral_comp mg, Measure.volume_eq_prod, lintegral_prod (fun y => g (M.split y)) (mg.comp (measurePreserving_split M).measurable).aemeasurable]
    _ ≤ _ := by
        refine lintegral_mono fun P => lintegral_mono_ae ?_
        filter_upwards [hG.ae P, hb P] with K a1 a2
        have e : M.split (P, K) ∈ (fun y : Space3 × Space3 => c (WithLp.toLp 2 (y.1 - site p p' i.1, y.2 + site p p' i.2))) ⁻¹' A ↔ (P, K) ∈ s ⁻¹' A := by
          rw [mem_preimage, mem_preimage, ← hs]; rfl
        by_cases h : (P, K) ∈ s ⁻¹' A
        · rw [hg]; simp only [indicator_of_mem h, indicator_of_mem (e.2 h)]
          have : G (M.split (P, K)).1 (M.split (P, K)).2 = scatteringOperator hR hD (F P) K := a1
          rw [this]; gcongr
        · rw [hg]; simp only [indicator_of_notMem h, indicator_of_notMem fun h' => h (e.1 h')]; exact le_rfl

omit hF in
/-- **The offsets of the first atom, from the density of its momentum.** -/
lemma offsets₁_le {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] (P₀ p p' : Space3) {A : Set Space3} (mA : MeasurableSet A) {D₁ : ℝ≥0∞} (h : ∀ a, ∀ κ ∈ A, ∫⁻ P, b (P, site p p' a + κ - M.μ₁ • P) ^ 2 ≤ D₁) :
    offsets₁ (extend (ρ₁ := ρ₁) (ρ₂ := ρ₂) (wholeFinal hR hD M hF2 hG P₀ p p')) A ≤ 4 * D₁ * volume A := by
  have mS : MeasurableSet ((fun κ : Both Space3 Space3 => κ.fst) ⁻¹' A) := measurable_both.1 mA
  have one : ∀ i, ∫⁻ κ in (fun κ : Both Space3 Space3 => κ.fst) ⁻¹' A, ‖wholeFinal hR hD M hF2 hG P₀ p p' i κ‖ₑ ^ 2 ≤ D₁ * volume A := fun i => by
    refine (state_le hR hD M hF2 hG hb P₀ p p' mA i (s := fun y => M.μ₁ • y.1 + y.2 - site p p' i.1) measurable_both.1 fun P K => rfl).trans ?_
    have m0 : Measurable fun y : Space3 × Space3 => A.indicator (fun _ => (1 : ℝ≥0∞)) y.2 * b (y.1, site p p' i.1 + y.2 - M.μ₁ • y.1) ^ 2 :=
      ((measurable_const.indicator mA).comp measurable_snd).mul ((mb.comp (by fun_prop : Measurable fun y : Space3 × Space3 => (y.1, site p p' i.1 + y.2 - M.μ₁ • y.1))).pow_const 2)
    have e : ∀ P, ∫⁻ K, ((fun y : Space3 × Space3 => M.μ₁ • y.1 + y.2 - site p p' i.1) ⁻¹' A).indicator (fun y => b y ^ 2) (P, K) = ∫⁻ κ, A.indicator (fun _ => (1 : ℝ≥0∞)) κ * b (P, site p p' i.1 + κ - M.μ₁ • P) ^ 2 := fun P => by
      rw [← lintegral_add_right_eq_self _ (site p p' i.1 - M.μ₁ • P)]
      refine lintegral_congr fun κ => ?_
      have e1 : κ + (site p p' i.1 - M.μ₁ • P) = site p p' i.1 + κ - M.μ₁ • P := by abel
      have e2 : (P, site p p' i.1 + κ - M.μ₁ • P) ∈ (fun y : Space3 × Space3 => M.μ₁ • y.1 + y.2 - site p p' i.1) ⁻¹' A ↔ κ ∈ A := by
        rw [mem_preimage]; change M.μ₁ • P + (site p p' i.1 + κ - M.μ₁ • P) - site p p' i.1 ∈ A ↔ _
        rw [show M.μ₁ • P + (site p p' i.1 + κ - M.μ₁ • P) - site p p' i.1 = κ by abel]
      rw [e1]
      by_cases hκ : κ ∈ A
      · rw [indicator_of_mem (e2.2 hκ), indicator_of_mem hκ, one_mul]
      · rw [indicator_of_notMem fun h' => hκ (e2.1 h'), indicator_of_notMem hκ, zero_mul]
    simp only [e]
    rw [lintegral_lintegral_swap m0.aemeasurable]
    calc _ ≤ ∫⁻ κ, A.indicator (fun _ => D₁) κ := by
          refine lintegral_mono fun κ => ?_
          by_cases hκ : κ ∈ A
          · simp only [indicator_of_mem hκ, one_mul]; exact h _ κ hκ
          · simp [indicator_of_notMem hκ]
      _ = _ := by rw [lintegral_indicator mA, setLIntegral_const]
  rw [offsets₁, Measure.map_apply measurable_both.1 mA, _root_.sum_apply]
  simp only [withDensity_apply _ mS, ← enorm_sq_eq]
  rw [sum_extend (c := fun x => ∫⁻ κ in (fun κ : Both Space3 Space3 => κ.fst) ⁻¹' A, ‖x κ‖ₑ ^ 2) _ ?_]
  · refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => one i).trans_eq ?_
    simp [Fintype.card_prod, mul_assoc]
  · rw [lintegral_congr_ae (g := fun _ => 0) (ae_restrict_of_ae (by filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (Both Space3 Space3))] with κ h; rw [h]; simp)), lintegral_zero]

omit hF in
/-- **The offsets of the second atom, from the density of its momentum.** -/
lemma offsets₂_le {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] (P₀ p p' : Space3) {A : Set Space3} (mA : MeasurableSet A) {D₂ : ℝ≥0∞} (h : ∀ a, ∀ κ ∈ A, ∫⁻ P, b (P, site p p' a - κ + M.μ₂ • P) ^ 2 ≤ D₂) :
    offsets₂ (extend (ρ₁ := ρ₁) (ρ₂ := ρ₂) (wholeFinal hR hD M hF2 hG P₀ p p')) A ≤ 4 * D₂ * volume A := by
  have mS : MeasurableSet ((fun κ : Both Space3 Space3 => κ.snd) ⁻¹' A) := measurable_both.2 mA
  have one : ∀ i, ∫⁻ κ in (fun κ : Both Space3 Space3 => κ.snd) ⁻¹' A, ‖wholeFinal hR hD M hF2 hG P₀ p p' i κ‖ₑ ^ 2 ≤ D₂ * volume A := fun i => by
    refine (state_le hR hD M hF2 hG hb P₀ p p' mA i (s := fun y => M.μ₂ • y.1 - y.2 + site p p' i.2) measurable_both.2 fun P K => rfl).trans ?_
    have m0 : Measurable fun y : Space3 × Space3 => A.indicator (fun _ => (1 : ℝ≥0∞)) y.2 * b (y.1, site p p' i.2 - y.2 + M.μ₂ • y.1) ^ 2 :=
      ((measurable_const.indicator mA).comp measurable_snd).mul ((mb.comp (by fun_prop : Measurable fun y : Space3 × Space3 => (y.1, site p p' i.2 - y.2 + M.μ₂ • y.1))).pow_const 2)
    have e : ∀ P, ∫⁻ K, ((fun y : Space3 × Space3 => M.μ₂ • y.1 - y.2 + site p p' i.2) ⁻¹' A).indicator (fun y => b y ^ 2) (P, K) = ∫⁻ κ, A.indicator (fun _ => (1 : ℝ≥0∞)) κ * b (P, site p p' i.2 - κ + M.μ₂ • P) ^ 2 := fun P => by
      rw [← lintegral_sub_left_eq_self _ (site p p' i.2 + M.μ₂ • P)]
      refine lintegral_congr fun κ => ?_
      have e1 : site p p' i.2 + M.μ₂ • P - κ = site p p' i.2 - κ + M.μ₂ • P := by abel
      have e2 : (P, site p p' i.2 - κ + M.μ₂ • P) ∈ (fun y : Space3 × Space3 => M.μ₂ • y.1 - y.2 + site p p' i.2) ⁻¹' A ↔ κ ∈ A := by
        rw [mem_preimage]; change M.μ₂ • P - (site p p' i.2 - κ + M.μ₂ • P) + site p p' i.2 ∈ A ↔ _
        rw [show M.μ₂ • P - (site p p' i.2 - κ + M.μ₂ • P) + site p p' i.2 = κ by abel]
      rw [e1]
      by_cases hκ : κ ∈ A
      · rw [indicator_of_mem (e2.2 hκ), indicator_of_mem hκ, one_mul]
      · rw [indicator_of_notMem fun h' => hκ (e2.1 h'), indicator_of_notMem hκ, zero_mul]
    simp only [e]
    rw [lintegral_lintegral_swap m0.aemeasurable]
    calc _ ≤ ∫⁻ κ, A.indicator (fun _ => D₂) κ := by
          refine lintegral_mono fun κ => ?_
          by_cases hκ : κ ∈ A
          · simp only [indicator_of_mem hκ, one_mul]; exact h _ κ hκ
          · simp [indicator_of_notMem hκ]
      _ = _ := by rw [lintegral_indicator mA, setLIntegral_const]
  rw [offsets₂, Measure.map_apply measurable_both.2 mA, _root_.sum_apply]
  simp only [withDensity_apply _ mS, ← enorm_sq_eq]
  rw [sum_extend (c := fun x => ∫⁻ κ in (fun κ : Both Space3 Space3 => κ.snd) ⁻¹' A, ‖x κ‖ₑ ^ 2) _ ?_]
  · refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => one i).trans_eq ?_
    simp [Fintype.card_prod, mul_assoc]
  · rw [lintegral_congr_ae (g := fun _ => 0) (ae_restrict_of_ae (by filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (Both Space3 Space3))] with κ h; rw [h]; simp)), lintegral_zero]

omit hF in
/-- **The accidental coincidences from the density of the momenta.** `D₁` and `D₂` bound how dense the momenta of each atom alone are near the selected ones. The chance that two atoms of different pairs fit together is at most
16 times their product with the volume of the selection. -/
theorem wholeFinal_accidental {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] (P₀ p p' : Space3) {K₁ K₂ : Set Space3} (mK₁ : MeasurableSet K₁) (mK₂ : MeasurableSet K₂) {k : Set (Space3 × Space3)} (mk : MeasurableSet k) (sub : k ⊆ K₁ ×ˢ K₂)
    {D₁ D₂ : ℝ≥0∞} (h₁ : ∀ a, ∀ κ ∈ K₁, ∫⁻ P, b (P, site p p' a + κ - M.μ₁ • P) ^ 2 ≤ D₁) (h₂ : ∀ a, ∀ κ ∈ K₂, ∫⁻ P, b (P, site p p' a - κ + M.μ₂ • P) ^ 2 ≤ D₂) :
    ENNReal.ofReal (accidental (extend (ρ₁ := ρ₁) (ρ₂ := ρ₂) (wholeFinal hR hD M hF2 hG P₀ p p')) k) ≤ 16 * D₁ * D₂ * volume k := by
  obtain ⟨W, hW⟩ : ∃ W : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3), W = extend (wholeFinal hR hD M hF2 hG P₀ p p') := ⟨_, rfl⟩
  have m1 : (offsets₁ W).restrict K₁ ≤ (4 * D₁) • volume := Measure.le_iff.2 fun A mA => by
    rw [Measure.restrict_apply mA, _root_.smul_apply, smul_eq_mul, hW]
    exact (offsets₁_le hR hD M hF2 hG mb hb P₀ p p' (mA.inter mK₁) fun a κ hκ => h₁ a κ hκ.2).trans (by gcongr; exact inter_subset_left)
  have m2 : (offsets₂ W).restrict K₂ ≤ (4 * D₂) • volume := Measure.le_iff.2 fun A mA => by
    rw [Measure.restrict_apply mA, _root_.smul_apply, smul_eq_mul, hW]
    exact (offsets₂_le hR hD M hF2 hG mb hb P₀ p p' (mA.inter mK₂) fun a κ hκ => h₂ a κ hκ.2).trans (by gcongr; exact inter_subset_left)
  rw [← hW, ofReal_accidental]
  calc _ = (((offsets₁ W).restrict K₁).prod ((offsets₂ W).restrict K₂)) k := by rw [Measure.prod_restrict, Measure.restrict_apply mk, inter_eq_left.2 sub]
    _ ≤ (((4 * D₁) • volume : Measure Space3).prod ((4 * D₂) • volume)) k := by
        rw [Measure.prod_apply mk, Measure.prod_apply mk]
        refine lintegral_mono' m1 fun x => Measure.le_iff'.1 m2 _
    _ = _ := by
        rw [Measure.prod_smul_left, Measure.prod_smul_right, _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul, Measure.volume_eq_prod]; ring

end Density

end LongTail

end PhyslibColdAtoms.Scattering
