/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.TrialLaw
import PhyslibColdAtoms.Scattering.WholeWave

/-!
# How often one atom alone has a selected momentum

## Overview

An accidental coincidence joins two atoms of different pairs. These two know nothing of each other, so its chance follows from how the momenta of each atom alone are distributed. Only a few atoms of a pair have momenta near the selected
ones, and two of them rarely fit together.

The pulses move the atoms between the rungs of momentum but leave their offsets nearly alone. So the chance of an accidental coincidence can be read off before the pulses.

## Key results

* `alone₁`, `alone₂` : the part of a pair whose first, or second, atom has its offset in a given set, on any rung.
* `eventually_alone₁_le`, `eventually_alone₂_le` : **the pulses don't make these parts larger**, up to as little as we like after long flights, for all wanders of the laser phases at once.
* `accidental` : how often the offsets of two atoms from different pairs are in a given set.
* `sum_accidental_le` : it bounds the accidental coincidences on the selected rungs.
* `eventually_accidental_le` : **the pulses don't make the accidental coincidences more**, up to as little as we like.
* `accidental_le` : they are at most the product of the two parts of one atom alone.
* `exists_whole_phases` : the whole pair settles to fixed momenta, up to phases, when its selected part and its rest do.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate ENNReal

/-! ## A. One atom of the pair -/

/-- **The part of a pair whose first atom has its offset in `K`**, on any rung and wherever the second atom is. Over the size of the pair it is the chance to find the first atom there. -/
noncomputable def alone₁ {ι : Type*} [Fintype ι] (K : Set Space3) (b : ι → Packet (Both Space3 Space3)) : ℝ := ∑ j, countIn ((fun κ : Both Space3 Space3 => κ.fst) ⁻¹' K) (b j)

/-- The same for the second atom. -/
noncomputable def alone₂ {ι : Type*} [Fintype ι] (K : Set Space3) (b : ι → Packet (Both Space3 Space3)) : ℝ := ∑ j, countIn ((fun κ : Both Space3 Space3 => κ.snd) ⁻¹' K) (b j)

lemma alone₁_nonneg {ι : Type*} [Fintype ι] (K : Set Space3) (b : ι → Packet (Both Space3 Space3)) : 0 ≤ alone₁ K b := Finset.sum_nonneg fun _ _ => countIn_nonneg _ _

lemma alone₂_nonneg {ι : Type*} [Fintype ι] (K : Set Space3) (b : ι → Packet (Both Space3 Space3)) : 0 ≤ alone₂ K b := Finset.sum_nonneg fun _ _ => countIn_nonneg _ _

/-! ## B. The pulses keep it -/

section Keep

variable {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂] {A₁ A₂ : FlyingAtom} {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {B X K : ℝ} {σ ρ₀ ρ' : ℝ}

variable {p : Both Space3 Space3 → Space3} {q : Space3 → Both Space3 Space3}

/-- The counts in a compact set of a part of the momentum, on all rungs together. -/
theorem eventually_part_le (c₁ : A₁.Careful r₁ B X K) (c₂ : A₂.Careful r₂ B X K) (u : UniformBeams A₁ A₂) (T0 : 0 ≤ σ) (R0 : ρ₀ ≤ ρ') (cp : Continuous p) (cq : Continuous q) (hpq : ∀ a κ, ⟪q a, κ⟫_ℝ = ⟪a, p κ⟫_ℝ)
    {k : Set Space3} (ck : IsCompact k) {G : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    {start : ℕ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} {θ : ℕ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Both Space3 Space3 → ℝ} (mθ : ∀ n j, Measurable (θ n j))
    (settles : Tendsto (fun n => sizeOf₂ (start n - fun j => mult (fun κ => ph (θ n j κ)) (G j))) atTop (𝓝 0)) (φ₁ φ₂ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ {W : Wander} {a b : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)}, SweptFlight A₁ A₂ r₁ r₂ W (t n) σ ρ₀ ρ' φ₁ φ₂ a b → a 0 = start n →
      ∑ j, countIn (p ⁻¹' k) (b ρ' j) ≤ ∑ j, countIn (p ⁻¹' k) (G j) + ε := by
  have mk : MeasurableSet (p ⁻¹' k) := ck.measurableSet.preimage cp.measurable
  obtain ⟨h, h1, h2, h3⟩ := exists_window_part ck cp G (show 0 < ε / 2 by positivity)
  have wh := window_part h cp cq hpq
  obtain ⟨V, hV⟩ : ∃ V, V = ∑ j, countIn (p ⁻¹' k) (G j) := ⟨_, rfl⟩
  have h3' : sizeOf₂ (fun j => mult (fun κ => h (p κ)) (G j)) ^ 2 ≤ V + ε / 2 := by rw [hV]; exact h3
  have V0 : 0 ≤ V := by rw [hV]; exact Finset.sum_nonneg fun _ _ => countIn_nonneg _ _
  obtain ⟨v, hv⟩ : ∃ v, v = √(V + ε / 2) := ⟨_, rfl⟩
  have v0 : 0 ≤ v := by rw [hv]; exact Real.sqrt_nonneg _
  have v2 : v ^ 2 = V + ε / 2 := by rw [hv, Real.sq_sqrt (by positivity)]
  have hw : sizeOf₂ (fun j => mult (fun κ => h (p κ)) (G j)) ≤ v := (sq_le_sq₀ (sizeOf₂_nonneg _) v0).1 (h3'.trans_eq v2.symm)
  obtain ⟨N, hN⟩ : ∃ N, N = 1 + sizeOf₂ G := ⟨_, rfl⟩
  have G0 := sizeOf₂_nonneg G
  have N0 : 0 < N := by rw [hN]; linarith
  obtain ⟨s, hs⟩ : ∃ s, s = min 1 (ε / (2 * (2 * v + 1))) := ⟨_, rfl⟩
  have s0 : 0 < s := by rw [hs]; positivity
  have s1 : s ≤ 1 := by rw [hs]; exact min_le_left _ _
  have s2 : s * (2 * (2 * v + 1)) ≤ ε := by rw [← le_div_iff₀ (by positivity), hs]; exact min_le_right _ _
  filter_upwards [eventually_window_flight c₁ c₂ u T0 R0 wh ht φ₁ φ₂ (show 0 < s / 2 / N by positivity), settles.eventually (gt_mem_nhds (show 0 < s / 2 by positivity))] with n k1 k3 W a b fly a0
  obtain ⟨z0, z1⟩ := start_window_le wh.tame (fun κ => h2 (p κ)) (mθ n) k3.le hw
  have m := k1 fly
  rw [a0] at m
  have z0' : sizeOf₂ (start n) ≤ N := z0.trans (by rw [hN]; linarith)
  have q1 : s / 2 / N * sizeOf₂ (start n) ≤ s / 2 := (mul_le_mul_of_nonneg_left z0' (by positivity)).trans_eq (by field_simp)
  have fin : sizeOf₂ (fun i => mult (fun κ => h (p κ)) (b ρ' i)) ≤ v + s := by linarith
  have after := (sum_countIn_le_window wh.tame (fun κ => h2 (p κ)) mk (fun κ hκ => h1 _ hκ) (b ρ')).trans (pow_le_pow_left₀ (sizeOf₂_nonneg _) fin 2)
  have q3 : (v + s) ^ 2 ≤ v ^ 2 + s * (2 * v + 1) := by nlinarith
  rw [← hV]; linarith

/-- **The pulses don't make the part larger whose first atom has a given offset**, up to as little as we like. -/
theorem eventually_alone₁_le (c₁ : A₁.Careful r₁ B X K) (c₂ : A₂.Careful r₂ B X K) (u : UniformBeams A₁ A₂) (T0 : 0 ≤ σ) (R0 : ρ₀ ≤ ρ') {k : Set Space3} (ck : IsCompact k)
    {G : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    {start : ℕ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} {θ : ℕ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Both Space3 Space3 → ℝ} (mθ : ∀ n j, Measurable (θ n j))
    (settles : Tendsto (fun n => sizeOf₂ (start n - fun j => mult (fun κ => ph (θ n j κ)) (G j))) atTop (𝓝 0)) (φ₁ φ₂ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ {W : Wander} {a b : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)}, SweptFlight A₁ A₂ r₁ r₂ W (t n) σ ρ₀ ρ' φ₁ φ₂ a b → a 0 = start n →
      alone₁ k (b ρ') ≤ alone₁ k G + ε :=
  eventually_part_le c₁ c₂ u T0 R0 (p := fun κ => κ.fst) (q := fun a => WithLp.toLp 2 (a, 0)) (by fun_prop) (by fun_prop) (fun a κ => by simp [WithLp.prod_inner_apply]) ck ht mθ settles φ₁ φ₂ hε

/-- The same for the second atom. -/
theorem eventually_alone₂_le (c₁ : A₁.Careful r₁ B X K) (c₂ : A₂.Careful r₂ B X K) (u : UniformBeams A₁ A₂) (T0 : 0 ≤ σ) (R0 : ρ₀ ≤ ρ') {k : Set Space3} (ck : IsCompact k)
    {G : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    {start : ℕ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} {θ : ℕ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Both Space3 Space3 → ℝ} (mθ : ∀ n j, Measurable (θ n j))
    (settles : Tendsto (fun n => sizeOf₂ (start n - fun j => mult (fun κ => ph (θ n j κ)) (G j))) atTop (𝓝 0)) (φ₁ φ₂ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ {W : Wander} {a b : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)}, SweptFlight A₁ A₂ r₁ r₂ W (t n) σ ρ₀ ρ' φ₁ φ₂ a b → a 0 = start n →
      alone₂ k (b ρ') ≤ alone₂ k G + ε :=
  eventually_part_le c₁ c₂ u T0 R0 (p := fun κ => κ.snd) (q := fun a => WithLp.toLp 2 (0, a)) (by fun_prop) (by fun_prop) (fun a κ => by simp [WithLp.prod_inner_apply]) ck ht mθ settles φ₁ φ₂ hε

end Keep

/-! ## C. Accidental coincidences -/

section Accidental

variable {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {b : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)}

lemma pairLaw_preimage (hb : 0 < sizeOf₂ b) {A : Set ((ℤ × Space3) × (ℤ × Space3))} (mA : MeasurableSet A) {C : Set (Both Space3 Space3)} (mC : MeasurableSet C) (h : ∀ j, place₂ r₁ r₂ j ⁻¹' A = C) :
    pairLaw r₁ r₂ b A = ENNReal.ofReal ((∑ j, countIn C (b j)) / sizeOf₂ b ^ 2) := by
  have one : ∀ j, ((volume : Measure (Both Space3 Space3)).withDensity fun κ => ENNReal.ofReal (‖b j κ‖ ^ 2)).map (place₂ r₁ r₂ j) A = ENNReal.ofReal (countIn C (b j)) := fun j => by
    rw [Measure.map_apply (measurable_place₂ r₁ r₂ j) mA, h j, withDensity_apply _ mC, lintegral_packet]
  rw [pairLaw, _root_.smul_apply, _root_.sum_apply, Finset.sum_congr rfl fun j _ => one j, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => countIn_nonneg _ _, smul_eq_mul,
    ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity), div_eq_inv_mul]

/-- **How the offsets of the first atom are distributed**, on all rungs together and for any place of the second atom. -/
noncomputable def offsets₁ {ι : Type*} [Fintype ι] (b : ι → Packet (Both Space3 Space3)) : Measure Space3 :=
  (∑ j, (volume : Measure (Both Space3 Space3)).withDensity fun κ => ENNReal.ofReal (‖b j κ‖ ^ 2)).map fun κ => κ.fst

/-- The same for the second atom. -/
noncomputable def offsets₂ {ι : Type*} [Fintype ι] (b : ι → Packet (Both Space3 Space3)) : Measure Space3 :=
  (∑ j, (volume : Measure (Both Space3 Space3)).withDensity fun κ => ENNReal.ofReal (‖b j κ‖ ^ 2)).map fun κ => κ.snd

section Offsets

variable {ι : Type*} [Fintype ι] (b : ι → Packet (Both Space3 Space3))

lemma offsets₁_apply {K : Set Space3} (mK : MeasurableSet K) : offsets₁ b K = ENNReal.ofReal (alone₁ K b) := by
  rw [offsets₁, Measure.map_apply measurable_both.1 mK, _root_.sum_apply, alone₁, ENNReal.ofReal_sum_of_nonneg fun _ _ => countIn_nonneg _ _]
  exact Finset.sum_congr rfl fun j _ => by rw [withDensity_apply _ (mK.preimage measurable_both.1), lintegral_packet]

lemma offsets₂_apply {K : Set Space3} (mK : MeasurableSet K) : offsets₂ b K = ENNReal.ofReal (alone₂ K b) := by
  rw [offsets₂, Measure.map_apply measurable_both.2 mK, _root_.sum_apply, alone₂, ENNReal.ofReal_sum_of_nonneg fun _ _ => countIn_nonneg _ _]
  exact Finset.sum_congr rfl fun j _ => by rw [withDensity_apply _ (mK.preimage measurable_both.2), lintegral_packet]

instance : IsFiniteMeasure (offsets₁ b) := ⟨by rw [offsets₁_apply b MeasurableSet.univ]; exact ENNReal.ofReal_lt_top⟩

instance : IsFiniteMeasure (offsets₂ b) := ⟨by rw [offsets₂_apply b MeasurableSet.univ]; exact ENNReal.ofReal_lt_top⟩

/-- **How often the offsets of two atoms of different pairs are in `E`**, on all rungs together. The two pairs are independent. Over the square of the size of a pair it is a chance. -/
noncomputable def accidental (E : Set (Space3 × Space3)) : ℝ := (((offsets₁ b).prod (offsets₂ b)) E).toReal

lemma ofReal_accidental (E : Set (Space3 × Space3)) : ENNReal.ofReal (accidental b E) = ((offsets₁ b).prod (offsets₂ b)) E := ENNReal.ofReal_toReal (measure_ne_top _ _)

lemma accidental_nonneg (E : Set (Space3 × Space3)) : 0 ≤ accidental b E := ENNReal.toReal_nonneg

/-- At most the product of the parts of one atom alone. -/
theorem accidental_le {E : Set (Space3 × Space3)} {K₁ K₂ : Set Space3} (mK₁ : MeasurableSet K₁) (mK₂ : MeasurableSet K₂) (sub : E ⊆ K₁ ×ˢ K₂) : accidental b E ≤ alone₁ K₁ b * alone₂ K₂ b := by
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg (alone₁_nonneg _ _) (alone₂_nonneg _ _)) ((measure_mono sub).trans_eq ?_)
  rw [Measure.prod_prod, offsets₁_apply b mK₁, offsets₂_apply b mK₂, ENNReal.ofReal_mul (alone₁_nonneg _ _)]

end Offsets

/-- The law of one atom of a pair is that of its offsets, over the size of the pair. -/
lemma pairLaw_offsets (hb : 0 < sizeOf₂ b) : (pairLaw r₁ r₂ b).fst.map Prod.snd = (ENNReal.ofReal (sizeOf₂ b ^ 2))⁻¹ • offsets₁ b ∧ (pairLaw r₁ r₂ b).snd.map Prod.snd = (ENNReal.ofReal (sizeOf₂ b ^ 2))⁻¹ • offsets₂ b := by
  have e : ∀ x, 0 ≤ x → ENNReal.ofReal (x / sizeOf₂ b ^ 2) = (ENNReal.ofReal (sizeOf₂ b ^ 2))⁻¹ * ENNReal.ofReal x := fun x hx => by
    rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity), div_eq_inv_mul]
  constructor
  · ext K mK
    have m : MeasurableSet (Prod.snd ⁻¹' K : Set (ℤ × Space3)) := mK.preimage measurable_snd
    rw [Measure.map_apply measurable_snd mK, Measure.fst_apply m, pairLaw_preimage hb (m.preimage measurable_fst) (C := (fun κ : Both Space3 Space3 => κ.fst) ⁻¹' K) (mK.preimage measurable_both.1) fun _ => rfl,
      _root_.smul_apply, offsets₁_apply b mK, smul_eq_mul]
    exact e _ (alone₁_nonneg K b)
  · ext K mK
    have m : MeasurableSet (Prod.snd ⁻¹' K : Set (ℤ × Space3)) := mK.preimage measurable_snd
    rw [Measure.map_apply measurable_snd mK, Measure.snd_apply m, pairLaw_preimage hb (m.preimage measurable_snd) (C := (fun κ : Both Space3 Space3 => κ.snd) ⁻¹' K) (mK.preimage measurable_both.2) fun _ => rfl,
      _root_.smul_apply, offsets₂_apply b mK, smul_eq_mul]
    exact e _ (alone₂_nonneg K b)

/-- **An accidental coincidence needs two offsets that fit together.** The four outcomes together have at most the chance for this. -/
theorem sum_accidental_le (hb : 0 < sizeOf₂ b) {E : Set (Space3 × Space3)} (mE : MeasurableSet E) :
    ∑ i, ∑ j, ((pairLaw r₁ r₂ b).fst.prod (pairLaw r₁ r₂ b).snd) (rungSet E i j) ≤ ENNReal.ofReal (accidental b E / (sizeOf₂ b ^ 2) ^ 2) := by
  have := isProbabilityMeasure_pairLaw (r₁ := r₁) (r₂ := r₂) hb
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = (pairLaw r₁ r₂ b).fst.prod (pairLaw r₁ r₂ b).snd := ⟨_, rfl⟩
  have fin : IsFiniteMeasure (offsets₁ b) := inferInstance
  have dis : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 2 × Fin 2))) fun i : Fin 2 × Fin 2 => rungSet E i.1 i.2 := fun i _ j _ hij => disjoint_left.2 fun y (h : y ∈ rungSet E i.1 i.2) (h' : y ∈ rungSet E j.1 j.2) => hij (by
    have a1 := h.1.symm.trans h'.1
    have a2 := h.2.1.symm.trans h'.2.1
    exact Prod.ext (Fin.ext (by exact_mod_cast a1)) (Fin.ext (by exact_mod_cast a2)))
  have m2 : Measurable (Prod.map Prod.snd Prod.snd : (ℤ × Space3) × (ℤ × Space3) → Space3 × Space3) := measurable_snd.prodMap measurable_snd
  rw [← hμ, ← Fintype.sum_prod_type (f := fun i : Fin 2 × Fin 2 => μ (rungSet E i.1 i.2)), ← measure_biUnion_finset dis fun i _ => measurableSet_rungSet mE i.1 i.2]
  calc _ ≤ μ (Prod.map Prod.snd Prod.snd ⁻¹' E) := measure_mono fun y hy => by
        obtain ⟨i, _, h⟩ := mem_iUnion₂.1 hy
        exact (show y ∈ rungSet E i.1 i.2 from h).2.2
    _ = (((pairLaw r₁ r₂ b).fst.map Prod.snd).prod ((pairLaw r₁ r₂ b).snd.map Prod.snd)) E := by
        rw [Measure.map_prod_map _ _ measurable_snd measurable_snd, Measure.map_apply m2 mE, hμ]
    _ = _ := by
        obtain ⟨e1, e2⟩ := pairLaw_offsets (r₁ := r₁) (r₂ := r₂) hb
        rw [e1, e2, Measure.prod_smul_left, Measure.prod_smul_right, _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul, ← ofReal_accidental, ← ENNReal.ofReal_inv_of_pos (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp

end Accidental

/-! ## D. The pulses don't make them more -/

/-- **A compact set under finitely many compact boxes** that hold only a little more, for two independent measures. -/
theorem exists_compact_boxes {S₁ S₂ : Type} [MetricSpace S₁] [ProperSpace S₁] [SecondCountableTopology S₁] [MeasurableSpace S₁] [BorelSpace S₁] [MetricSpace S₂] [ProperSpace S₂] [SecondCountableTopology S₂] [MeasurableSpace S₂]
    [BorelSpace S₂] (m₁ : Measure S₁) (m₂ : Measure S₂) [IsFiniteMeasure m₁] [IsFiniteMeasure m₂] {k : Set (S₁ × S₂)} (ck : IsCompact k) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (ι : Type) (_ : Fintype ι) (K₁ : ι → Set S₁) (K₂ : ι → Set S₂), (∀ c, IsCompact (K₁ c) ∧ IsCompact (K₂ c)) ∧ k ⊆ ⋃ c, K₁ c ×ˢ K₂ c ∧ ∑ c, m₁ (K₁ c) * m₂ (K₂ c) ≤ (m₁.prod m₂) k + ε := by
  classical
  -- an open set around `k`, and finitely many open boxes in it
  obtain ⟨O, hkO, oO, hO⟩ := k.exists_isOpen_lt_of_lt ((m₁.prod m₂) k + ε / 2) (ENNReal.lt_add_right (measure_ne_top _ _) (ENNReal.half_pos hε).ne')
  have box : ∀ y ∈ k, ∃ u : Set S₁ × Set S₂, IsOpen u.1 ∧ IsOpen u.2 ∧ y ∈ u.1 ×ˢ u.2 ∧ u.1 ×ˢ u.2 ⊆ O := fun y hy => by
    obtain ⟨u, v, ou, ov, h1, h2, h3⟩ := isOpen_prod_iff.1 oO y.1 y.2 (hkO hy)
    exact ⟨(u, v), ou, ov, ⟨h1, h2⟩, h3⟩
  choose! u o₁ o₂ hu hu' using box
  obtain ⟨s, hs, hks⟩ := ck.elim_nhds_subcover (fun y => (u y).1 ×ˢ (u y).2) fun y hy => ((o₁ y hy).prod (o₂ y hy)).mem_nhds (hu y hy)
  -- the boxes cut each other into pieces that don't meet
  obtain ⟨N₁, hN₁⟩ : ∃ N : S₁ → Set s, N = fun x => {c | x ∈ (u c.1).1} := ⟨_, rfl⟩
  obtain ⟨N₂, hN₂⟩ : ∃ N : S₂ → Set s, N = fun x => {c | x ∈ (u c.1).2} := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : Finset (Set s × Set s), J = Finset.univ.filter fun c => (c.1 ∩ c.2).Nonempty := ⟨_, rfl⟩
  have M₁ : ∀ c, MeasurableSet (N₁ ⁻¹' {c}) := fun c => by
    have : N₁ ⁻¹' {c} = ⋂ a : s, if a ∈ c then (u a.1).1 else (u a.1).1ᶜ := by
      ext x
      simp only [hN₁, mem_preimage, mem_singleton_iff, mem_iInter, Set.ext_iff, mem_ofPred_eq]
      exact forall_congr' fun a => by by_cases h : a ∈ c <;> simp [h]
    rw [this]
    refine MeasurableSet.iInter fun a => ?_
    split_ifs
    exacts [(o₁ _ (hs _ a.2)).measurableSet, (o₁ _ (hs _ a.2)).measurableSet.compl]
  have M₂ : ∀ c, MeasurableSet (N₂ ⁻¹' {c}) := fun c => by
    have : N₂ ⁻¹' {c} = ⋂ a : s, if a ∈ c then (u a.1).2 else (u a.1).2ᶜ := by
      ext x
      simp only [hN₂, mem_preimage, mem_singleton_iff, mem_iInter, Set.ext_iff, mem_ofPred_eq]
      exact forall_congr' fun a => by by_cases h : a ∈ c <;> simp [h]
    rw [this]
    refine MeasurableSet.iInter fun a => ?_
    split_ifs
    exacts [(o₂ _ (hs _ a.2)).measurableSet, (o₂ _ (hs _ a.2)).measurableSet.compl]
  have pieces : ∑ c ∈ J, m₁ (N₁ ⁻¹' {c.1}) * m₂ (N₂ ⁻¹' {c.2}) ≤ (m₁.prod m₂) O := by
    simp only [← Measure.prod_prod]
    have dis : Set.PairwiseDisjoint (↑J) fun c : Set s × Set s => (N₁ ⁻¹' {c.1}) ×ˢ (N₂ ⁻¹' {c.2}) := fun c _ d _ hcd =>
      disjoint_left.2 fun y (h : y ∈ (N₁ ⁻¹' {c.1}) ×ˢ (N₂ ⁻¹' {c.2})) (h' : y ∈ (N₁ ⁻¹' {d.1}) ×ˢ (N₂ ⁻¹' {d.2})) => hcd (Prod.ext (h.1.symm.trans h'.1) (h.2.symm.trans h'.2))
    rw [← measure_biUnion_finset dis fun c _ => (M₁ c.1).prod (M₂ c.2)]
    refine measure_mono (iUnion₂_subset fun c hc y hy => ?_)
    rw [hJ, Finset.mem_filter] at hc
    obtain ⟨a, a1, a2⟩ := hc.2
    have b1 : N₁ y.1 = c.1 := hy.1
    have b2 : N₂ y.2 = c.2 := hy.2
    rw [← b1, hN₁] at a1; rw [← b2, hN₂] at a2
    exact hu' _ (hs _ a.2) ⟨a1, a2⟩
  -- a little room around each piece
  have room : ∀ c : Set s × Set s, ∃ v : Set S₁ × Set S₂, IsOpen v.1 ∧ IsOpen v.2 ∧ N₁ ⁻¹' {c.1} ⊆ v.1 ∧ N₂ ⁻¹' {c.2} ⊆ v.2 ∧ m₁ v.1 * m₂ v.2 ≤ m₁ (N₁ ⁻¹' {c.1}) * m₂ (N₂ ⁻¹' {c.2}) + ε / 2 / (J.card + 1) := fun c => by
    have e0 : ε / 2 / (J.card + 1) ≠ 0 := (ENNReal.div_pos (ENNReal.half_pos hε).ne' (by finiteness)).ne'
    have T : Tendsto (fun a : ℝ≥0∞ => (m₁ (N₁ ⁻¹' {c.1}) + a) * (m₂ (N₂ ⁻¹' {c.2}) + a)) (𝓝[>] 0) (𝓝 ((m₁ (N₁ ⁻¹' {c.1}) + 0) * (m₂ (N₂ ⁻¹' {c.2}) + 0))) :=
      ENNReal.Tendsto.mul (tendsto_const_nhds.add (tendsto_id.mono_left nhdsWithin_le_nhds)) (.inr (by simp)) (tendsto_const_nhds.add (tendsto_id.mono_left nhdsWithin_le_nhds)) (.inr (by simp))
    rw [add_zero, add_zero] at T
    obtain ⟨a, ha, a0⟩ := ((T.eventually (gt_mem_nhds (ENNReal.lt_add_right (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)) e0))).and self_mem_nhdsWithin).exists
    obtain ⟨v₁, h1, o1, l1⟩ := (N₁ ⁻¹' {c.1}).exists_isOpen_lt_of_lt (μ := m₁) _ (ENNReal.lt_add_right (measure_ne_top _ _) (ne_of_gt a0))
    obtain ⟨v₂, h2, o2, l2⟩ := (N₂ ⁻¹' {c.2}).exists_isOpen_lt_of_lt (μ := m₂) _ (ENNReal.lt_add_right (measure_ne_top _ _) (ne_of_gt a0))
    exact ⟨(v₁, v₂), o1, o2, h1, h2, (mul_le_mul' l1.le l2.le).trans ha.le⟩
  choose v w₁ w₂ i₁ i₂ hv using room
  have cover : k ⊆ ⋃ c ∈ J, (v c).1 ×ˢ (v c).2 := fun y hy => by
    obtain ⟨a, ha, hya⟩ := mem_iUnion₂.1 (hks hy)
    refine mem_iUnion₂.2 ⟨(N₁ y.1, N₂ y.2), ?_, i₁ _ rfl, i₂ _ rfl⟩
    rw [hJ, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, ⟨a, ha⟩, by rw [hN₁]; exact hya.1, by rw [hN₂]; exact hya.2⟩
  obtain ⟨Q, cQ, sQ, eQ⟩ := ck.finite_compact_cover J (fun c => (v c).1 ×ˢ (v c).2) (fun c _ => (w₁ c).prod (w₂ c)) cover
  refine ⟨J, inferInstance, fun c => Prod.fst '' Q c, fun c => Prod.snd '' Q c, fun c => ⟨(cQ c).image continuous_fst, (cQ c).image continuous_snd⟩, ?_, ?_⟩
  · rw [eQ]
    exact iUnion₂_subset fun c hc y hy => mem_iUnion.2 ⟨⟨c, hc⟩, mem_image_of_mem _ hy, mem_image_of_mem _ hy⟩
  · calc _ ≤ ∑ c : J, (m₁ (N₁ ⁻¹' {c.1.1}) * m₂ (N₂ ⁻¹' {c.1.2}) + ε / 2 / (J.card + 1)) := Finset.sum_le_sum fun c _ =>
          (mul_le_mul' (measure_mono (image_subset_iff.2 fun y hy => (sQ c hy).1)) (measure_mono (image_subset_iff.2 fun y hy => (sQ c hy).2))).trans (hv c)
      _ = ∑ c ∈ J, m₁ (N₁ ⁻¹' {c.1}) * m₂ (N₂ ⁻¹' {c.2}) + J.card * (ε / 2 / (J.card + 1)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, Finset.sum_coe_sort J fun c => m₁ (N₁ ⁻¹' {c.1}) * m₂ (N₂ ⁻¹' {c.2})]
      _ ≤ (m₁.prod m₂) k + ε / 2 + ε / 2 := by
          refine add_le_add (pieces.trans hO.le) ?_
          calc _ ≤ ((J.card : ℝ≥0∞) + 1) * (ε / 2 / (J.card + 1)) := by gcongr; exact le_self_add
            _ = _ := ENNReal.mul_div_cancel (by positivity) (by finiteness)
      _ = _ := by rw [add_assoc, ENNReal.add_halves]

section Keep

variable {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂] {A₁ A₂ : FlyingAtom} {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {B X K : ℝ} {σ ρ₀ ρ' : ℝ}

/-- **The pulses don't make the accidental coincidences more**, up to as little as we like after long flights and for all wanders of the laser phases at once. -/
theorem eventually_accidental_le (c₁ : A₁.Careful r₁ B X K) (c₂ : A₂.Careful r₂ B X K) (u : UniformBeams A₁ A₂) (T0 : 0 ≤ σ) (R0 : ρ₀ ≤ ρ') {k : Set (Space3 × Space3)} (ck : IsCompact k)
    {G : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    {start : ℕ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} {θ : ℕ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Both Space3 Space3 → ℝ} (mθ : ∀ n j, Measurable (θ n j))
    (settles : Tendsto (fun n => sizeOf₂ (start n - fun j => mult (fun κ => ph (θ n j κ)) (G j))) atTop (𝓝 0)) (φ₁ φ₂ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ {W : Wander} {a b : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)}, SweptFlight A₁ A₂ r₁ r₂ W (t n) σ ρ₀ ρ' φ₁ φ₂ a b → a 0 = start n →
      accidental (b ρ') k ≤ accidental G k + ε := by
  obtain ⟨ι, _, K₁, K₂, cK, cov, small⟩ := exists_compact_boxes (offsets₁ G) (offsets₂ G) ck (ENNReal.ofReal_pos.2 (half_pos hε)).ne'
  have small' : ∑ c, alone₁ (K₁ c) G * alone₂ (K₂ c) G ≤ accidental G k + ε / 2 := by
    have e : ∑ c, offsets₁ G (K₁ c) * offsets₂ G (K₂ c) = ENNReal.ofReal (∑ c, alone₁ (K₁ c) G * alone₂ (K₂ c) G) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => mul_nonneg (alone₁_nonneg _ _) (alone₂_nonneg _ _)]
      exact Finset.sum_congr rfl fun c _ => by rw [offsets₁_apply G (cK c).1.measurableSet, offsets₂_apply G (cK c).2.measurableSet, ENNReal.ofReal_mul (alone₁_nonneg _ _)]
    rw [e, ← ofReal_accidental, ← ENNReal.ofReal_add (accidental_nonneg _ _) (half_pos hε).le] at small
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (accidental_nonneg _ _) (half_pos hε).le)).1 small
  have T : Tendsto (fun e : ℝ => ∑ c, (alone₁ (K₁ c) G + e) * (alone₂ (K₂ c) G + e)) (𝓝[>] 0) (𝓝 (∑ c, (alone₁ (K₁ c) G + 0) * (alone₂ (K₂ c) G + 0))) :=
    ((by fun_prop : Continuous fun e : ℝ => ∑ c, (alone₁ (K₁ c) G + e) * (alone₂ (K₂ c) G + e)).tendsto 0).mono_left nhdsWithin_le_nhds
  simp only [add_zero] at T
  obtain ⟨e, he, e0⟩ := ((T.eventually (gt_mem_nhds (lt_add_of_pos_right _ (half_pos hε)))).and self_mem_nhdsWithin).exists
  have e0 : 0 < e := e0
  filter_upwards [eventually_all.2 fun c => eventually_alone₁_le c₁ c₂ u T0 R0 (cK c).1 ht mθ settles φ₁ φ₂ e0, eventually_all.2 fun c => eventually_alone₂_le c₁ c₂ u T0 R0 (cK c).2 ht mθ settles φ₁ φ₂ e0]
    with n h1 h2 W a b fly s
  refine ENNReal.toReal_le_of_le_ofReal (add_nonneg (accidental_nonneg _ _) hε.le) ?_
  calc _ ≤ ∑ c, ((offsets₁ (b ρ')).prod (offsets₂ (b ρ'))) (K₁ c ×ˢ K₂ c) := (measure_mono cov).trans (measure_iUnion_fintype_le _ _)
    _ = ENNReal.ofReal (∑ c, alone₁ (K₁ c) (b ρ') * alone₂ (K₂ c) (b ρ')) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => mul_nonneg (alone₁_nonneg _ _) (alone₂_nonneg _ _)]
        exact Finset.sum_congr rfl fun c _ => by rw [Measure.prod_prod, offsets₁_apply _ (cK c).1.measurableSet, offsets₂_apply _ (cK c).2.measurableSet, ENNReal.ofReal_mul (alone₁_nonneg _ _)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal (le_trans (Finset.sum_le_sum fun c _ => mul_le_mul (h1 c fly s) (h2 c fly s) (alone₂_nonneg _ _) (add_nonneg (alone₁_nonneg _ _) e0.le)) ?_)
        linarith

end Keep

lemma isCompact_bothIn {k : Set (Space3 × Space3)} (ck : IsCompact k) : IsCompact (bothIn k) := by
  convert ck.image (WithLp.prod_continuous_toLp 2 Space3 Space3) using 1
  ext κ
  exact ⟨fun h => ⟨(κ.fst, κ.snd), h, rfl⟩, by rintro ⟨y, hy, rfl⟩; exact hy⟩

/-! ## E. The start of the whole pair -/

/-- **The whole pair settles** to the selected part `f` and the rest `R`, up to phases. The selected part has its offsets in `D`, the rest outside. -/
theorem exists_whole_phases {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] {A₁ A₂ : FlyingAtom} {D : Set (Both Space3 Space3)} (mD : MeasurableSet D) {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)}
    (hf : ∀ i, ∀ᵐ κ, κ ∉ D → f i κ = 0) {R : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} (hR : ∀ j, ∀ᵐ κ, κ ∈ D → R j κ = 0) {t : ℕ → ℝ} {ψ : ℕ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)}
    (hψ : Tendsto (fun n => ‖ψ n - freeStart A₁ A₂ (t n) f‖) atTop (𝓝 0)) {rest : ℕ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)}
    {θ : ℕ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Both Space3 Space3 → ℝ} (mθ : ∀ n j, Measurable (θ n j)) (hθ : Tendsto (fun n => sizeOf₂ (rest n - fun j => mult (fun κ => ph (θ n j κ)) (R j))) atTop (𝓝 0)) :
    ∃ θ' : ℕ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Both Space3 Space3 → ℝ, (∀ n j, Measurable (θ' n j)) ∧
      Tendsto (fun n => sizeOf₂ (extend (ψ n) + rest n - fun j => mult (fun κ => ph (θ' n j κ)) ((extend f + R : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)) j))) atTop (𝓝 0) := by
  classical
  obtain ⟨e, he⟩ : ∃ e : ℕ → Fin 2 × Fin 2 → Both Space3 Space3 → ℝ, e = fun n i κ => -(t n * (pairMirror A₁ A₂).energy i κ) := ⟨_, rfl⟩
  have me : ∀ n i, Measurable (e n i) := fun n i => by
    have c : Continuous ((pairMirror A₁ A₂).energy i) := by
      change Continuous fun κ : Both Space3 Space3 => A₁.energy i.1 κ.fst + A₂.energy i.2 κ.snd
      exact ((A₁.continuous_energy _).comp (by fun_prop)).add ((A₂.continuous_energy _).comp (by fun_prop))
    rw [he]; exact (c.measurable.const_mul _).neg
  obtain ⟨e', he'⟩ : ∃ e' : ℕ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Both Space3 Space3 → ℝ, e' = fun n j => j.1.elim (fun a => j.2.elim (fun b => e n (a, b)) fun _ _ => 0) fun _ _ => 0 := ⟨_, rfl⟩
  have me' : ∀ n j, Measurable (e' n j) := fun n j => by
    rw [he']
    obtain ⟨a | q, b | q'⟩ := j
    · exact me n (a, b)
    all_goals exact measurable_const
  have mθ' : ∀ n j, Measurable fun κ => if κ ∈ D then e' n j κ else θ n j κ := fun n j => Measurable.ite mD (me' n j) (mθ n j)
  refine ⟨fun n j κ => if κ ∈ D then e' n j κ else θ n j κ, mθ', ?_⟩
  have key : ∀ n j, mult (fun κ => ph (if κ ∈ D then e' n j κ else θ n j κ)) ((extend f + R : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)) j) = extend (freeStart A₁ A₂ (t n) f) j + mult (fun κ => ph (θ n j κ)) (R j) := fun n j => by
    have s1 : extend (freeStart A₁ A₂ (t n) f) j = mult (fun κ => ph (e' n j κ)) (extend f j) := by
      rw [he', he]; obtain ⟨a | q, b | q'⟩ := j <;> simp [extend, freeStart]
    have fz : ∀ᵐ κ, κ ∉ D → (extend (ρ₁ := ρ₁) (ρ₂ := ρ₂) f j : Packet (Both Space3 Space3)) κ = 0 := by
      rcases extend_cases f j with ⟨i, -, h⟩ | ⟨-, h⟩
      · rw [h]; exact hf i
      · rw [h]; filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (Both Space3 Space3))] with κ h _; exact h
    rw [s1]
    refine Lp.ext ?_
    filter_upwards [coeFn_mult (tame_ph (mθ' n j)) ((extend f + R : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)) j), Lp.coeFn_add (extend f j) (R j), Lp.coeFn_add (mult (fun κ => ph (e' n j κ)) (extend f j)) (mult (fun κ => ph (θ n j κ)) (R j)),
      coeFn_mult (tame_ph (me' n j)) (extend f j), coeFn_mult (tame_ph (mθ n j)) (R j), fz, hR j] with κ k1 k2 k3 k4 k5 k6 k7
    rw [k1, k3, Pi.add_apply, Pi.add_apply, k2, Pi.add_apply, k4, k5]
    by_cases h : κ ∈ D
    · rw [ite_eq_left h, k7 h]; ring
    · rw [ite_eq_right h, k6 h]; ring
  refine squeeze_zero (fun _ => sizeOf₂_nonneg _) (fun n => ?_) (by simpa using (hψ.const_mul (4 : ℝ)).add hθ)
  simp only [key]
  have eq : (extend (ψ n) + rest n - fun j => extend (freeStart A₁ A₂ (t n) f) j + mult (fun κ => ph (θ n j κ)) (R j)) =
      extend (ψ n - freeStart A₁ A₂ (t n) f) + (rest n - fun j => mult (fun κ => ph (θ n j κ)) (R j)) := by
    funext j
    have : extend (ρ₁ := ρ₁) (ρ₂ := ρ₂) (ψ n - freeStart A₁ A₂ (t n) f) j = extend (ψ n) j - extend (freeStart A₁ A₂ (t n) f) j := by obtain ⟨a | q, b | q'⟩ := j <;> simp [extend]
    simp only [Pi.sub_apply, Pi.add_apply, this]; abel
  rw [eq]
  refine (sizeOf₂_add_le _ _).trans (add_le_add_left ?_ _)
  rw [sizeOf₂_extend]
  refine (sizeOf₂_le_sum _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => norm_le_pi_norm _ i).trans_eq ?_)
  simp [Fintype.card_prod]

end PhyslibColdAtoms.Scattering
