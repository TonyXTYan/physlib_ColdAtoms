/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.TrialLaw
import PhyslibColdAtoms.Scattering.WholeWave

/-!
# How often one atom alone has a selected momentum

## Overview

An accidental coincidence joins two atoms of different pairs. These two know nothing of each other, so the chance of an accidental coincidence is at most the chance that the first atom alone has a momentum near the selected ones, times
the same chance for the second. Only a few atoms of a pair have such momenta, and this product is small.

The pulses move the atoms between the rungs of momentum but leave their offsets nearly alone. So both chances can be read off before the pulses.

## Key results

* `alone₁`, `alone₂` : the part of a pair whose first, or second, atom has its offset in a given set, on any rung.
* `eventually_alone₁_le`, `eventually_alone₂_le` : **the pulses don't make these parts larger**, up to as little as we like after long flights, for all wanders of the laser phases at once.
* `sum_accidental_le` : **the chance of an accidental coincidence is at most the product of the two chances.**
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

/-- The selected counts are part of both. -/
lemma sum_counts_le_alone {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] {E : Set (Space3 × Space3)} {K₁ K₂ : Set Space3} (sub : E ⊆ K₁ ×ˢ K₂) (b : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)) :
    ∑ i, countIn (bothIn E) (b (rung₂ i)) ≤ alone₁ K₁ b ∧ ∑ i, countIn (bothIn E) (b (rung₂ i)) ≤ alone₂ K₂ b := by
  have inj : Function.Injective (rung₂ (ρ₁ := ρ₁) (ρ₂ := ρ₂)) := fun i j h => by
    simp only [rung₂, Prod.mk.injEq, Sum.inl.injEq] at h; exact Prod.ext h.1 h.2
  have main : ∀ {C : Set (Both Space3 Space3)}, bothIn E ⊆ C → ∑ i, countIn (bothIn E) (b (rung₂ i)) ≤ ∑ j, countIn C (b j) := fun {C} h =>
    calc _ ≤ ∑ i, countIn C (b (rung₂ i)) := Finset.sum_le_sum fun i _ => setIntegral_mono_set (integrable_norm_sq_packet _).integrableOn (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ h)
      _ = ∑ j ∈ Finset.univ.map ⟨rung₂, inj⟩, countIn C (b j) := by rw [Finset.sum_map]; rfl
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => countIn_nonneg _ _
  exact ⟨main fun κ h => (sub h).1, main fun κ h => (sub h).2⟩

/-! ## B. The pulses keep it -/

section Keep

variable {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂] {A₁ A₂ : FlyingAtom} {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {B X K : ℝ} {σ ρ₀ ρ' : ℝ}

/-- What an error in the amplitudes changes in the size of a part of them. -/
lemma abs_sizeOf₂_sq_sub_le {S ι : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] [Fintype ι] (P : Packet S →L[ℂ] Packet S) (hP : ∀ g, ‖P g‖ ≤ ‖g‖)
    (x y : ι → Packet S) : |sizeOf₂ (fun j => P (x j)) ^ 2 - sizeOf₂ (fun j => P (y j)) ^ 2| ≤ sizeOf₂ (x - y) * (2 * sizeOf₂ y + sizeOf₂ (x - y)) := by
  have n : ∀ z : ι → Packet S, sizeOf₂ (fun j => P (z j)) ≤ sizeOf₂ z := fun z => Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hP _) 2)
  have t1 := sizeOf₂_add_le (fun j => P (x j - y j)) (fun j => P (y j))
  have t2 := sizeOf₂_add_le (fun j => P (y j - x j)) (fun j => P (x j))
  have e1 : ((fun j => P (x j - y j)) + fun j => P (y j)) = fun j => P (x j) := by funext j; simp
  have e2 : ((fun j => P (y j - x j)) + fun j => P (x j)) = fun j => P (y j) := by funext j; simp
  have e3 : sizeOf₂ (fun j => P (y j - x j)) = sizeOf₂ (fun j => P (x j - y j)) := by
    rw [sizeOf₂, sizeOf₂]; congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    rw [← neg_sub (x j) (y j), map_neg, norm_neg]
  have d : sizeOf₂ (fun j => P (x j - y j)) ≤ sizeOf₂ (x - y) := n (x - y)
  have vy := n y
  have u0 := sizeOf₂_nonneg fun j => P (x j)
  have v0 := sizeOf₂_nonneg fun j => P (y j)
  rw [e1] at t1
  rw [e2, e3] at t2
  obtain ⟨u, hu⟩ : ∃ u, u = sizeOf₂ fun j => P (x j) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = sizeOf₂ fun j => P (y j) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = sizeOf₂ (x - y) := ⟨_, rfl⟩
  have w0 : 0 ≤ w := by rw [hw]; exact sizeOf₂_nonneg _
  rw [← hu, ← hv] at t1 t2 ⊢
  rw [← hv] at vy v0
  rw [← hu] at u0
  rw [← hw] at d ⊢
  rw [sq_sub_sq, abs_mul, mul_comm]
  refine mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) ?_ (abs_nonneg _) w0
  rw [abs_of_nonneg (by positivity)]; linarith

/-- The counts in a set, with an error in the amplitudes of the whole. -/
lemma abs_countIn_sum_sub_le {ι : Type*} [Fintype ι] {D : Set (Both Space3 Space3)} (mD : MeasurableSet D) (x y : ι → Packet (Both Space3 Space3)) :
    |∑ j, countIn D (x j) - ∑ j, countIn D (y j)| ≤ sizeOf₂ (x - y) * (2 * sizeOf₂ y + sizeOf₂ (x - y)) := by
  classical
  have e : ∀ z : ι → Packet (Both Space3 Space3), ∑ j, countIn D (z j) = sizeOf₂ (fun j => mult (D.indicator fun _ => (1 : ℂ)) (z j)) ^ 2 := fun z => by
    rw [sizeOf₂_sq]; exact Finset.sum_congr rfl fun j _ => countIn_eq mD _
  rw [e, e]
  exact abs_sizeOf₂_sq_sub_le _ (fun g => (norm_mult_le (measurable_const.indicator mD) (C := 1) (fun x => by by_cases h : x ∈ D <;> simp [h]) g).trans_eq (one_mul _)) x y

/-- Phases don't change the counts. -/
lemma countIn_phase {D : Set (Both Space3 Space3)} {θ : Both Space3 Space3 → ℝ} (mθ : Measurable θ) (f : Packet (Both Space3 Space3)) : countIn D (mult (fun κ => ph (θ κ)) f) = countIn D f := by
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [coeFn_mult (tame_ph mθ) f] with κ h
  rw [h, norm_mul, norm_ph, one_mul]

variable {p : Both Space3 Space3 → Space3} {q : Space3 → Both Space3 Space3}

/-- The counts in a compact set of a part of the momentum, on all rungs together. -/
theorem eventually_part_le (c₁ : A₁.Careful r₁ B X K) (c₂ : A₂.Careful r₂ B X K) (u : UniformBeams A₁ A₂) (T0 : 0 ≤ σ) (R0 : ρ₀ ≤ ρ') (cp : Continuous p) (cq : Continuous q) (hpq : ∀ a κ, ⟪q a, κ⟫_ℝ = ⟪a, p κ⟫_ℝ)
    {k : Set Space3} (ck : IsCompact k) {G : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    {start : ℕ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} {θ : ℕ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Both Space3 Space3 → ℝ} (mθ : ∀ n j, Measurable (θ n j))
    (settles : Tendsto (fun n => sizeOf₂ (start n - fun j => mult (fun κ => ph (θ n j κ)) (G j))) atTop (𝓝 0)) (φ₁ φ₂ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ {W : Wander} {a b : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)}, SweptFlight A₁ A₂ r₁ r₂ W (t n) σ ρ₀ ρ' φ₁ φ₂ a b → a 0 = start n →
      ∑ j, countIn (p ⁻¹' k) (b ρ' j) ≤ ∑ j, countIn (p ⁻¹' k) (start n j) + ε := by
  have mk : MeasurableSet (p ⁻¹' k) := ck.measurableSet.preimage cp.measurable
  obtain ⟨h, h1, h2, h3⟩ := exists_window_part ck cp G (show 0 < ε / 4 by positivity)
  have wh := window_part h cp cq hpq
  obtain ⟨V, hV⟩ : ∃ V, V = ∑ j, countIn (p ⁻¹' k) (G j) := ⟨_, rfl⟩
  have h3' : sizeOf₂ (fun j => mult (fun κ => h (p κ)) (G j)) ^ 2 ≤ V + ε / 4 := by rw [hV]; exact h3
  have V0 : 0 ≤ V := by rw [hV]; exact Finset.sum_nonneg fun _ _ => countIn_nonneg _ _
  obtain ⟨v, hv⟩ : ∃ v, v = √(V + ε / 4) := ⟨_, rfl⟩
  have v0 : 0 ≤ v := by rw [hv]; exact Real.sqrt_nonneg _
  have v2 : v ^ 2 = V + ε / 4 := by rw [hv, Real.sq_sqrt (by positivity)]
  have hw : sizeOf₂ (fun j => mult (fun κ => h (p κ)) (G j)) ≤ v := (sq_le_sq₀ (sizeOf₂_nonneg _) v0).1 (h3'.trans_eq v2.symm)
  obtain ⟨N, hN⟩ : ∃ N, N = 1 + sizeOf₂ G := ⟨_, rfl⟩
  have G0 := sizeOf₂_nonneg G
  have N0 : 0 < N := by rw [hN]; linarith
  obtain ⟨s, hs⟩ : ∃ s, s = min 1 (ε / (4 * (2 * (v + N) + 1))) := ⟨_, rfl⟩
  have s0 : 0 < s := by rw [hs]; positivity
  have s1 : s ≤ 1 := by rw [hs]; exact min_le_left _ _
  have s2 : s * (4 * (2 * (v + N) + 1)) ≤ ε := by rw [← le_div_iff₀ (by positivity), hs]; exact min_le_right _ _
  filter_upwards [eventually_window_flight c₁ c₂ u T0 R0 wh ht φ₁ φ₂ (show 0 < s / 2 / N by positivity), settles.eventually (gt_mem_nhds (show 0 < s / 2 by positivity))] with n k1 k3 W a b fly a0
  obtain ⟨z0, z1⟩ := start_window_le wh.tame (fun κ => h2 (p κ)) (mθ n) k3.le hw
  have m := k1 fly
  rw [a0] at m
  have z0' : sizeOf₂ (start n) ≤ N := z0.trans (by rw [hN]; linarith)
  have q1 : s / 2 / N * sizeOf₂ (start n) ≤ s / 2 := (mul_le_mul_of_nonneg_left z0' (by positivity)).trans_eq (by field_simp)
  have fin : sizeOf₂ (fun i => mult (fun κ => h (p κ)) (b ρ' i)) ≤ v + s := by linarith
  have after := (sum_countIn_le_window wh.tame (fun κ => h2 (p κ)) mk (fun κ hκ => h1 _ hκ) (b ρ')).trans (pow_le_pow_left₀ (sizeOf₂_nonneg _) fin 2)
  -- the start has the counts of `G`
  have same := abs_countIn_sum_sub_le mk (start n) fun j => mult (fun κ => ph (θ n j κ)) (G j)
  simp only [countIn_phase (mθ n _)] at same
  rw [sizeOf₂_phase (mθ n) G, ← hV] at same
  obtain ⟨d, hd⟩ : ∃ d, d = sizeOf₂ (start n - fun j => mult (fun κ => ph (θ n j κ)) (G j)) := ⟨_, rfl⟩
  rw [← hd] at same k3
  have d0 : 0 ≤ d := by rw [hd]; exact sizeOf₂_nonneg _
  have low := (abs_le.1 same).1
  have q2 : d * (2 * sizeOf₂ G + d) ≤ s * (2 * N + 1) := mul_le_mul (by linarith) (by rw [hN]; linarith) (by positivity) s0.le
  have q3 : (v + s) ^ 2 ≤ v ^ 2 + s * (2 * v + 1) := by nlinarith
  nlinarith [mul_nonneg s0.le v0, mul_nonneg s0.le N0.le]

/-- **The pulses don't make the part larger whose first atom has a given offset**, up to as little as we like. -/
theorem eventually_alone₁_le (c₁ : A₁.Careful r₁ B X K) (c₂ : A₂.Careful r₂ B X K) (u : UniformBeams A₁ A₂) (T0 : 0 ≤ σ) (R0 : ρ₀ ≤ ρ') {k : Set Space3} (ck : IsCompact k)
    {G : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    {start : ℕ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} {θ : ℕ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Both Space3 Space3 → ℝ} (mθ : ∀ n j, Measurable (θ n j))
    (settles : Tendsto (fun n => sizeOf₂ (start n - fun j => mult (fun κ => ph (θ n j κ)) (G j))) atTop (𝓝 0)) (φ₁ φ₂ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ {W : Wander} {a b : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)}, SweptFlight A₁ A₂ r₁ r₂ W (t n) σ ρ₀ ρ' φ₁ φ₂ a b → a 0 = start n →
      alone₁ k (b ρ') ≤ alone₁ k (start n) + ε :=
  eventually_part_le c₁ c₂ u T0 R0 (p := fun κ => κ.fst) (q := fun a => WithLp.toLp 2 (a, 0)) (by fun_prop) (by fun_prop) (fun a κ => by simp [WithLp.prod_inner_apply]) ck ht mθ settles φ₁ φ₂ hε

/-- The same for the second atom. -/
theorem eventually_alone₂_le (c₁ : A₁.Careful r₁ B X K) (c₂ : A₂.Careful r₂ B X K) (u : UniformBeams A₁ A₂) (T0 : 0 ≤ σ) (R0 : ρ₀ ≤ ρ') {k : Set Space3} (ck : IsCompact k)
    {G : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    {start : ℕ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} {θ : ℕ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Both Space3 Space3 → ℝ} (mθ : ∀ n j, Measurable (θ n j))
    (settles : Tendsto (fun n => sizeOf₂ (start n - fun j => mult (fun κ => ph (θ n j κ)) (G j))) atTop (𝓝 0)) (φ₁ φ₂ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ {W : Wander} {a b : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)}, SweptFlight A₁ A₂ r₁ r₂ W (t n) σ ρ₀ ρ' φ₁ φ₂ a b → a 0 = start n →
      alone₂ k (b ρ') ≤ alone₂ k (start n) + ε :=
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

/-- The chance to find the first atom with its offset in `K`. -/
lemma pairLaw_fst (hb : 0 < sizeOf₂ b) {K : Set Space3} (mK : MeasurableSet K) : (pairLaw r₁ r₂ b).fst {y | y.2 ∈ K} = ENNReal.ofReal (alone₁ K b / sizeOf₂ b ^ 2) := by
  have m : MeasurableSet {y : ℤ × Space3 | y.2 ∈ K} := mK.preimage measurable_snd
  rw [Measure.fst_apply m, pairLaw_preimage hb (m.preimage measurable_fst) (C := (fun κ : Both Space3 Space3 => κ.fst) ⁻¹' K) (mK.preimage measurable_both.1) fun _ => rfl]; rfl

/-- The chance to find the second atom with its offset in `K`. -/
lemma pairLaw_snd (hb : 0 < sizeOf₂ b) {K : Set Space3} (mK : MeasurableSet K) : (pairLaw r₁ r₂ b).snd {y | y.2 ∈ K} = ENNReal.ofReal (alone₂ K b / sizeOf₂ b ^ 2) := by
  have m : MeasurableSet {y : ℤ × Space3 | y.2 ∈ K} := mK.preimage measurable_snd
  rw [Measure.snd_apply m, pairLaw_preimage hb (m.preimage measurable_snd) (C := (fun κ : Both Space3 Space3 => κ.snd) ⁻¹' K) (mK.preimage measurable_both.2) fun _ => rfl]; rfl

/-- **An accidental coincidence needs two atoms that both have a selected offset by themselves**, and they are independent. The four outcomes together have at most the product of the two chances. -/
theorem sum_accidental_le (hb : 0 < sizeOf₂ b) {E : Set (Space3 × Space3)} {K₁ K₂ : Set Space3} (mK₁ : MeasurableSet K₁) (mK₂ : MeasurableSet K₂) (sub : E ⊆ K₁ ×ˢ K₂) :
    ∑ i, ∑ j, ((pairLaw r₁ r₂ b).fst.prod (pairLaw r₁ r₂ b).snd) (rungSet E i j) ≤ ENNReal.ofReal (alone₁ K₁ b / sizeOf₂ b ^ 2 * (alone₂ K₂ b / sizeOf₂ b ^ 2)) := by
  have := isProbabilityMeasure_pairLaw (r₁ := r₁) (r₂ := r₂) hb
  obtain ⟨S, hS⟩ : ∃ S : Set Space3 → Fin 2 → Set (ℤ × Space3), S = fun (K : Set Space3) (i : Fin 2) => {y : ℤ × Space3 | y.1 = (i : ℤ) ∧ y.2 ∈ K} := ⟨_, rfl⟩
  have two : ∀ (μ : Measure (ℤ × Space3)) {K : Set Space3}, MeasurableSet K → ∑ i, μ (S K i) ≤ μ {y | y.2 ∈ K} := fun μ K mK => by
    have m : ∀ i, MeasurableSet (S K i) := fun i => by rw [hS]; exact ((measurableSet_singleton (i : ℤ)).preimage measurable_fst).inter (mK.preimage measurable_snd)
    rw [← measure_biUnion_finset (fun i _ j _ hij => disjoint_left.2 fun y h h' => hij ?_) fun i _ => m i]
    · refine measure_mono (iUnion₂_subset fun i _ y h => ?_)
      rw [hS] at h; exact h.2
    · rw [hS] at h h'
      have := h.1.symm.trans h'.1
      exact Fin.ext (by exact_mod_cast this)
  calc _ ≤ ∑ i, ∑ j, (pairLaw r₁ r₂ b).fst (S K₁ i) * (pairLaw r₁ r₂ b).snd (S K₂ j) := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
        rw [← Measure.prod_prod]
        refine measure_mono fun y h => ?_
        have k := sub h.2.2
        rw [hS]; exact ⟨⟨h.1, k.1⟩, h.2.1, k.2⟩
    _ = (∑ i, (pairLaw r₁ r₂ b).fst (S K₁ i)) * ∑ j, (pairLaw r₁ r₂ b).snd (S K₂ j) := by rw [Finset.sum_mul_sum]
    _ ≤ _ := by
        rw [ENNReal.ofReal_mul (div_nonneg (alone₁_nonneg _ _) (sq_nonneg _)), ← pairLaw_fst hb mK₁, ← pairLaw_snd hb mK₂]
        exact mul_le_mul' (two _ mK₁) (two _ mK₂)

end Accidental

/-! ## D. The start of the whole pair -/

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
