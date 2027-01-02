/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibBellTests.Layout

/-!
# From a spacetime schedule to local response tables

At a fixed hidden state, allow potential tag lists at both sites to be
indexed by *both* settings. A change of a registered bit under variation
of the remote setting must require a future-directed causal path. The
certified spacelike separations then eliminate that dependence.

The existence of the potential responses, their agreement with observation
and the conditional setting floor are hypotheses. No spacetime calculation
alone supplies them. The converse construction shows that the hypotheses
can be met for every local record model on the nominal schedule.
-/

namespace PhyslibBellTests

open PhysLibRelativity.SR.Bell PhyslibQuantumMechanics.CHSH MeasureTheory Filter

noncomputable section

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℕ m} {L : Layout}
  {μ : Measure Ω} {ℓ : ℝ}

/-- A potential list of tags at one station, indexed by hidden state
and both choices. The causal hypothesis will remove one choice from the bit. -/
abbrev Responses (Ω : Type*) := Ω → Bool → Bool → List ℝ

/-- At a given slot, require the setting floor after revealing the past
and hidden responses. The causal assumption concerns the bit fixed by
the readout deadline. There is no restriction on later discarded tags.
Use the probability law of successful heralds for this particular slot. -/
def Capture.CausalAt (c : Capture L F) (μ : Measure Ω) (ℓ : ℝ) (n : ℕ) : Prop :=
  ∃ (G : MeasurableSpace Ω) (A B : Responses Ω),
    let _ : MeasurableSpace Ω := m
    F n ≤ G ∧ G ≤ m ∧
    (∀ x y, Measurable[G] (fun ω => L.left.click n (A ω x y))) ∧
    (∀ x y, Measurable[G] (fun ω => L.right.click n (B ω x y))) ∧
    (∀ᵐ ω ∂μ,
      let d := c.raw n ω
      d.left = A ω d.settings.1 d.settings.2 ∧ d.right = B ω d.settings.1 d.settings.2) ∧
    (∀ᵐ ω ∂μ, ∀ x y y', L.left.click n (A ω x y) ≠ L.left.click n (A ω x y') →
      Lorentz.Vector.causallyFollows (L.schedule.trial n).chooseB (L.schedule.trial n).outA) ∧
    (∀ᵐ ω ∂μ, ∀ x x' y, L.right.click n (B ω x y) ≠ L.right.click n (B ω x' y) →
      Lorentz.Vector.causallyFollows (L.schedule.trial n).chooseA (L.schedule.trial n).outB) ∧
    ∀ s, ∀ᵐ ω ∂μ, ℓ ≤ μ[fun u => if (c.raw n u).settings = s then (1 : ℝ) else 0 | G] ω

/-- The gaps in the schedule rule out both paths. At fixed hidden
information each station can therefore hold the remote input at false. -/
theorem Capture.CausalAt.localAt {c : Capture L F} {n : ℕ} (h : c.CausalAt μ ℓ n) :
    LocalAt μ (F n) ℓ (c.run.read n) := by
  obtain ⟨G, A, B, hF, hG, ha, hb, he, hA, hB, hp⟩ := h
  let _ : MeasurableSpace Ω := m
  refine ⟨G, fun x ω => L.left.click n (A ω x false),
    fun y ω => L.right.click n (B ω false y), hF, hG, fun x => ha x false,
    fun y => hb false y, ?_, hp⟩
  filter_upwards [he, hA, hB] with ω hd hu hv
  have hlocal := (L.schedule.separated n).remote_independent
    (fun x y => L.left.click n (A ω x y)) (fun x y => L.right.click n (B ω x y))
    hu hv (c.raw n ω).settings.1 (c.raw n ω).settings.2
  exact Prod.ext ((congrArg (L.left.click n) hd.1).trans hlocal.1)
    ((congrArg (L.right.click n) hd.2).trans hlocal.2)

/-- Every local model has a causal realisation by empty lists and pairs
of simultaneous tags. In particular the constraints on clocks, readout,
hidden responses and the setting floor can hold together. -/
theorem causal_encode (L : Layout) {R : Run F} {n : ℕ}
    (h : LocalAt μ (F n) ℓ (R.read n)) : (encode L R).CausalAt μ ℓ n := by
  obtain ⟨G, a, b, hF, hG, ha, hb, he, hp⟩ := h
  refine ⟨G, fun ω x _ => tags L.left n (a x ω), fun ω _ y => tags L.right n (b y ω),
    hF, hG, ?_, ?_, ?_, ?_, ?_, hp⟩
  · intro x y
    simpa using ha x
  · intro x y
    simpa using hb y
  · filter_upwards [he] with ω hω
    simp [encode, hω]
  · exact ae_of_all _ fun _ _ _ _ hh => (hh rfl).elim
  · exact ae_of_all _ fun _ _ _ _ hh => (hh rfl).elim

/-- Equivalence on the encoded streams, with no independence between trials. -/
theorem causal_encode_iff (L : Layout) (R : Run F) (n : ℕ) :
    (encode L R).CausalAt μ ℓ n ↔ LocalAt μ (F n) ℓ (R.read n) :=
  ⟨fun h => by simpa using h.localAt, causal_encode L⟩

end
end PhyslibBellTests
