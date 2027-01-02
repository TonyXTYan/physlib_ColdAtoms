/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Simulation.VortexCell

/-!
# Conservation of vortex winding on a spacetime grid

## Overview

Each cell has six outward faces. Pair the two copies of every shared face, including
periodic identifications, and leave exterior faces fixed. Neighbours traverse their
common square in opposite directions. Their corner phases must agree up to whole
turns, and all edges must avoid half turns.

For any finite selection of cells, shared faces internal to the selection cancel.
Faces against excluded cells count towards the boundary, including the walls of
holes in a mask. With no net winding through the sides of a time slab, the signed
winding on its two time slices agrees when both are oriented forwards in time.
These statements concern sampled winding. They leave the pairing of crossings
within a cell with several entrances undetermined.

## Key results

* `Glued.opposite` proves that adjacent cells measure opposite outward windings.
* `Glued.restrict`, `restrictMate_fixed_iff` identify the exposed faces
  of a selection.
* `Glued.region_sum`, `Glued.boundary_sum` give zero signed boundary sum.
* `Glued.time_slices` preserves signed winding on slabs with zero net side flux.
* `stationary_glued` exhibits two successive cells sharing a face with unit winding.
-/

namespace PhyslibColdAtoms.Simulation.VortexGrid

open Finset VortexCell

/-- A face as seen from one incident cell. The face index uses the order of `VortexCell.face`. -/
abbrev Port (C : Type*) := C × Fin 6

variable {C : Type*}

/-- Read the corner phases around a face in its outward orientation. -/
def samples (θ : C → Fin 8 → ℝ) (p : Port C) : Fin 4 → ℝ := θ p.1 ∘ face p.2

/-- Outward winding in turns at a given cell face. -/
noncomputable def charge (θ : C → Fin 8 → ℝ) (p : Port C) : ℤ := outward (θ p.1) p.2

/-- Walk a face backwards from the same initial corner. This is the identification
between opposite faces of consecutive axis-aligned cells. -/
def reverseFace : Fin 4 → Fin 4 := ![0, 3, 2, 1]

/-- Reversing the orientation of a regular face negates its winding. -/
theorem winding_reverse {p : Fin 4 → ℝ} (h : Regular p) :
    winding (p ∘ reverseFace) = -winding p := by
  simp [winding, reverseFace]
  rw [reverse_round h.1, reverse_round h.2.1,
    reverse_round h.2.2.1, reverse_round h.2.2.2]
  abel

/-- A grid of regular cells. The involution `mate` pairs shared faces and fixes
exterior faces. Paired samples may use different representatives of each phase. -/
structure Glued (θ : C → Fin 8 → ℝ) (mate : Port C → Port C) : Prop where
  regular : ∀ c i, Regular (θ c ∘ face i)
  involutive : Function.Involutive mate
  shared : ∀ p, mate p ≠ p → ∃ k : Fin 4 → ℤ,
    samples θ (mate p) = fun i => samples θ p (reverseFace i) + k i

variable {θ : C → Fin 8 → ℝ} {mate : Port C → Port C}

/-- Shared corner phases force shared faces to carry opposite outward windings. -/
theorem Glued.opposite (h : Glued θ mate) {p : Port C} (hp : mate p ≠ p) :
    charge θ (mate p) = -charge θ p := by
  obtain ⟨k, hk⟩ := h.shared p hp
  change winding (samples θ (mate p)) = -winding (samples θ p)
  rw [hk]
  exact (winding_add_int (samples θ p ∘ reverseFace) k).trans
    (winding_reverse (h.regular p.1 p.2))

/-- View the face of a selected cell in the original grid. -/
def liftPort {s : Finset C} (p : Port ↥s) : Port C := (p.1.val, p.2)

/-- Passing to the original grid keeps selected faces distinct. -/
theorem liftPort_injective {s : Finset C} : Function.Injective (liftPort (s := s)) := by
  rintro ⟨⟨c, hc⟩, i⟩ ⟨⟨d, hd⟩, j⟩
  simp [liftPort]

section Region

variable [DecidableEq C]

/-- Faces exposed by a finite selection of cells. A partner outside the selection
makes a face exposed even when it lies inside the full grid. -/
def boundary (mate : Port C → Port C) (s : Finset C) : Finset (Port C) :=
  {p ∈ s ×ˢ (univ : Finset (Fin 6)) | mate p = p ∨ (mate p).1 ∉ s}

/-- Restrict a pairing to the selected cells. A face whose partner has been
removed becomes an exterior face, even when it originally crossed a periodic seam. -/
def restrictMate (mate : Port C → Port C) (s : Finset C) (p : Port ↥s) : Port ↥s :=
  if h : (mate (liftPort p)).1 ∈ s then
    (⟨(mate (liftPort p)).1, h⟩, (mate (liftPort p)).2)
  else p

/-- The restricted partner in the coordinates of the full grid. -/
theorem lift_restrictMate {s : Finset C} (p : Port ↥s) :
    liftPort (restrictMate mate s p) =
      if (mate (liftPort p)).1 ∈ s then mate (liftPort p) else liftPort p := by
  unfold restrictMate
  split <;> rfl

/-- Fixed points of the restricted pairing are exactly the boundary of the selection. -/
theorem restrictMate_fixed_iff {s : Finset C} (p : Port ↥s) :
    restrictMate mate s p = p ↔ liftPort p ∈ boundary mate s := by
  rw [← liftPort_injective.eq_iff, lift_restrictMate]
  have hp : (liftPort p).1 ∈ s := p.1.property
  by_cases hm : (mate (liftPort p)).1 ∈ s <;> simp [boundary, hp, hm]

/-- Restriction to any finite selection preserves regularity and consistent gluing.
The selected cells can therefore be used directly as a finite grid. -/
theorem Glued.restrict (h : Glued θ mate) (s : Finset C) :
    Glued (fun c : ↥s => θ c.val) (restrictMate mate s) := by
  refine ⟨fun c => h.regular c.val, ?_, ?_⟩
  · intro p
    by_cases hm : (mate (liftPort p)).1 ∈ s
    · apply liftPort_injective
      have hp : (liftPort p).1 ∈ s := p.1.property
      rw [lift_restrictMate, lift_restrictMate, ite_eq_left hm,
        h.involutive, ite_eq_left hp]
    · have he : restrictMate mate s p = p := by rw [restrictMate, dite_eq_right hm]
      rw [he, he]
  · intro p hp
    have he : liftPort p ∉ boundary mate s := mt (restrictMate_fixed_iff p).mpr hp
    have hmem : (liftPort p).1 ∈ s := p.1.property
    simp [boundary, hmem, not_or] at he
    obtain ⟨k, hk⟩ := h.shared _ he.1
    refine ⟨k, ?_⟩
    change samples θ (liftPort (restrictMate mate s p)) =
      fun i => samples θ (liftPort p) (reverseFace i) + k i
    rw [lift_restrictMate, ite_eq_left he.2, hk]

/-- Signed winding sums to zero on the boundary of any finite selection of cells.
No connectedness is required. Periodic pairs internal to the selection also cancel. -/
theorem Glued.region_sum (h : Glued θ mate) (s : Finset C) :
    ∑ p ∈ boundary mate s, charge θ p = 0 := by
  let ports := s ×ˢ (univ : Finset (Fin 6))
  let exposed (p : Port C) := mate p = p ∨ (mate p).1 ∉ s
  have hall : ∑ p ∈ ports, charge θ p = 0 := by
    rw [sum_product]
    apply sum_eq_zero
    intro c _
    change ∑ i, outward (θ c) i = 0
    exact outward_sum (θ := θ c) (h.regular c)
  have inside (p : Port C) :
      p ∈ ports.filter (fun q => ¬exposed q) ↔
        p.1 ∈ s ∧ mate p ≠ p ∧ (mate p).1 ∈ s := by
    simp [ports, exposed, not_or]
  have hint : ∑ p ∈ ports with ¬exposed p, charge θ p = 0 := by
    apply sum_involution (fun p _ => mate p)
    · intro p hp
      rw [h.opposite ((inside p).mp hp).2.1, add_neg_cancel]
    · exact fun p hp _ => ((inside p).mp hp).2.1
    · intro p hp
      obtain ⟨h₁, hne, h₂⟩ := (inside p).mp hp
      rw [inside, h.involutive p]
      exact ⟨h₂, Ne.symm hne, h₁⟩
    · exact fun p _ => h.involutive p
  have hs := sum_filter_add_sum_filter_not ports exposed (charge θ)
  rw [hint, add_zero, hall] at hs
  exact hs

/-- In the full finite grid only unpaired faces contribute to the boundary. -/
theorem Glued.boundary_sum [Fintype C] (h : Glued θ mate) :
    ∑ p : Port C with mate p = p, charge θ p = 0 := by
  simpa [boundary] using h.region_sum univ

/-- The boundary has as many entrances as exits, counting each crossing once. -/
theorem Glued.region_balance (h : Glued θ mate) (s : Finset C) :
    #{p ∈ boundary mate s | charge θ p = -1} =
      #{p ∈ boundary mate s | charge θ p = 1} := by
  have eq (p : Port C) : charge θ p =
      (if charge θ p = 1 then 1 else 0) - (if charge θ p = -1 then 1 else 0) := by
    have hb : -1 ≤ charge θ p ∧ charge θ p ≤ 1 := winding_bounds (h.regular p.1 p.2)
    split_ifs <;> omega
  have hs := h.region_sum s
  rw [sum_congr rfl (fun p _ => eq p), sum_sub_distrib, sum_boole, sum_boole] at hs
  exact_mod_cast (sub_eq_zero.mp hs).symm

/-- If the net flux through the spatial sides is zero, the outgoing time faces
have the same total winding as the incoming time faces oriented forwards.
For a slab these are the final and initial slices respectively. In a mask, all
exposed time faces count, including those next to a missing time step. -/
theorem Glued.time_slices (h : Glued θ mate) (s : Finset C)
    (hsides : ∑ p ∈ boundary mate s with p.2 ≠ 4 ∧ p.2 ≠ 5, charge θ p = 0) :
    ∑ p ∈ boundary mate s with p.2 = 5, charge θ p =
      -∑ p ∈ boundary mate s with p.2 = 4, charge θ p := by
  apply eq_neg_of_add_eq_zero_left
  conv_lhs => rw [← add_zero (_ + _ : ℤ), ← hsides]
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  refine (sum_congr rfl fun p _ => ?_).trans (h.region_sum s)
  split_ifs <;> omega

end Region

/-- A stationary positive vortex sampled over two time steps, with `false` first. -/
noncomputable def stationary (_ : Bool) : Fin 8 → ℝ :=
  ![0, 1/4, -1/4, 1/2, 0, 1/4, -1/4, 1/2]

/-- Join the upper time face of the first cell to the lower time face of the second. -/
def seam : Port Bool → Port Bool := Equiv.swap (false, 5) (true, 4)

/-- Each cell has one entrance at its earlier time and one exit at its later time. -/
theorem stationary_outward (c : Bool) :
    outward (stationary c) = ![0, 0, 0, 0, -1, 1] := stationary_crossing.2

/-- The two stationary cells agree across their intermediate time slice. -/
theorem stationary_glued : Glued stationary seam := by
  refine ⟨fun _ => stationary_crossing.1, ?_, ?_⟩
  · intro p
    simp [seam]
  · intro p hp
    have h : p = (false, 5) ∨ p = (true, 4) := by
      by_contra! hn
      exact hp (Equiv.swap_apply_of_ne_of_ne hn.1 hn.2)
    refine ⟨fun _ => 0, ?_⟩
    rcases h with rfl | rfl <;> funext i <;> fin_cases i <;>
      simp [seam, samples, stationary, face, reverseFace]

end PhyslibColdAtoms.Simulation.VortexGrid
