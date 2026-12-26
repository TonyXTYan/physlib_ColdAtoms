/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Simulation.VortexGrid
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Rotate
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Order.Setoid.Partition

/-!
# Vortex paths and loops on a finite grid

## Overview

Retain the regular cells in which exactly two faces carry winding. Each such
cell contributes one directed segment from its negative face to its positive
face. Join two segments when their faces are paired by the grid. A face against
a discarded cell is exposed, just like one at the outer boundary.

Every segment belongs to exactly one open path or one closed loop. To see why,
extend a list of consecutive segments without repetitions as far as possible.
It can only meet itself at the ends, because a segment cannot have two
predecessors or two successors. Otherwise both ends lie on exposed faces.
All complete traversals of the same path agree, with the freedom to choose
a starting segment on a loop.

This describes the connections forced by the samples. It makes no choice
inside a cell with several entrances and gives no bound on motion missed
between samples.

## Key results

* `partition` and `Worldline.order` give disjoint supports and the order
  of traversal for any finite relation with at most one neighbour each way.
* `two_faces` and `decomposition` derive the oriented partition from the
  winding on the six faces of each retained cell.
* `region_decomposition` identifies the open ends on the boundary of a selection.
* `stationary_path` and `periodic_loop` give an open path and a loop.
-/

namespace PhyslibColdAtoms.Simulation.VortexPaths

variable {C : Type*} {R : C → C → Prop} {l : List C}

/-- No segment has two distinct successors or two distinct predecessors. -/
def Unbranched (R : C → C → Prop) : Prop :=
  (∀ ⦃x y z⦄, R x y → R x z → y = z) ∧ (∀ ⦃x y z⦄, R y x → R z x → y = z)

/-- An ordered list of distinct segments. Its last segment leads back to its first
or neither end admits a continuation. A loop lists its first segment only once. -/
def Worldline (R : C → C → Prop) (l : List C) : Prop :=
  ∃ h : l ≠ [], l.Nodup ∧ l.IsChain R ∧
    (R (l.getLast h) (l.head h) ∨
      ((∀ x, ¬ R x (l.head h)) ∧ (∀ x, ¬ R (l.getLast h) x)))

/-- The sets of segments carried by complete paths and loops. A loop is counted
once, independently of where its list starts. -/
def components (R : C → C → Prop) : Set (Set C) :=
  {s | ∃ l, Worldline R l ∧ s = {x | x ∈ l}}

private theorem prev_or_first (h : l.IsChain R) (ne : l ≠ []) {x : C} (hx : x ∈ l) :
    x = l.head ne ∨ ∃ y ∈ l.dropLast, R y x := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hx
  by_cases ha : a = []
  · subst a
    exact Or.inl rfl
  right
  refine ⟨a.getLast ha, ?_, h.rel_getLast_head_of_append ha (by simp)⟩
  rw [List.dropLast_append_cons]
  exact List.mem_append_left _ (List.getLast_mem ha)

private theorem next_or_last (h : l.IsChain R) (ne : l ≠ []) {x : C} (hx : x ∈ l) :
    x = l.getLast ne ∨ ∃ y ∈ l.tail, R x y := by
  have hr : l.reverse.IsChain (fun a b => R b a) := List.isChain_reverse.mpr h
  rcases prev_or_first hr (by simpa) (List.mem_reverse.mpr hx) with hx' | hs
  · exact Or.inl (hx'.trans (List.head_reverse _))
  · exact Or.inr (by simpa using hs)

private theorem head_not_tail (nd : l.Nodup) (ne : l ≠ []) : l.head ne ∉ l.tail := by
  cases l with
  | nil => contradiction
  | cons x xs => exact (List.nodup_cons.mp nd).1

-- A possible continuation inside a simple chain must close it. Joining its
-- interior would give a segment two different predecessors.
private theorem closes (u : Unbranched R) (nd : l.Nodup) (h : l.IsChain R)
    (ne : l ≠ []) {x : C} (hx : x ∈ l) (hr : R x (l.head ne)) :
    R (l.getLast ne) (l.head ne) := by
  rcases next_or_last h ne hx with rfl | ⟨y, hy, hxy⟩
  · exact hr
  · exact (head_not_tail nd ne ((u.1 hxy hr) ▸ hy)).elim

private theorem longest [Fintype C] (R : C → C → Prop) (x : C) :
    ∃ l : List C, x ∈ l ∧ l.Nodup ∧ l.IsChain R ∧
      ∀ m : List C, x ∈ m → m.Nodup → m.IsChain R → m.length ≤ l.length := by
  classical
  let P (n : ℕ) := ∃ m : List C, x ∈ m ∧ m.Nodup ∧ m.IsChain R ∧ m.length = n
  have start : P [x].length := ⟨[x], by simp, by simp, .singleton _, rfl⟩
  have b : [x].length ≤ Fintype.card C := List.Nodup.length_le_card (by simp)
  obtain ⟨l, hx, nd, h, e⟩ := Nat.findGreatest_spec b start
  refine ⟨l, hx, nd, h, fun m hm nm cm => ?_⟩
  rw [e]
  exact Nat.le_findGreatest nm.length_le_card (show P m.length from ⟨m, hm, nm, cm, rfl⟩)

/-- On a finite set with no branching, each segment lies on an open path or a loop. -/
theorem exists_worldline [Fintype C] (u : Unbranched R) (x : C) :
    ∃ l : List C, x ∈ l ∧ Worldline R l := by
  obtain ⟨l, hx, nd, h, bound⟩ := longest R x
  have ne := List.ne_nil_of_mem hx
  refine ⟨l, hx, ne, nd, h, ?_⟩
  by_cases loop : R (l.getLast ne) (l.head ne)
  · exact Or.inl loop
  right
  constructor
  · intro a ha
    by_cases mem : a ∈ l
    · exact loop (closes u nd h ne mem ha)
    have longer := bound (a :: l) (List.mem_cons_of_mem _ hx)
      (List.nodup_cons.mpr ⟨mem, nd⟩) (h.cons (by simpa [List.head?_eq_some_head ne]))
    simp at longer
  · intro b hb
    by_cases mem : b ∈ l
    · have ur : Unbranched (fun a b => R b a) := ⟨u.2, u.1⟩
      apply loop
      have hr : l.reverse.IsChain (fun a b => R b a) := List.isChain_reverse.mpr h
      have rev := closes ur (List.nodup_reverse.mpr nd) hr (by simpa)
        (List.mem_reverse.mpr mem) (by simpa using hb)
      simpa using rev
    have longer := bound (l ++ [b]) (List.mem_append_left _ hx)
      (by rw [← List.nodup_reverse]; simp [nd, mem])
      (h.append (.singleton _) (by simpa [List.getLast?_eq_some_getLast ne]))
    simp at longer

/-- A shared crossing cannot pass from a segment on the line to one outside it. -/
theorem Worldline.adjacent (w : Worldline R l) (u : Unbranched R)
    {a b : C} (hab : R a b) : a ∈ l ↔ b ∈ l := by
  obtain ⟨ne, _, h, ends⟩ := w
  constructor
  · intro ha
    rcases next_or_last h ne ha with rfl | ⟨y, hy, hay⟩
    · rcases ends with loop | stop
      · exact u.1 loop hab ▸ List.head_mem ne
      · exact (stop.2 _ hab).elim
    · exact u.1 hay hab ▸ List.mem_of_mem_tail hy
  · intro hb
    rcases prev_or_first h ne hb with rfl | ⟨x, hx, hxb⟩
    · rcases ends with loop | stop
      · exact u.2 loop hab ▸ List.getLast_mem ne
      · exact (stop.1 _ hab).elim
    · exact u.2 hxb hab ▸ List.mem_of_mem_dropLast hx

private theorem contained {m : List C} (w : Worldline R l) (u : Unbranched R)
    (h : m.IsChain R) {x : C} (hx : x ∈ l) (hy : x ∈ m) : ∀ y ∈ m, y ∈ l := by
  have ne := List.ne_nil_of_mem hy
  have all := h.induction (fun z => m.head ne ∈ l ↔ z ∈ l) m
    (fun _ _ hab ih => ih.trans (w.adjacent u hab)) (fun _ => Iff.rfl)
  exact fun y hmy => (all y hmy).mp ((all x hy).mpr hx)

/-- The supports of all paths and loops form a partition. In particular every
segment is used exactly once, and two lines that meet have the same support. -/
theorem partition [Fintype C] (u : Unbranched R) : Setoid.IsPartition (components R) := by
  constructor
  · rintro ⟨l, ⟨ne, _⟩, e⟩
    have hm : l.head ne ∈ ({x | x ∈ l} : Set C) := List.head_mem ne
    rw [← e] at hm
    exact hm
  intro x
  obtain ⟨l, hx, w⟩ := exists_worldline u x
  refine ⟨{a | a ∈ l}, ⟨⟨l, w, rfl⟩, hx⟩, ?_⟩
  rintro s ⟨⟨m, v, rfl⟩, hy⟩
  have ch : ∀ {k : List C}, Worldline R k → k.IsChain R := fun hw => hw.choose_spec.2.1
  exact Set.ext fun y => ⟨contained w u (ch v) hx hy y, contained v u (ch w) hy hx y⟩

private theorem remove_first {a : C} {s t : List C}
    (ns : (a :: s).Nodup) (nt : (a :: t).Nodup)
    (e : ∀ x, x ∈ a :: s ↔ x ∈ a :: t) : ∀ x, x ∈ s ↔ x ∈ t := by
  intro x
  by_cases hx : x = a
  · subst x
    simp [(List.nodup_cons.mp ns).1, (List.nodup_cons.mp nt).1]
  · simpa [hx] using e x

-- With the first segment fixed, the successor rule fixes the order.
private theorem same_order (u : Unbranched R) {a : C} {s t : List C}
    (h : (a :: s).IsChain R) (k : (a :: t).IsChain R)
    (ns : (a :: s).Nodup) (nt : (a :: t).Nodup)
    (e : ∀ x, x ∈ a :: s ↔ x ∈ a :: t) : a :: s = a :: t := by
  induction s generalizing a t with
  | nil =>
    cases t with
    | nil => rfl
    | cons y ys => exact False.elim (by simpa using remove_first ns nt e y)
  | cons x xs ih =>
    cases t with
    | nil => exact False.elim (by simpa using remove_first ns nt e x)
    | cons y ys =>
      have hi := List.isChain_cons_cons.mp h
      have ki := List.isChain_cons_cons.mp k
      have he := u.1 hi.1 ki.1
      subst y
      exact congrArg (a :: ·) (ih hi.2 ki.2 (List.nodup_cons.mp ns).2
        (List.nodup_cons.mp nt).2 (remove_first ns nt e))

/-- Two complete traversals sharing a segment agree in order. Only a loop
can have a different first segment, in which case the lists are cyclic rotations. -/
theorem Worldline.order {m : List C} (u : Unbranched R) (w : Worldline R l)
    (v : Worldline R m) {x : C} (hl : x ∈ l) (hm : x ∈ m) :
    l = m ∨ (List.IsRotated l m ∧ ∃ ne : l ≠ [], R (l.getLast ne) (l.head ne)) := by
  have h := w.choose_spec.2.1
  have k := v.choose_spec.2.1
  have e := fun y => Iff.intro (contained v u h hm hl y) (contained w u k hl hm y)
  obtain ⟨nl, dl, _, wl⟩ := w
  obtain ⟨nm, dm, _, vm⟩ := v
  cases l with
  | nil => contradiction
  | cons a s =>
    obtain ⟨p, t, rfl⟩ := List.append_of_mem ((e a).mp List.mem_cons_self)
    by_cases hp : p = []
    · subst p
      exact Or.inl (same_order u h k dl dm e)
    have loop : R ((a :: s).getLast nl) a :=
      wl.resolve_right fun stop => stop.1 _ (k.rel_getLast_head_of_append hp (by simp))
    have back : ∀ y ∈ a :: s, ∃ z, R z y := by
      intro y hy
      rcases prev_or_first h nl hy with rfl | ⟨z, _, hz⟩
      · exact ⟨_, loop⟩
      · exact ⟨z, hz⟩
    obtain ⟨z, hz⟩ := back _ ((e _).mpr (List.head_mem nm))
    have close := vm.resolve_right fun stop => stop.1 z hz
    rw [List.head_append_of_ne_nil hp, List.getLast_append_of_ne_nil _ (by simp)] at close
    have rot : ((a :: t) ++ p).IsChain R :=
      k.right_of_append.append k.left_of_append (by
        simpa [List.getLast?_eq_some_getLast (List.cons_ne_nil a t),
          List.head?_eq_some_head hp] using close)
    have eq : a :: s = (a :: t) ++ p :=
      same_order u h rot dl (List.nodup_append_comm.mp dm)
        (fun y => (e y).trans List.perm_append_comm.mem_iff)
    exact Or.inr ⟨eq.symm ▸ List.isRotated_append, nl, loop⟩

open VortexCell VortexGrid Finset

variable {θ : C → Fin 8 → ℝ} {mate : Port C → Port C} {enter leave : C → Fin 6}

/-- The selected faces are exactly the negative and positive crossings in each cell. -/
def Oriented (θ : C → Fin 8 → ℝ) (enter leave : C → Fin 6) : Prop :=
  (∀ c i, outward (θ c) i = -1 ↔ i = enter c) ∧
  (∀ c i, outward (θ c) i = 1 ↔ i = leave c)

/-- Two nonzero faces in a regular cell determine an entrance and an exit. -/
theorem two_faces {p : Fin 8 → ℝ} (h : ∀ i, Regular (p ∘ face i))
    (two : #{i | outward p i ≠ 0} = 2) :
    (∃! i, outward p i = -1) ∧ ∃! i, outward p i = 1 := by
  let faces := (univ : Finset (Fin 6))
  have split : {i ∈ faces | outward p i ≠ 0} =
      {i ∈ faces | outward p i = -1} ∪ {i ∈ faces | outward p i = 1} := by
    rw [← filter_or]
    apply filter_congr
    intro i _
    have b : -1 ≤ outward p i ∧ outward p i ≤ 1 := winding_bounds (h i)
    omega
  rw [split, card_union_of_disjoint (disjoint_filter.mpr (by intros; omega))] at two
  have n : #{i | outward p i = -1} = 1 := by
    have eq := balance h
    dsimp only [faces] at two
    omega
  have one : ∃! i, outward p i = -1 := by simpa [card_eq_one_iff_existsUnique] using n
  exact ⟨one, (single_crossing h).mp one⟩

/-- Two consecutive segments have the same shared face, seen from opposite cells. -/
def Follows (mate : Port C → Port C) (enter leave : C → Fin 6) (c d : C) : Prop :=
  mate (c, leave c) = (d, enter d)

/-- Each cell label determines one entrance and one exit. A paired face can have
only one mate, in either direction. -/
theorem unbranched (h : Function.Involutive mate) (enter leave : C → Fin 6) :
    Unbranched (Follows mate enter leave) :=
  ⟨fun _ _ _ ha hb => congrArg Prod.fst (Eq.trans (Eq.symm ha) hb),
    fun _ _ _ ha hb => congrArg Prod.fst (h.injective (Eq.trans ha (Eq.symm hb)))⟩

private theorem separate (o : Oriented θ enter leave) (c d : C) :
    (c, leave c) ≠ (d, enter d) := by
  rintro h
  obtain ⟨rfl, e⟩ := Prod.mk.inj h
  have hi := (o.1 c _).mpr e
  have ho := (o.2 c _).mpr rfl
  omega

/-- A segment lacks a predecessor exactly when its entrance is exposed. -/
theorem no_predecessor (g : Glued θ mate) (o : Oriented θ enter leave) (c : C) :
    (∀ d, ¬ Follows mate enter leave d c) ↔ mate (c, enter c) = (c, enter c) := by
  constructor
  · intro stop
    by_contra hp
    generalize eq : mate (c, enter c) = q
    obtain ⟨d, i⟩ := q
    have opp := g.opposite hp
    rw [eq] at opp
    have hi : charge θ (c, enter c) = -1 := (o.1 c _).mpr rfl
    rw [hi, neg_neg] at opp
    have e := (o.2 d i).mp opp
    subst i
    exact stop d (g.involutive.eq_iff.mpr eq.symm)
  · intro boundary d h
    exact separate o d c ((g.involutive.eq_iff.mp h).trans boundary)

/-- A segment lacks a successor exactly when its exit is exposed. -/
theorem no_successor (g : Glued θ mate) (o : Oriented θ enter leave) (c : C) :
    (∀ d, ¬ Follows mate enter leave c d) ↔ mate (c, leave c) = (c, leave c) := by
  constructor
  · intro stop
    by_contra hp
    generalize eq : mate (c, leave c) = q
    obtain ⟨d, i⟩ := q
    have opp := g.opposite hp
    rw [eq] at opp
    have ho : charge θ (c, leave c) = 1 := (o.2 c _).mpr rfl
    rw [ho] at opp
    have e := (o.1 d i).mp opp
    subst i
    exact stop d eq
  · intro boundary d h
    exact separate o c d (boundary.symm.trans h)

/-- The geometric form of the endpoint test. Both open ends are exposed. The two
copies of the closing face of a loop are paired. -/
theorem worldline_iff (g : Glued θ mate) (o : Oriented θ enter leave) :
    Worldline (Follows mate enter leave) l ↔
    ∃ h : l ≠ [], l.Nodup ∧ l.IsChain (Follows mate enter leave) ∧
      (Follows mate enter leave (l.getLast h) (l.head h) ∨
        (mate (l.head h, enter (l.head h)) = (l.head h, enter (l.head h)) ∧
         mate (l.getLast h, leave (l.getLast h)) = (l.getLast h, leave (l.getLast h)))) := by
  simp only [Worldline, no_predecessor g o, no_successor g o]

/-- On a finite grid of retained cells with exactly two crossings each, the
phase samples determine the orientation and the paths and loops partition the cells.
Use the face pairing of the retained region, fixing faces on the edge of a mask. -/
theorem decomposition [Fintype C] (g : Glued θ mate)
    (two : ∀ c, #{i | outward (θ c) i ≠ 0} = 2) :
    ∃ enter leave, Oriented θ enter leave ∧
      Setoid.IsPartition (components (Follows mate enter leave)) := by
  have both := fun c => two_faces (g.regular c) (two c)
  choose enter he using fun c => (both c).1.exists
  choose leave hl using fun c => (both c).2.exists
  refine ⟨enter, leave, ⟨?_, ?_⟩, partition (unbranched g.involutive enter leave)⟩
  · intro c i
    exact ⟨fun hi => (both c).1.unique hi (he c), fun e => e.symm ▸ he c⟩
  · intro c i
    exact ⟨fun hi => (both c).2.unique hi (hl c), fun e => e.symm ▸ hl c⟩

/-- In a finite selection with two crossings in each retained cell, the paths
and loops partition the selection. An open end lies on its boundary, even when
the removed neighbour was on the other side of a periodic identification. -/
theorem region_decomposition [DecidableEq C] (g : Glued θ mate) (s : Finset C)
    (two : ∀ c ∈ s, #{i | outward (θ c) i ≠ 0} = 2) :
    ∃ enter leave : ↥s → Fin 6,
      Oriented (fun c : ↥s => θ c.val) enter leave ∧
      Setoid.IsPartition (components (Follows (restrictMate mate s) enter leave)) ∧
      ∀ c : ↥s,
        ((∀ d, ¬ Follows (restrictMate mate s) enter leave d c) ↔
          (c.val, enter c) ∈ boundary mate s) ∧
        ((∀ d, ¬ Follows (restrictMate mate s) enter leave c d) ↔
          (c.val, leave c) ∈ boundary mate s) := by
  have gr := g.restrict s
  obtain ⟨enter, leave, o, part⟩ := decomposition gr (fun c => two c.val c.property)
  refine ⟨enter, leave, o, part, fun c => ⟨?_, ?_⟩⟩
  · exact (no_predecessor gr o c).trans (restrictMate_fixed_iff (c, enter c))
  · exact (no_successor gr o c).trans (restrictMate_fixed_iff (c, leave c))

/-- Two successive samples of a stationary positive vortex join in time order.
The two unpaired time faces are the open ends. -/
theorem stationary_path :
    Oriented stationary (fun _ => 4) (fun _ => 5) ∧
    Worldline (Follows seam (fun _ => 4) (fun _ => 5)) [false, true] := by
  have o : Oriented stationary (fun _ => 4) (fun _ => 5) := by
    constructor <;> intro c i <;> rw [stationary_outward] <;> fin_cases i <;> norm_num
  refine ⟨o, (worldline_iff stationary_glued o).mpr ⟨by simp, by simp, ?_, Or.inr ?_⟩⟩
  · simp [Follows, seam]
  · decide

-- A periodic row of three cells. The phase varies in y and time only, so the
-- two x faces carry the crossings. The time faces remain exposed.
private def ringMate (p : Port (Fin 3)) : Port (Fin 3) :=
  if p.2 = 0 then (p.1 - 1, 1) else if p.2 = 1 then (p.1 + 1, 0) else p

private noncomputable def row (_ : Fin 3) : Fin 8 → ℝ :=
  ![0, 0, 1/4, 1/4, -1/4, -1/4, 1/2, 1/2]

/-- A periodic row can carry a closed loop winding once around space. Here
each entrance is on the negative x face and each exit on the positive one. -/
theorem periodic_loop :
    ∃ (θ : Fin 3 → Fin 8 → ℝ) (mate : Port (Fin 3) → Port (Fin 3)),
      Glued θ mate ∧ Oriented θ (fun _ => 0) (fun _ => 1) ∧
      Worldline (Follows mate (fun _ => 0) (fun _ => 1)) [0, 1, 2] ∧
      Follows mate (fun _ => 0) (fun _ => 1) 2 0 := by
  have out (c) : outward (row c) = ![-1, 1, 0, 0, 0, 0] := by
    funext i
    fin_cases i <;> norm_num [outward, row, face, winding, round_eq]
  refine ⟨row, ringMate, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro c i
    fin_cases i <;> norm_num [Regular, row, face, step, round_eq]
  · intro p
    rcases p with ⟨c, i⟩
    fin_cases c <;> fin_cases i <;> rfl
  · rintro ⟨c, i⟩ hi
    refine ⟨fun _ => 0, ?_⟩
    fin_cases i <;> simp [ringMate] at hi <;> funext j <;> fin_cases j <;>
      norm_num [samples, row, ringMate, face, reverseFace]
  · constructor <;> intro c i <;> rw [out] <;> fin_cases i <;> norm_num
  · refine ⟨by simp, by decide, ?_, Or.inl ?_⟩
    · rw [List.isChain_cons_cons, List.isChain_pair]
      unfold Follows
      decide
    · rfl
  · rfl

end PhyslibColdAtoms.Simulation.VortexPaths
