module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.special_point_count
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness.component_smooth_interior
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_stable_helpers
import Mathlib.Data.Set.Card

public section

universe u

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- On a genus-zero fibre the exceptional component has at most three special
points. At a node only the new marking is present. At a collision exactly one
old marking can lie over the point, and there is only one attachment. -/
theorem specialPointCount_le_three_of_attachments
    {K : Type u} [Field K] [IsAlgClosed K] {n : ℕ}
    (C' : PointedPrestableFamily (Spec (.of K)) (n + 1))
    (C : PointedPrestableFamily (Spec (.of K)) n)
    [PrestableFamily C'.toBase] [AlgebraicGeometry.IsNoetherian C'.total]
    (hX : Subsingleton (Scheme.Modules.Cohomology (SheafOfModules.unit C'.total.ringCatSheaf) 1))
    {E : Set C'.total} (hE : E ∈ irreducibleComponents C'.total) (p : C.total)
    (hm : ∀ i : Fin n, C'.marking i.succ (IsLocalRing.closedPoint K) ∈ E →
      C.marking i (IsLocalRing.closedPoint K) = p)
    (ha :
      let A := E ∩ ⋃ Z : {Z : Set C'.total //
        Z ∈ irreducibleComponents C'.total ∧ Z ≠ E}, Z.1
      (p ∉ C.toBase.smoothLocus ∧ A.ncard = 2) ∨
      (∃ i, C.marking i (IsLocalRing.closedPoint K) = p ∧ A.ncard = 1)) :
    specialPointCount C' hE.1.genericPoint ≤ 3 := by
  classical
  let k := IsLocalRing.closedPoint K
  let A := E ∩ ⋃ Z : {Z : Set C'.total //
      Z ∈ irreducibleComponents C'.total ∧ Z ≠ E}, Z.1
  have hinterior : interior E ⊆ C'.toBase.smoothLocus :=
    interior_subset_smoothLocus_of_mem_irreducibleComponents K C'.toBase hX hE
  have hnotatt_interior : ∀ {z : C'.total}, z ∈ E →
      z ∉ E ∩ ⋃ Z : {Z : Set C'.total //
        Z ∈ irreducibleComponents C'.total ∧ Z ≠ E}, Z.1 →
      z ∈ interior E := by
    intro z hzE hzatt
    haveI : Finite {Z : Set C'.total //
        Z ∈ irreducibleComponents C'.total ∧ Z ≠ E} := by
      have hfin : (irreducibleComponents C'.total).Finite :=
        TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
      have hfin' : {Z : Set C'.total |
          Z ∈ irreducibleComponents C'.total ∧ Z ≠ E}.Finite :=
        hfin.subset (fun Z hZ => hZ.1)
      letI := hfin'.fintype
      infer_instance
    have hclosed : IsClosed (⋃ Z : {Z : Set C'.total //
        Z ∈ irreducibleComponents C'.total ∧ Z ≠ E}, Z.1) :=
      isClosed_iUnion_of_finite (fun Z => isClosed_of_mem_irreducibleComponents Z.1 Z.2.1)
    have hUsub : (⋃ Z : {Z : Set C'.total //
        Z ∈ irreducibleComponents C'.total ∧ Z ≠ E}, Z.1)ᶜ ⊆ E := by
      intro w hw
      by_contra hwE
      have hcompmem : irreducibleComponent w ∈
          irreducibleComponents C'.total :=
        irreducibleComponent_mem_irreducibleComponents w
      have hne : irreducibleComponent w ≠ E :=
        fun h => hwE (h ▸ mem_irreducibleComponent (x := w))
      exact hw (Set.mem_iUnion.mpr
        ⟨⟨irreducibleComponent w, hcompmem, hne⟩, mem_irreducibleComponent (x := w)⟩)
    exact interior_maximal hUsub hclosed.isOpen_compl (by
      rw [Set.mem_compl_iff]
      intro hzU
      exact hzatt ⟨hzE, hzU⟩)
  let T := {y : C'.total | y ∈ E ∧ (y ∉ C'.toBase.smoothLocus ∨
    ∃ i : Fin (n + 1), y ∈ Set.range (C'.marking i))}
  have cover (x : C'.total) (hx : x ∈ T) :
      x = C'.marking 0 k ∨ x ∈ A ∨
      ∃ j : Fin n, x = C'.marking j.succ k ∧ C.marking j k = p := by
    obtain ⟨hmem, hs | ⟨i, y, rfl⟩⟩ := hx
    · right; left
      exact Classical.byContradiction (fun hn => hs (hinterior (hnotatt_interior hmem hn)))
    · have hy : y = k := Subsingleton.elim _ _
      subst y
      cases i using Fin.cases with
      | zero => exact Or.inl rfl
      | succ j => exact Or.inr (Or.inr ⟨j, rfl, hm j hmem⟩)
  rw [specialPointCount_eq_ncard_of_component hX hE]
  change T.ncard ≤ 3
  rcases ha with ⟨hp, hc⟩ | ⟨i, hi, hc⟩
  · have hc' : A.ncard = 2 := hc
    have hsub : T ⊆ insert (C'.marking 0 k) A := by
      intro x hx
      rcases cover x hx with h | h | ⟨j, _, hj⟩
      · exact Or.inl h
      · exact Or.inr h
      · exact (hp (C.range_marking_subset_smoothLocus j ⟨k, hj⟩)).elim
    have hfin : A.Finite := Set.finite_of_ncard_ne_zero (by rw [hc']; decide)
    exact (Set.ncard_le_ncard hsub (hfin.insert _)).trans
      ((Set.ncard_insert_le _ A).trans (by rw [hc']))
  · have hc' : A.ncard = 1 := hc
    have hsub : T ⊆ insert (C'.marking 0 k) (insert (C'.marking i.succ k) A) := by
      intro x hx
      rcases cover x hx with h | h | ⟨j, hj, he⟩
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · have hji : j = i := by
          by_contra h
          exact Set.disjoint_left.mp (C.pairwise_disjoint_range h)
            (show p ∈ Set.range (C.marking j) from ⟨k, he⟩) ⟨k, hi⟩
        subst j
        exact Or.inr (Or.inl hj)
    have hfin : A.Finite := Set.finite_of_ncard_ne_zero (by rw [hc']; decide)
    apply (Set.ncard_le_ncard hsub ((hfin.insert _).insert _)).trans
    apply (Set.ncard_insert_le _ _).trans
    have hstep : (insert (C'.marking i.succ k) A).ncard ≤ 2 :=
      (Set.ncard_insert_le _ A).trans (by rw [hc'])
    exact Nat.add_le_add_right hstep 1

end HodgeAtoms.Stack
