module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Compactness.LocallyCompact

public section

namespace HodgeAtoms

/-- Two disjoint compact subsets of a locally compact Hausdorff space can be separated
by two open sets covering the whole space: the closure of one avoids the first set and
the closure of the other avoids the second set. -/
@[blueprint "HodgeAtoms.seidelSeparatingCover"]
theorem seidelSeparatingCover {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] {K L : Set X} (hK : IsCompact K) (hL : IsCompact L)
    (hd : Disjoint K L) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ U ∪ V = Set.univ ∧
      Disjoint (closure U) K ∧ Disjoint (closure V) L := by
  have hLclosed : IsClosed L := hL.isClosed
  obtain ⟨A, hAopen, hKA, hAcl, _⟩ :=
    exists_open_between_and_isCompact_closure hK (isOpen_compl_iff.mpr hLclosed)
      hd.subset_compl_right
  have hLAcl : L ⊆ (closure A)ᶜ := Set.subset_compl_comm.mpr hAcl
  obtain ⟨B, hBopen, hLB, hBcl, _⟩ :=
    exists_open_between_and_isCompact_closure hL
      (isOpen_compl_iff.mpr isClosed_closure) hLAcl
  have hAB : closure A ∩ closure B = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨hxA, hxB⟩
    exact hBcl hxB hxA
  have hUcl : closure ((closure A)ᶜ) ⊆ Aᶜ :=
    closure_minimal (Set.compl_subset_compl.mpr subset_closure) (isClosed_compl_iff.mpr hAopen)
  have hVcl : closure ((closure B)ᶜ) ⊆ Bᶜ :=
    closure_minimal (Set.compl_subset_compl.mpr subset_closure) (isClosed_compl_iff.mpr hBopen)
  refine ⟨(closure A)ᶜ, (closure B)ᶜ, isOpen_compl_iff.mpr isClosed_closure,
    isOpen_compl_iff.mpr isClosed_closure, ?_, ?_, ?_⟩
  · rw [← Set.compl_inter, hAB, Set.compl_empty]
  · exact Set.disjoint_of_subset_left hUcl (Set.disjoint_left.mpr fun x hxA hxK => hxA (hKA hxK))
  · exact Set.disjoint_of_subset_left hVcl (Set.disjoint_left.mpr fun x hxB hxL => hxB (hLB hxL))

end HodgeAtoms
