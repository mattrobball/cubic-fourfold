module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.pointed_prestable_marking_is_effective_cartier
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_stable_helpers
import StacksFrontier.AlgebraicGeometry.CartierAffineLocal.Basic
import StacksFrontier.AlgebraicGeometry.AffineClosedUnion.Basic
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import StacksFrontier.AlgebraicGeometry.Morphisms.Closure.PseudoMorphism
import Mathlib.Topology.NoetherianSpace
import Mathlib.AlgebraicGeometry.Noetherian

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- Removing one marking point from a pointed prestable family over an algebraically closed
field leaves a connected, dense open subset: the total space is connected, the marking is a
smooth point lying on a unique irreducible component, and removing the point from that
component's neighbourhood keeps it irreducible. -/
theorem qrrPuncturedConnected {K : Type} [Field K] [IsAlgClosed K]
    {n : ℕ} (C : PointedPrestableFamily (Spec (.of K)) n) (i : Fin n) :
    IsPreconnected (Set.range (C.marking i))ᶜ ∧ closure (Set.range (C.marking i))ᶜ = Set.univ := by
  classical
  haveI : IsClosedImmersion (C.marking i) :=
    (C.marking i).isClosedImmersion_of_comp_eq_id (C.marking_comp_toBase i)
  have hcart := Stack.pointedPrestableMarking_isEffectiveCartier C i
  have hdense0 := Stacks.AlgebraicGeometry.dense_of_isSchemeTheoreticallyDense
    (C.marking i).ker.support.compl
    (Stacks.CartierAffineLocal.isSchemeTheoreticallyDense_supportCompl (C.marking i).ker hcart)
  have hsupp : ((C.marking i).ker.support : Set C.total) = Set.range (C.marking i) :=
    Stacks.AffineClosedUnion.support_ker_eq_range _
  have hcompl : (((C.marking i).ker.support.compl : C.total.Opens) : Set C.total)
      = (Set.range (C.marking i))ᶜ := by
    ext z
    simp [hsupp]
  have hdense : Dense (Set.range (C.marking i))ᶜ := by
    rw [← hcompl]; exact hdense0
  have hclos : closure (Set.range (C.marking i))ᶜ = Set.univ := hdense.closure_eq
  have hUopen : IsOpen (Set.range (C.marking i))ᶜ := by
    rw [← hcompl]; exact (C.marking i).ker.support.compl.isOpen
  obtain ⟨y0⟩ : Nonempty (Spec (.of K)) := inferInstance
  set x : C.total := C.marking i y0 with hxdef
  have hrange : Set.range (C.marking i) = {x} := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      rw [Set.mem_singleton_iff]
      congr 1
      exact Subsingleton.elim w y0
    · intro hz
      rw [Set.mem_singleton_iff] at hz
      exact ⟨y0, hxdef.symm.trans hz.symm⟩
  have hx_smooth : x ∈ C.toBase.smoothLocus :=
    C.range_marking_subset_smoothLocus i ⟨y0, rfl⟩
  set Z0 : Set C.total := irreducibleComponent x with hZ0def
  have hZ0mem : Z0 ∈ irreducibleComponents C.total :=
    irreducibleComponent_mem_irreducibleComponents x
  have hZ0irr : IsIrreducible Z0 := isIrreducible_irreducibleComponent
  have hxZ0 : x ∈ Z0 := mem_irreducibleComponent
  set O : Set (Set C.total) := {Z | Z ∈ irreducibleComponents C.total ∧ Z ≠ Z0} with hOdef
  haveI : AlgebraicGeometry.IsLocallyNoetherian C.total :=
    AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian C.toBase
  haveI : AlgebraicGeometry.IsNoetherian C.total := ⟨⟩
  have hOfin : O.Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.subset (fun Z hZ => hZ.1)
  have hOclosed : IsClosed (⋃ Z ∈ O, Z) :=
    hOfin.isClosed_biUnion (fun Z hZ => isClosed_of_mem_irreducibleComponents Z hZ.1)
  set W : Set C.total := (⋃ Z ∈ O, Z)ᶜ with hWdef
  have hWopen : IsOpen W := hOclosed.isOpen_compl
  have hxW : x ∈ W := by
    intro hxU
    obtain ⟨Z, hZO, hxZ⟩ := Set.mem_iUnion₂.mp hxU
    exact hZO.2 (Stack.eq_of_mem_smoothLocus_irreducibleComponents C.toBase
      hx_smooth hZO.1 hZ0mem hxZ hxZ0)
  have hWZ0 : W ⊆ Z0 := by
    intro y hy
    have hyu : y ∈ ⋃₀ irreducibleComponents C.total := by
      rw [sUnion_irreducibleComponents]; exact Set.mem_univ y
    obtain ⟨Z, hZ, hyZ⟩ := Set.mem_sUnion.mp hyu
    by_cases hZZ : Z = Z0
    · rwa [hZZ] at hyZ
    · have hZO : Z ∈ O := by rw [hOdef]; exact ⟨hZ, hZZ⟩
      exact absurd (Set.mem_biUnion hZO hyZ) hy
  set S : Set C.total := (Set.range (C.marking i))ᶜ ∩ W with hSdef
  have hSopen : IsOpen S := hUopen.inter hWopen
  have hSZ0 : S ⊆ Z0 := Set.inter_subset_right.trans hWZ0
  have hSne : S.Nonempty := by
    obtain ⟨z, hzW, hzU⟩ := (mem_closure_iff.mp (hdense x)) W hWopen hxW
    exact ⟨z, hzU, hzW⟩
  have hSirr : IsIrreducible S := by
    refine ⟨hSne, fun a b ha hb hna hnb => ?_⟩
    have hnaZ : (Z0 ∩ (a ∩ S)).Nonempty := by
      obtain ⟨z, hzS, hza⟩ := hna
      exact ⟨z, hSZ0 hzS, hza, hzS⟩
    have hnbZ : (Z0 ∩ (b ∩ S)).Nonempty := by
      obtain ⟨z, hzS, hzb⟩ := hnb
      exact ⟨z, hSZ0 hzS, hzb, hzS⟩
    obtain ⟨z, -, hzaS, hzbS⟩ :=
      hZ0irr.isPreirreducible (a ∩ S) (b ∩ S) (ha.inter hSopen) (hb.inter hSopen) hnaZ hnbZ
    exact ⟨z, hzaS.2, hzaS.1, hzbS.1⟩
  have hSpre : _root_.IsPreconnected S := IsPreirreducible.isPreconnected hSirr.2
  haveI : ConnectedSpace C.total :=
    AlgebraicGeometry.GeometricallyConnected.connectedSpace C.toBase
      (AlgebraicGeometry.Scheme.Hom.isOpenMap C.toBase)
  refine ⟨?_, hclos⟩
  rw [isPreconnected_iff_subset_of_disjoint_closed]
  intro u v hu hv hcover hdisj
  by_cases hu' : (Set.range (C.marking i))ᶜ ⊆ u
  · exact Or.inl hu'
  by_cases hv' : (Set.range (C.marking i))ᶜ ⊆ v
  · exact Or.inr hv'
  exfalso
  obtain ⟨a, haU, hau⟩ : ∃ a ∈ (Set.range (C.marking i))ᶜ, a ∉ u :=
    Set.not_subset.mp hu'
  obtain ⟨b, hbU, hbv⟩ : ∃ b ∈ (Set.range (C.marking i))ᶜ, b ∉ v :=
    Set.not_subset.mp hv'
  have hav : a ∈ v := (hcover haU).resolve_left hau
  have hbu : b ∈ u := (hcover hbU).resolve_right hbv
  have hAne : (closure ((Set.range (C.marking i))ᶜ ∩ u)).Nonempty :=
    ⟨b, subset_closure ⟨hbU, hbu⟩⟩
  have hBne : (closure ((Set.range (C.marking i))ᶜ ∩ v)).Nonempty :=
    ⟨a, subset_closure ⟨haU, hav⟩⟩
  have hUV : u ∪ v = Set.univ := by
    have hsub2 : closure (Set.range (C.marking i))ᶜ ⊆ u ∪ v :=
      closure_minimal hcover (hu.union hv)
    rw [hclos] at hsub2
    exact Set.eq_univ_of_forall (fun z => hsub2 (Set.mem_univ z))
  have hcov : closure ((Set.range (C.marking i))ᶜ ∩ u)
      ∪ closure ((Set.range (C.marking i))ᶜ ∩ v) = Set.univ := by
    rw [← closure_union, ← Set.inter_union_distrib_left, hUV, Set.inter_univ]
    exact hclos
  have hmeet : (closure ((Set.range (C.marking i))ᶜ ∩ u)
      ∩ closure ((Set.range (C.marking i))ᶜ ∩ v)).Nonempty := by
    by_contra hne
    have hdisj2 : (Set.univ : Set C.total)
        ∩ (closure ((Set.range (C.marking i))ᶜ ∩ u)
          ∩ closure ((Set.range (C.marking i))ᶜ ∩ v)) = ∅ := by
      rw [Set.univ_inter]
      exact Set.not_nonempty_iff_eq_empty.mp hne
    have hcover2 : (Set.univ : Set C.total)
        ⊆ closure ((Set.range (C.marking i))ᶜ ∩ u)
          ∪ closure ((Set.range (C.marking i))ᶜ ∩ v) := by
      rw [hcov]
    rcases (isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_univ
      _ _ isClosed_closure isClosed_closure hcover2 hdisj2) with h1 | h1
    · obtain ⟨z, hz⟩ := hBne
      exact hne ⟨z, h1 (Set.mem_univ z), hz⟩
    · obtain ⟨z, hz⟩ := hAne
      exact hne ⟨z, hz, h1 (Set.mem_univ z)⟩
  obtain ⟨y, hyu, hyv⟩ := hmeet
  have hyUu : y ∈ u := closure_minimal Set.inter_subset_right hu hyu
  have hyUv : y ∈ v := closure_minimal Set.inter_subset_right hv hyv
  have hyx : y = x := by
    by_contra hyne
    have hyU : y ∈ (Set.range (C.marking i))ᶜ := by
      rw [hrange]
      exact Set.mem_compl_singleton_iff.mpr hyne
    exact Set.eq_empty_iff_forall_notMem.mp hdisj y ⟨hyU, hyUu, hyUv⟩
  have hxA : x ∈ closure ((Set.range (C.marking i))ᶜ ∩ u) := hyx ▸ hyu
  have hxB : x ∈ closure ((Set.range (C.marking i))ᶜ ∩ v) := hyx ▸ hyv
  have hmeetu : (S ∩ u).Nonempty := by
    obtain ⟨z, hzW, hzU⟩ := (mem_closure_iff.mp hxA) W hWopen hxW
    exact ⟨z, ⟨hzU.1, hzW⟩, hzU.2⟩
  have hmeetv : (S ∩ v).Nonempty := by
    obtain ⟨z, hzW, hzU⟩ := (mem_closure_iff.mp hxB) W hWopen hxW
    exact ⟨z, ⟨hzU.1, hzW⟩, hzU.2⟩
  have hSdisj : S ∩ (u ∩ v) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨hzS, hzuv⟩ := hz
    obtain ⟨hzU, -⟩ := hzS
    exact Set.eq_empty_iff_forall_notMem.mp hdisj z ⟨hzU, hzuv⟩
  have hScov : S ⊆ u ∪ v := by
    intro z hz
    obtain ⟨hzU, -⟩ := hz
    exact hcover hzU
  rcases (isPreconnected_iff_subset_of_disjoint_closed.mp hSpre u v hu hv
    hScov hSdisj) with h1 | h1
  · obtain ⟨z, hzS, hzv⟩ := hmeetv
    have hzu := h1 hzS
    obtain ⟨hzU, -⟩ := hzS
    exact Set.eq_empty_iff_forall_notMem.mp hdisj z ⟨hzU, hzu, hzv⟩
  · obtain ⟨z, hzS, hzu⟩ := hmeetu
    have hzv := h1 hzS
    obtain ⟨hzU, -⟩ := hzS
    exact Set.eq_empty_iff_forall_notMem.mp hdisj z ⟨hzU, hzu, hzv⟩

end HodgeAtoms
