module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued
import TauCeti.AlgebraicGeometry.Noetherian
import StacksFrontier.Topology.Dimension.DimensionLEOne
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportClopen
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.core_components
import StacksFrontier.Topology.Connected.ContractedLocus
import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
import Hironaka.Algebra.RegularSmooth.SmoothAt
public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- If the component of a closed locus through a marked point is
not a singleton, it contains the full irreducible component there
and in particular an open neighbourhood of the marking. -/
theorem bigJFixed_mark_component {K : Type} [Field K] {n : ℕ}
    (C : PointedPrestableFamily (Spec (.of K)) n) (a : Fin n)
    (Z : Set C.total) (hz : IsClosed Z) (y : Spec (.of K)) :
    let z := C.marking a y
    z ∈ Z → connectedComponentIn Z z ≠ {z} →
    ∃ E ∈ irreducibleComponents C.total, E ⊆ Z ∧ z ∈ interior E := by
  intro z hit ne
  have : IsNoetherian C.total := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType C.toBase
  have dim : topologicalKrullDim C.total ≤ 1 := by
    exact_mod_cast (TauCeti.AlgebraicGeometry.relativeDimensionLE_iff_of_field (d := 1)
      C.toBase).mp inferInstance
  let D := connectedComponentIn Z z
  have cc : IsClosed D := hz.connectedComponentIn
  have pc : _root_.IsPreconnected D := isPreconnected_connectedComponentIn
  have hd : z ∈ D := mem_connectedComponentIn hit
  have ex : ∃ B ∈ irreducibleComponents C.total, B ⊆ D := by
    by_contra! no
    have fin := Stacks.Topology.Dimension.finite_of_not_irreducibleComponent_subset dim cc no
    have sub := Stacks.IsPreconnected.subsingleton_of_subset_finite fin
      (fun _ h => Stacks.Topology.Dimension.isClosed_singleton_of_not_irreducibleComponent_subset
        dim cc no h) pc (Set.Subset.refl _)
    exact ne (Set.Subset.antisymm (fun _ h => sub h hd) (Set.singleton_subset_iff.mpr hd))
  obtain ⟨B,hB,b⟩ := ex
  obtain ⟨E,hE,ez,es⟩ := bigJFixed_core_components dim cc pc hB b z hd
  refine ⟨E,hE,es.trans (connectedComponentIn_subset _ _),?_⟩
  have smooth : z ∈ C.toBase.smoothLocus :=
    C.range_marking_subset_smoothLocus a ⟨y,rfl⟩
  obtain ⟨U,hu,hs⟩ := (Scheme.Hom.mem_smoothLocus_iff_exists_smooth _).mp smooth
  let x : U.toScheme := ⟨z,hu⟩
  let W := U.ι '' irreducibleComponent x
  have wo : IsOpen W := U.ι.isOpenMap _
    (Stacks.Chow.isClopen_irreducibleComponent_of_smooth (U.ι ≫ C.toBase) x).2
  have wz : z ∈ W := ⟨x,mem_irreducibleComponent,rfl⟩
  have wi : IsIrreducible W :=
    (isIrreducible_irreducibleComponent (x := x)).image U.ι U.ι.continuous.continuousOn
  have eq : E = closure W := hE.eq_of_subset wi.closure
    ((subset_closure_inter_of_isPreirreducible_of_isOpen hE.1.2 wo
      ⟨z,ez,wz⟩).trans (closure_mono Set.inter_subset_right))
  rw [eq]
  exact interior_maximal subset_closure wo wz
end HodgeAtoms
