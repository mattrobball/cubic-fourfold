module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.homdeg_base_loci_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.homdeg_base_loci_partition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.homdeg_base_loci_iso
import Mathlib.Topology.Connected.Clopen

public section
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicTopology.Singular
namespace HodgeAtoms
open Stack

/-- The homological degree of a marked family over a connected base is
determined by any nonempty base change, up to isomorphism. -/
theorem seidelDegreeConnectedPullback (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    {S T U : Over (Spec (.of ℂ))} [PreconnectedSpace S.left] [Nonempty T.left]
    (g : T ⟶ S) (a : T ⟶ U)
    (ξ : MarkedMapObject Y.structureMap S.hom n) (η : MarkedMapObject Y.structureMap U.hom n)
    (hη : (markedMapDegreeObjectProperty Y.structureMap n β).prop ⟨op U⟩ η)
    (he : Nonempty ((markedMapPull Y.structureMap n g).obj ξ ≅
      (markedMapPull Y.structureMap n a).obj η)) :
    (markedMapDegreeObjectProperty Y.structureMap n β).prop ⟨op S⟩ ξ := by
  let W := markedMapDescendedDegreeOpen Y.structureMap n S ξ β
  let V := markedMapDescendedDegreeOpen Y.structureMap n U η β
  have hv : V = ⊤ := hη
  have hp : g.left ⁻¹ᵁ W = a.left ⁻¹ᵁ V :=
    (((homdeg_base_loci_base_change Y n S ξ T g).1 β).1.symm.trans
      (homdeg_base_loci_iso Y.structureMap n T _ _ he β)).trans
        ((homdeg_base_loci_base_change Y n U η T a).1 β).1
  have hw : (W : Set S.left).Nonempty := by
    obtain ⟨x⟩ := (inferInstance : Nonempty T.left)
    refine ⟨g.left x,?_⟩
    change x ∈ g.left ⁻¹ᵁ W
    rw [hp,hv]
    trivial
  haveI : IsClosedImmersion W.ι := ((homdeg_base_loci_partition Y n S ξ).1 β).2.1
  have hc : IsClosed (W : Set S.left) := by
    rw [← W.range_ι]
    exact W.ι.isClosedEmbedding.isClosed_range
  have hcl : IsClopen (W : Set S.left) := ⟨hc,W.isOpen⟩
  change W = ⊤
  exact SetLike.coe_injective (hcl.eq_univ hw)

end HodgeAtoms
