module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_degree
import HodgeAtoms.Nodes.«def».stable_map_marking_relabeling.degree_invariant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.family_degree
public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
/-- The specified fibre degree holds on the entire connected chart, also
after reordering the marked sections. -/
theorem bigJFixed_reference_degree (Y : SmoothProjectiveComplexVariety)
    (U : Over S) [ConnectedSpace U.left] [LocallyOfFiniteType U.hom] [QuasiCompact U.hom]
    {n m : ℕ} (A : MarkedMapObject Y.over.hom U.hom n) (st : A.of.obj.IsStableMap)
    (r : ComplexPoint U) (σ : Fin m ≃ Fin n)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (h : markedMapDescendedDegreeOpen Y.structureMap n (Over.mk (𝟙 S))
      ((markedMapPull Y.over.hom _ r).obj A) β = ⊤) :
    markedMapDescendedDegreeOpen Y.structureMap m U
      ⟨⟨A.of.obj.reindex σ.toEmbedding,A.of.property⟩⟩ β = ⊤ := by
  have eq := Fin.equiv_iff_eq.mp ⟨σ⟩
  subst m
  let W := Over.mk (𝟙 S)
  have : LocallyOfFiniteType W.hom := inferInstanceAs (LocallyOfFiniteType (𝟙 S))
  have : QuasiCompact W.hom := inferInstanceAs (QuasiCompact (𝟙 S))
  obtain ⟨_,γ,_,top,fibre⟩ := bigJFixed_chart_degree Y U A st r
  have he : β = γ := (oneNode_fibreDegree_of_descendedDegreeOpen_top Y (T := W) _ β h (𝟙 W)).symm.trans
    (oneNode_fibreDegree_of_descendedDegreeOpen_top Y (T := W) _ γ (fibre r) (𝟙 W))
  subst β
  exact markedMapDescendedDegreeOpen_reindex_perm_eq_top Y.structureMap n U A σ γ top
end HodgeAtoms
