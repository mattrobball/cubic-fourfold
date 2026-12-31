module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_forward.descended_degree_open_top
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.degree_one_line_incidence_stack_components_forward_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.curve_cycle_decomposition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes.at_arity.api
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_slice_pseudofunctor.api
public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms


set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Laur" => LaurentPolynomial ℂ

open CategoryTheory.Limits IsLocalRing Opposite
/-- Every stable marked map over the complex point has a represented numerical degree and an integral degree with descended degree open equal to the whole point. -/
theorem bigJFixed_point_degree (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (A : MarkedMapObject Y.over.hom (𝟙 S) n) (hs : A.of.obj.IsStableMap) :
    ∃ d : effectiveNumericalCurveClasses Y.over.hom,
      ∃ β ∈ representedStableMapHomologyClasses Y.over d,
        markedMapDescendedDegreeOpen Y.structureMap n (Over.mk (𝟙 S)) A β = ⊤ := by
  let P := Over.mk (𝟙 S)
  let : LocallyOfFiniteType P.hom := inferInstanceAs (LocallyOfFiniteType (𝟙 S))
  let : QuasiCompact P.hom := inferInstanceAs (QuasiCompact (𝟙 S))
  let deg := fun s : ComplexPoint P => markedMapFibreDegree Y.scheme Y.structureMap n
    (((markedMapSlicePseudofunctor Y.structureMap n).map s.op.toLoc).toFunctor.obj A)
  let β := deg (𝟙 P)
  have hdeg (s : ComplexPoint P) : deg s = β := by
    have e : s = 𝟙 P := Over.OverMorphism.ext (by
      have h := Over.w s
      change s.left ≫ 𝟙 S = 𝟙 S at h
      exact (Category.comp_id s.left).symm.trans h)
    exact congrArg deg e
  let d : effectiveNumericalCurveClasses Y.over.hom :=
    ⟨_,markedMapPointImageCycle_mem_effective Y.over.hom n A⟩
  refine ⟨d, β, ?_, descendedDegreeOpen_top_of_fibreDegree Y.structureMap n P A β hdeg⟩
  apply representedStableMapHomologyClassesAtArity_subset Y.over n d
  apply (mem_representedStableMapHomologyClassesAtArity Y.over n d β).mpr
  have hA : (stableMapObjectProperty Y.over.hom n).prop ⟨op P⟩ A :=
    stableMapObjectProperty_prop_iff.mpr hs
  refine ⟨⟨⟨A,hA⟩, ?_⟩,rfl⟩
  exact Set.eq_univ_of_forall fun x => markedMapDegreeLocus_mem_of_fibreDegree
    Y.scheme Y.structureMap n P A β x (fun s _ => hdeg s) x mem_connectedComponent

end HodgeAtoms
