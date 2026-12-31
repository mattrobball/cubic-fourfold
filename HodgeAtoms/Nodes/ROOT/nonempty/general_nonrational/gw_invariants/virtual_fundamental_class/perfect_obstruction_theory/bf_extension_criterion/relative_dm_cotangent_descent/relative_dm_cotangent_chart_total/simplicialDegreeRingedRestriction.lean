module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.degreeInclusionCocontinuousAux
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh_children.stacks_08F4_ringed_site_equivalence

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialCotangentChartRestrictionIso

public noncomputable section

namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open SimplicialSpaceEtaleSite CategoryTheory.Limits
universe u

/-- The ringed-topos morphism induced by restriction to a fixed degree. -/
@[blueprint "simplicial_degree_ringed_restriction"]
def simplicialDegreeRingedRestriction (D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u})
    (n : SemiSimplexCategoryᵒᵖ) :
    RingedToposMorphism (SimplicialSpaceEtaleSite.structureSheaf D)
      (structureSheafCommRing (ofAlgSpace (D.obj n)).toSchPseudofunctor) :=
  let J := topology D
  let K := etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor
  let F := degreeInclusion D n
  let _instContinuous : F.IsContinuous K J :=
    ⟨fun H => (isSheaf_iff_isSheaf_of_type _ _).1 (degreeInclusion_isSheaf D n H)⟩
  let _instCocontinuous : F.IsCocontinuous K J := simplicial_degreeInclusion_isCocontinuous_aux D n
  let geo : GeometricMorphism J K :=
    { L := F.sheafPushforwardContinuous (Type (u + 1)) K J
      R := F.sheafPushforwardCocontinuous (Type (u + 1)) K J
      adj := F.sheafAdjunctionCocontinuous (Type (u + 1)) K J
      preservesFiniteLimits := inferInstance }
  let B := SimplicialSpaceEtaleSite.structureSheaf D
  let Bn := structureSheafCommRing (ofAlgSpace (D.obj n)).toSchPseudofunctor
  let β : Bn ≅ (F.sheafPushforwardContinuous CommRingCat.{u + 1} K J).obj B :=
    ObjectProperty.isoMk _ (simplicialDegreeStructureSheafIso (X := D) n)
  let α := ringedInverseImageIsoOfIso geo F B (Iso.refl _)
  ⟨geo, (α ≪≫ β.symm).hom⟩

end HodgeAtoms.Stack
