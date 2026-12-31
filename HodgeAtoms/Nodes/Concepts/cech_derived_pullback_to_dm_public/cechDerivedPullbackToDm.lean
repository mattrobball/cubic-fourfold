module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.cech_derived_pullback_to_dm_public.presentationCechMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback_public.ringedToposTotalLeftPullback

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

universe u


attribute [local instance] cechSiteHasDerivedCategory


/-- Pull back from the total étale site of the target Čech diagram to the total étale
site of the source Čech diagram, then take the derived direct image to the small étale
site of the Deligne–Mumford source. -/
@[blueprint "cech_derived_pullback_to_dm"]
def cechDerivedPullbackToDm {X B : StackInGroupoids.{u}}
    {g : StackInGroupoids.Hom X B} (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B)
    (p : RelativeDmCotangentPresentation g)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))] :
    DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf
      (SimplicialSpaceEtaleSite.structureSheaf (representedSmoothCech B hB p.base)))) ⥤
    DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) :=
  let d := presentationCechMap hX hB p
  let ε := relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
    (stackIdentity_isRepresentable X) p.source hX
  letI := _root_.Child1 ε
  Sheaf.ringedToposTotalLeftPullback _ _
    (SimplicialSpaceEtaleSite.ringedToposMorphism d
      (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d)) ⋙
    unboundedTotalDirectImage ε

end HodgeAtoms.Stack
