module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.descent_change_presentation
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.canonical_triangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.exact_truncation
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.change_target
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_public.pullbackStackOver
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pretriangulated CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
local notation "ModT(" Y ")" => SheafOfModules (ringCatSheaf (structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor Y)))

/-- Cancel identity pullback in the conormal comparison for the second arrow. -/
theorem coneSpecialization_identityProjection {U : StackInGroupoids.{0}} (hU : IsDeligneMumford U)
    {Y Z : DerivedCategory (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing U.toSchPseudofunctor)))}
    {J K N : ModT(U)}
    (cd : (DerivedCategory.TStructure.t.truncGE (-1)).obj Y ≅
      ((DerivedCategory.singleFunctor _ 0).obj J)⟦(1 : ℤ)⟧)
    (ci : (DerivedCategory.TStructure.t.truncGE (-1)).obj Z ≅
      ((DerivedCategory.singleFunctor _ 0).obj N)⟦(1 : ℤ)⟧)
    (β : Y ⟶ Z)
    (b : (modulePullback.{1} _ _ (inducedEtaleRingedToposMorphism (𝟙 U.toSchPseudofunctor) hU hU)).obj J ⟶ N)
    (q : J ⟶ K) (μ : K ⟶ N)
    (hb : ((dmDerivedPullbackIdentityIso U hU).hom.app Y ≫ β) ≫
      conormalTruncationMap ci = (dmStackDerivedPullback (𝟙 U.toSchPseudofunctor) hU hU).map (conormalTruncationMap cd) ≫
      ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism (𝟙 U.toSchPseudofunctor) hU hU) (-1) J ≫
      (DerivedCategory.singleFunctor _ (-1)).map b)
    (hq : q ≫ μ = (modulePullbackTwoIso.{1} (etaleRingedToposIdentityIso U hU) ≪≫
       modulePullbackIdIso (structureSheafCommRing U.toSchPseudofunctor)).inv.app J ≫ b) :
    β ≫ conormalTruncationMap ci =
      conormalTruncationMap cd ≫ (DerivedCategory.singleFunctor _ (-1)).map (q ≫ μ) := by
  let m := modulePullbackTwoIso.{1} (etaleRingedToposIdentityIso U hU) ≪≫
    modulePullbackIdIso (structureSheafCommRing U.toSchPseudofunctor)
  have hq' : m.hom.app J ≫ (q ≫ μ) = b := by
    rw [hq]
    exact Iso.hom_inv_id_app_assoc m J b
  apply (cancel_epi ((dmDerivedPullbackIdentityIso U hU).hom.app Y)).mp
  have nat := (dmDerivedPullbackIdentityIso U hU).hom.naturality (conormalTruncationMap cd)
  rw [Functor.id_map] at nat
  rw [← Category.assoc, hb, ← Category.assoc, ← nat, Category.assoc]
  apply congrArg (fun z => (dmStackDerivedPullback (𝟙 U.toSchPseudofunctor) hU hU).map
    (conormalTruncationMap cd) ≫ z)
  rw [dmDerivedPullbackIdentityIso_single hU (-1) J]
  let G := inducedEtaleRingedToposMorphism (𝟙 U.toSchPseudofunctor) hU hU
  let F := DerivedCategory.singleFunctor (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing U.toSchPseudofunctor))) (-1)
  exact (Category.assoc (ringedToposSinglePullbackComparison G (-1) J)
    (F.map (m.hom.app J)) (F.map (q ≫ μ)) |>.trans
      (congrArg (fun t => ringedToposSinglePullbackComparison G (-1) J ≫ t)
        ((F.map_comp _ _).symm.trans (congrArg F.map hq')))).symm

end HodgeAtoms
