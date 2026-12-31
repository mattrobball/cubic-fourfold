module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialDegreeRingedRestriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.cotangent_etale_augmentation_square_chart_compat.cotangentMap_isIso_of_inverseImage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialDegreeRingedRestriction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.square_base_ring_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change.api

public noncomputable section
namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans
universe u

/-- Cotangent complexes restrict from the total site to a fixed degree. -/
@[blueprint "simplicial_degree_cotangent_restriction"]
theorem simplicialDegreeCotangentRestriction
    {U V : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (d : U ⟶ V)
    (n : SemiSimplexCategoryᵒᵖ)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf U)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf
      (structureSheafCommRing (ofAlgSpace (U.obj n)).toSchPseudofunctor)))] :
    let rdn := inducedEtaleRingedToposMorphism (ofPresheafHom (d.app n).hom)
      (algebraicSpace_isDeligneMumford (V.obj n))
      (algebraicSpace_isDeligneMumford (U.obj n))
    Nonempty ((ringedToposTotalLeftPullback _ _ (simplicialDegreeRingedRestriction U n)).obj
      (ringedToposCotangentComplex.{u + 1} (SimplicialSpaceEtaleSite.ringedToposMorphism d
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d))) ≅
      ringedToposCotangentComplex.{u + 1} rdn) := by
  let f := SimplicialSpaceEtaleSite.ringedToposMorphism d
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d)
  let f' := inducedEtaleRingedToposMorphism (ofPresheafHom (d.app n).hom)
    (algebraicSpace_isDeligneMumford (V.obj n))
    (algebraicSpace_isDeligneMumford (U.obj n))
  let p := simplicialDegreeRingedRestriction U n
  let q := simplicialDegreeRingedRestriction V n
  have hp := simplicialDegreeRingedRestriction_isRestriction U n
  have hq := simplicialDegreeRingedRestriction_isRestriction V n
  letI : IsIso p.structureMap := hp.structureMap_isIso
  letI : IsIso q.structureMap := hq.structureMap_isIso
  obtain ⟨e⟩ := simplicialDegreeProjectionCell d n p q hp hq
  let a := RingedToposMorphism.squareBaseRingMap f f' q p e
  have ha : IsIso a.1 := by
    rw [RingedToposMorphism.squareBaseRingMap_val]
    let A := SimplicialSpaceEtaleSite.structureSheaf V
    let i := (RingedToposMorphism.inverseImageCompositionComparison
      f.geometric p.geometric).app A
    let j := (RingedToposMorphism.inverseImageTwoMorphismComparison e.toGeometricIso).app A
    let k := (RingedToposMorphism.inverseImageCompositionComparison
      q.geometric f'.geometric).app A
    let l := (ringedInverseImage f'.geometric).mapIso (asIso q.structureMap)
    change IsIso (i.inv ≫ j.hom ≫ k.hom ≫ l.hom)
    exact (i.symm ≪≫ j ≪≫ k ≪≫ l).isIso_hom
  letI : IsIso a.1 := ha
  have hi : IsIso (ringedToposCotangentBaseChange f f' q p e) := by
    rw [ringedToposCotangentBaseChange_def]
    exact cotangentMap_isIso_of_inverseImage f.structureMap f'.structureMap p a.1 a.2
  exact ⟨asIso (ringedToposCotangentBaseChange f f' q p e)⟩

end HodgeAtoms.Stack
