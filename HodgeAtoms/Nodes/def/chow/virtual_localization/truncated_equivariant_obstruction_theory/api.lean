module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.degree_zero_augmentation_steps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models.singlePullbackComparison_homology_isIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models.homologyMap_isIso_of_isLE_of_preservesIsLE
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- `dmCotangentToDifferentials` induces an isomorphism on degree-zero homology. -/
theorem isIso_homologyFunctor_zero_dmCotangentToDifferentials {S : Scheme.{u}} {X : StackOver S}
    (hX : IsDeligneMumford X.X) (A : RelativeDmCotangentPresentation X.toBase) :
    IsIso ((DerivedCategory.homologyFunctor _ 0).map (dmCotangentToDifferentials hX A)) := by
  unfold dmCotangentToDifferentials
  rw [Functor.map_comp]
  let r := inducedEtaleRingedToposMorphism X.toBase (schemeStack_isDeligneMumford S) hX
  haveI : IsIso ((DerivedCategory.homologyFunctor _ 0).map
      (DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_map_exists r.structureMap).choose)) :=
    cotangentDegreeZeroAugmentation_homology_iso r.structureMap
      (cotangentDegreeZeroAugmentation_map_exists r.structureMap).choose
      (cotangentDegreeZeroAugmentation_map_exists r.structureMap).choose_spec
  infer_instance

/-- `dmDegreeZeroPullback` induces an isomorphism on degree-zero homology. -/
theorem isIso_homologyFunctor_zero_dmDegreeZeroPullback {X F : StackInGroupoids.{u}}
    (i : StackInGroupoids.Hom F X) (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    (M : DifferentialStackModules X) :
    IsIso ((DerivedCategory.homologyFunctor _ 0).map (dmDegreeZeroPullback i hX hF M)) := by
  unfold dmDegreeZeroPullback
  with_unfolding_all
    exact singlePullbackComparison_homology_isIso (inducedEtaleRingedToposMorphism i hX hF) 0 M

/-- `dmStackDerivedPullback` preserves degree-zero homology isomorphisms between `D^{≤ 0}`
complexes. -/
theorem isIso_homologyFunctor_zero_dmStackDerivedPullback_map {X F : StackInGroupoids.{u}}
    (i : StackInGroupoids.Hom F X) (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    {L M : DerivedCategory (DifferentialStackModules X)}
    (hL : L.IsLE 0) (hM : M.IsLE 0) (q : L ⟶ M)
    (hq : IsIso ((DerivedCategory.homologyFunctor _ 0).map q)) :
    IsIso ((DerivedCategory.homologyFunctor _ 0).map
      ((dmStackDerivedPullback i hX hF).map q)) := by
  have hS := Sheaf.ringedToposTotalLeftPullback_structures
    (structureSheafCommRing X.toSchPseudofunctor)
    (structureSheafCommRing F.toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism i hX hF)
  obtain ⟨hShift, hTri⟩ := hS.1
  letI : (Sheaf.ringedToposTotalLeftPullback
      (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing F.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism i hX hF)).CommShift ℤ := hShift
  haveI : (Sheaf.ringedToposTotalLeftPullback
      (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing F.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism i hX hF)).IsTriangulated := hTri
  rw [dmStackDerivedPullback_eq]
  exact homologyMap_isIso_of_isLE_of_preservesIsLE
    (Sheaf.ringedToposTotalLeftPullback _ _ (inducedEtaleRingedToposMorphism i hX hF))
    (fun m K hK => hS.2.1 m K hK) L M 0 hL hM q hq

end HodgeAtoms
