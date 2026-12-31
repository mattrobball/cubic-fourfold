module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.coincidence_triangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmCotangentPresentationIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.smoothEtaleCotangentComparisonAugmentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.smoothEtaleCotangentComparisonDifferentialsFiniteLocallyFree

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces DerivedCategory
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

local notation "Mod[" X "]" => DifferentialStackModules X
local notation "SDM" T:max => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

/-- The cotangent complex of a smooth morphism of schemes is a vector bundle in degree zero. -/
theorem exists_smoothCotangent {S Y : Scheme.{0}} (y : Y ⟶ S) [Smooth y]
    (hS : IsAlgebraicStack (schemeStack S)) :
    ∃ (A : RelativeDmCotangentPresentation (schemeStackMap y)) (Ω : Mod[schemeStack Y]),
      SheafOfModules.isFiniteLocallyFree (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)) Ω ∧
      Nonempty ((singleFunctor (DifferentialStackModules (schemeStack Y)) 0).obj Ω ≅
        A.cotangentObject (SDM Y) hS) := by
  obtain ⟨aS⟩ := hS.nonempty_smoothAtlas
  have hAug := smoothEtaleCotangentComparisonAugmentation y (SDM Y) (SDM S)
  have hFLF : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))
      (sheafDifferentialPair
        (inducedEtaleRingedToposMorphism (schemeStackMap y) (SDM S) (SDM Y)).structureMap).1 := by
    let : HasPullbacks (AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor) :=
      etaleSite_hasPullbacks (schemeStack Y).toSchPseudofunctor
    obtain ⟨qGen, hqLF, hqFin⟩ :=
      smoothEtaleCotangentComparisonDifferentialsFiniteLocallyFree y (SDM Y) (SDM S)
    have hqFinite : qGen.IsFiniteType := by
      constructor
      intro i
      let : Finite (qGen.generators i).I := hqFin i
      exact {}
    exact (SheafOfModules.isFiniteLocallyFree_iff_exists_isLocallyFreeData_isFiniteType
      (M := (sheafDifferentialPair
        (inducedEtaleRingedToposMorphism (schemeStackMap y) (SDM S) (SDM Y)).structureMap).1)).2
      ⟨qGen, hqLF, hqFinite⟩
  refine ⟨RelativeDmCotangentPresentation.ofSmoothAtlas (f := schemeStackMap y) (SDM Y) hS aS,
    (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism (schemeStackMap y) (SDM S) (SDM Y)).structureMap).1,
    hFLF, ⟨?_⟩⟩
  exact (DerivedCategory.singleFunctorIsoCompQ _ 0).app _ ≪≫ (@asIso _ _ _ _ _ hAug).symm ≪≫
    dmCotangentPresentationIso (SDM Y) (SDM S) (schemeStackMap y) _

end HodgeAtoms.Stack
