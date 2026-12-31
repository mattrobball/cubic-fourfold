module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.smoothEtaleCotangentComparisonAugmentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.smoothEtaleCotangentComparisonDifferentialsFiniteLocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmCotangentPresentationIso
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map

public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)

/-- The relative differential module of a smooth morphism of schemes is finite locally free, and
the single complex on it is isomorphic to the cotangent object of any presentation of the
morphism, via the degree-zero augmentation. Hence a module whose single complex is isomorphic
to that cotangent object has its single complex isomorphic to the differential module. -/
theorem exists_dual_singleIso {Y S : Scheme.{0}} (y : Y ⟶ S) [Smooth y]
    (hY : IsDeligneMumford (schemeStack Y)) (hS : IsAlgebraicStack (schemeStack S))
    (AY : RelativeDmCotangentPresentation (schemeStackMap y))
    {Ωmod : DifferentialStackModules (schemeStack Y)}
    (φY : (DerivedCategory.singleFunctor (DifferentialStackModules (schemeStack Y)) 0).obj Ωmod ≅
      AY.cotangentObject hY hS) :
    Nonempty ((DerivedCategory.singleFunctor (DifferentialStackModules (schemeStack Y)) 0).obj Ωmod ≅
      (DerivedCategory.singleFunctor (DifferentialStackModules (schemeStack Y)) 0).obj
        (sheafDifferentialPair
          (inducedEtaleRingedToposMorphism (schemeStackMap y) (SDM S) (SDM Y)).structureMap).1) ∧
    SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[schemeStack Y]))
      (sheafDifferentialPair
        (inducedEtaleRingedToposMorphism (schemeStackMap y) (SDM S) (SDM Y)).structureMap).1 := by
  have hα : IsIso (DerivedCategory.Q.map
      (cotangentDegreeZeroAugmentation_existsUnique
        (inducedEtaleRingedToposMorphism (schemeStackMap y) (SDM S) (SDM Y)).structureMap).choose) :=
    smoothEtaleCotangentComparisonAugmentation y (SDM Y) (SDM S)
  haveI := hα
  set α := DerivedCategory.Q.map
    (cotangentDegreeZeroAugmentation_existsUnique
      (inducedEtaleRingedToposMorphism (schemeStackMap y) (SDM S) (SDM Y)).structureMap).choose with hαdef
  set iAY := dmCotangentPresentationIso hY (SDM S) (schemeStackMap y) AY with hiAYdef
  refine ⟨⟨φY ≪≫ ((asIso α).symm ≪≫ iAY).symm⟩, ?_⟩
  obtain ⟨q, hq, hfin⟩ :=
    smoothEtaleCotangentComparisonDifferentialsFiniteLocallyFree y (SDM Y) (SDM S)
  haveI := hq
  haveI : q.IsFiniteType := SheafOfModules.LocalGeneratorsData.IsFiniteType.mk.{1, 1, 1, 1} (fun i => ⟨hfin i⟩)
  exact ⟨q.isLocallyFree, q.isFinitePresentation⟩

end HodgeAtoms.Stack
