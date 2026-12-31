module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroEtaleHomRestriction
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroEtaleHomRestriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open Opposite
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "EtaleRing" T:max =>
  ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)

set_option quotPrecheck false in
local notation "SchemeDM" T:max =>
  algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

local notation "schemeMapToEtaleRingedTopos" i:max =>
  inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM _) (SchemeDM _)

set_option quotPrecheck false in
local notation "EtaleStructureMap" i:max => (schemeMapToEtaleRingedTopos i).structureMap

/-- Unfolding equation for `squareZeroEtaleHomRestriction`: restriction is
precomposition with the inverse comparison, derived pullback, the
single-object pullback comparison and the coefficient map. -/
theorem squareZeroEtaleHomRestriction_eq
    {T T' U U' : Scheme.{u}}
    {i : T ⟶ T'} {j : U ⟶ U'}
    (hi : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening i)
    (hj : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening j)
    {a : U ⟶ T} {b : U' ⟶ T'} (w : a ≫ i = j ≫ b)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing T))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing U))]
    {K : DerivedCategory (SheafOfModules.{u + 1} (EtaleRing T))}
    {L : DerivedCategory (SheafOfModules.{u + 1} (EtaleRing U))}
    (e : (Sheaf.ringedToposTotalLeftPullback _ _ (schemeMapToEtaleRingedTopos a)).obj K ≅ L)
    (n : ℤ)
    (k : K ⟶ (DerivedCategory.singleFunctor _ n).obj
      (cotangentKernelInQuotientRing.{u + 1} (EtaleStructureMap i))) :
    squareZeroEtaleHomRestriction hi hj w e n k =
      e.inv ≫ (Sheaf.ringedToposTotalLeftPullback _ _ (schemeMapToEtaleRingedTopos a)).map k ≫
        ringedToposSinglePullbackComparison (schemeMapToEtaleRingedTopos a) n
          (cotangentKernelInQuotientRing.{u + 1} (EtaleStructureMap i)) ≫
        (DerivedCategory.singleFunctor _ n).map (squareZeroEtaleCoefficientMap hi hj w) := by
  rfl

end HodgeAtoms.Stack
