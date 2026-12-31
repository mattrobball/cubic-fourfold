module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroEtaleCoefficientMap
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroEtaleCoefficientMap

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open Opposite
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] _root_.Child1
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "SchemeDM" T:max =>
  algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

local notation "schemeMapToEtaleRingedTopos" i:max =>
  inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM _) (SchemeDM _)

set_option quotPrecheck false in
local notation "EtaleStructureMap" i:max => (schemeMapToEtaleRingedTopos i).structureMap

set_option quotPrecheck false in
local notation "EtaleRing" T:max =>
  ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)

/-- The defining equation of `squareZeroEtaleCoefficientMap` from the unique
existence theorem `squareZeroEtaleCoefficientMap_existsUnique`: the induced
degree-minus-one map makes the pulled-back source cotangent projection, followed
by the derived single-object pullback comparison, equal the ringed-topos
cotangent base-change map followed by the target projection. -/
theorem squareZeroEtaleCoefficientMap_eq
    {T T' U U' : Scheme.{u}}
    {i : T ⟶ T'} {j : U ⟶ U'}
    (hi : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening i)
    (hj : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening j)
    {a : U ⟶ T} {b : U' ⟶ T'} (w : a ≫ i = j ≫ b)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing T))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing U))] :
    let Ji := cotangentKernelInQuotientRing.{u + 1} (EtaleStructureMap i)
    let Jj := cotangentKernelInQuotientRing.{u + 1} (EtaleStructureMap j)
    let V := DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (EtaleRing U)) (-1)
    let sa := schemeMapToEtaleRingedTopos a
    let F := Sheaf.ringedToposTotalLeftPullback _ _ sa
    let Li := dmEtaleCotangentComplex (schemeStackMap i) (SchemeDM T) (SchemeDM T')
    let Lj := dmEtaleCotangentComplex (schemeStackMap j) (SchemeDM U) (SchemeDM U')
    let qi := (DerivedCategory.TStructure.t.truncGEπ (-1)).app Li ≫
      (cotangentSquareZeroQuotientTruncation (EtaleStructureMap i) (squareZeroEtaleQuotient i hi).1 (squareZeroEtaleQuotient i hi).2).hom ≫
      ((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by simp)).hom.app Ji
    let qj := (DerivedCategory.TStructure.t.truncGEπ (-1)).app Lj ≫
      (cotangentSquareZeroQuotientTruncation (EtaleStructureMap j) (squareZeroEtaleQuotient j hj).1 (squareZeroEtaleQuotient j hj).2).hom ≫
      ((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by simp)).hom.app Jj
    F.map qi ≫ ringedToposSinglePullbackComparison sa (-1) Ji ≫
      V.map (squareZeroEtaleCoefficientMap hi hj w) =
    ringedToposCotangentBaseChange (schemeMapToEtaleRingedTopos i)
      (schemeMapToEtaleRingedTopos j) (schemeMapToEtaleRingedTopos b)
      (schemeMapToEtaleRingedTopos a) (squareZeroSchemeEtaleSquare_exists w).choose ≫ qj :=
  (squareZeroEtaleCoefficientMap_existsUnique hi hj w).exists.choose_spec

end HodgeAtoms.Stack
