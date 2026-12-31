module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.general_etale_ideal.naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.ringed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.pushout_detection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.projection_iff

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».c.square_zero_thickening (IsSquareZeroThickening)

namespace HodgeAtoms.Stack

universe u

local notation "O(" X ")" => ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack X)))
local notation "I(" X ")" => schemeEtaleObj X (𝟙 X)
set_option quotPrecheck false in
local notation "Morph" i:max =>
  inducedEtaleRingedToposMorphism (schemeStackMap i) (algebraicSpace_isDeligneMumford (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj _))
    (algebraicSpace_isDeligneMumford (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj _))
set_option quotPrecheck false in
local notation "Struct" T:max => structureSheafCommRing (schemeStack T).toSchPseudofunctor

set_option backward.isDefEq.respectTransparency false in
/-- Compare a proposed class with the conormal projection after the pushout. -/
theorem pushout_conormal_projection_iff
    {T T' U U' : Scheme.{u}} {i : T ⟶ T'} {a : T ⟶ U} {b : T' ⟶ U'} {j : U ⟶ U'}
    [IsAffineHom a] (hi : IsSquareZeroThickening i) (hj : IsSquareZeroThickening j)
    (h : IsPushout i a b j)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(U)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(T)))]
    [IsAffine U] [IsAffine T]
    (L : DerivedCategory (SheafOfModules.{u + 1} (O(U)))) [L.IsLE 0]
    (d : L ⟶ dmEtaleCotangentComplex (schemeStackMap j)
      (schemeStack_isDeligneMumford U) (schemeStack_isDeligneMumford U'))
    (ξ : L ⟶ ((DerivedCategory.singleFunctor _ 0).obj (comparisonIdeal j))⟦(1 : ℤ)⟧) :
    let P := ringedToposTotalLeftPullback _ _ (Morph a)
    let k := squareZeroEtaleCoefficientMap hj hi h.w.symm
    let Li := dmEtaleCotangentComplex (schemeStackMap i)
      (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford T')
    let Lj := dmEtaleCotangentComplex (schemeStackMap j)
      (schemeStack_isDeligneMumford U) (schemeStack_isDeligneMumford U')
    let qi := (DerivedCategory.TStructure.t.truncGEπ (-1)).app Li ≫
      (cotangentSquareZeroQuotientTruncation (Morph i).structureMap
        (squareZeroEtaleQuotient i hi).1 (squareZeroEtaleQuotient i hi).2).hom
    let qj := (DerivedCategory.TStructure.t.truncGEπ (-1)).app Lj ≫
      (cotangentSquareZeroQuotientTruncation (Morph j).structureMap
        (squareZeroEtaleQuotient j hj).1 (squareZeroEtaleQuotient j hj).2).hom
    let si := ((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by simp)).hom.app
      (comparisonIdeal i)
    let sj := ((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by simp)).hom.app
      (comparisonIdeal j)
    let bc := ringedToposCotangentBaseChange (Morph j) (Morph i) (Morph b) (Morph a)
      (squareZeroSchemeEtaleSquare_exists h.w.symm).choose
    ξ = d ≫ qj ↔
      P.map (ξ ≫ sj) ≫ ringedToposSinglePullbackComparison (Morph a) (-1) (comparisonIdeal j) ≫
        (DerivedCategory.singleFunctor _ (-1)).map k =
      P.map d ≫ bc ≫ qi ≫ si := by
  exact evaluation_projection_iff (ringedToposTotalLeftPullback _ _ (Morph a)) d ξ
    ((DerivedCategory.TStructure.t.truncGEπ (-1)).app
      (dmEtaleCotangentComplex (schemeStackMap j) (schemeStack_isDeligneMumford U) (schemeStack_isDeligneMumford U')))
    (cotangentSquareZeroQuotientTruncation (Morph j).structureMap
      (squareZeroEtaleQuotient j hj).1 (squareZeroEtaleQuotient j hj).2).hom
    (((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by simp)).hom.app (comparisonIdeal j))
    (ringedToposCotangentBaseChange (Morph j) (Morph i) (Morph b) (Morph a)
      (squareZeroSchemeEtaleSquare_exists h.w.symm).choose)
    ((DerivedCategory.TStructure.t.truncGEπ (-1)).app
      (dmEtaleCotangentComplex (schemeStackMap i) (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford T')))
    (cotangentSquareZeroQuotientTruncation (Morph i).structureMap
      (squareZeroEtaleQuotient i hi).1 (squareZeroEtaleQuotient i hi).2).hom
    (((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by simp)).hom.app (comparisonIdeal i))
    (ringedToposSinglePullbackComparison (Morph a) (-1) (comparisonIdeal j) ≫
      (DerivedCategory.singleFunctor _ (-1)).map (squareZeroEtaleCoefficientMap hj hi h.w.symm))
    (pushout_coefficient_detection hi hj h L) (squareZeroEtaleCoefficientMap_eq hj hi h.w.symm)

end HodgeAtoms.Stack
