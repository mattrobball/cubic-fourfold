module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.general_etale_ideal.naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.presentation_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.scheme_square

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
  inducedEtaleRingedToposMorphism (schemeStackMap i) (schemeStack_isDeligneMumford _)
    (schemeStack_isDeligneMumford _)
set_option quotPrecheck false in
local notation "Struct" T:max => structureSheafCommRing (schemeStack T).toSchPseudofunctor

open scoped Bicategory Pseudofunctor.StrongTrans

local notation "D(" X ")" => schemeStack_isDeligneMumford X

/-- Descent for a scheme square with the comparison used for conormal coefficients. -/
theorem scheme_square_cotangent_descent
    {T T' U U' : Scheme.{u}} {i : T ⟶ T'} {a : T ⟶ U} {b : T' ⟶ U'} {j : U ⟶ U'}
    (w : a ≫ j = i ≫ b)
    (A : RelativeDmCotangentPresentation (X := schemeStack U) (S := schemeStack U')
      (schemeStackMap j))
    (B : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T')
      (schemeStackMap i))
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(U)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(T)))] :
    let e := (schemeStackMap_comp_eq a j).symm.trans
      ((congrArg schemeStackMap w).trans (schemeStackMap_comp_eq i b))
    let F := dmStackDerivedPullback (schemeStackMap a) (D(U)) (D(T))
    let d := (RelativeDmCotangentDescent (D(U)) (D(T)) (D(U')).isAlgebraicStack
      (D(T')).isAlgebraicStack (schemeStackMap j) (schemeStackMap i)
      (schemeStackMap a) (schemeStackMap b) (eqToIso e) A B).val
    F.map (dmCotangentPresentationIso (D(U)) (D(U')) (schemeStackMap j) A).hom ≫ d ≫
      (dmCotangentPresentationIso (D(T)) (D(T')) (schemeStackMap i) B).inv =
    ringedToposCotangentBaseChange (Morph j) (Morph i) (Morph b) (Morph a)
      (squareZeroSchemeEtaleSquare_exists w).choose := by
  intro e F d
  rw [scheme_square_ringed_iso w]
  exact dmCotangentPresentationIso_descent (D(U)) (D(U')) (D(T)) (D(T'))
    (g := schemeStackMap a) (h := schemeStackMap b) (eqToIso e) A B

end HodgeAtoms.Stack
