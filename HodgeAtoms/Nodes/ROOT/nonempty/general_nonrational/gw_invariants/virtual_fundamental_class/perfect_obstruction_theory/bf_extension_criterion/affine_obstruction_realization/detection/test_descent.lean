module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.general_etale_ideal.naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bfExtensionCriterionAffineLocalHomology.descent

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
local notation "Rep(" X ")" => StackInGroupoids.toSchPseudofunctor (schemeStack X)

/-- Normalize the identity test before taking the conormal projection. -/
theorem affine_test_obstruction_descent
    {U U' : Scheme.{u}} {j : U ⟶ U'} (hj : IsSquareZeroThickening j)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(U)))]
    [IsAffine U] {S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (q : Rep(U) ⟶ S.toSchPseudofunctor) (q' : Rep(U') ⟶ S.toSchPseudofunctor)
    (γ : q ≅ schemeStackMap j ≫ q')
    (A : RelativeDmCotangentPresentation (X := schemeStack U) (S := S) q)
    (C : RelativeDmCotangentPresentation (X := schemeStack U) (S := S) ((𝟙 (Rep(U))) ≫ q))
    (B : RelativeDmCotangentPresentation (X := schemeStack U) (S := schemeStack U')
      (schemeStackMap j))
    (e : A.cotangentObject (D(U)) hS ≅
      (squareZeroTestCotangentPullback (D(U)).isAlgebraicStack hS q (𝟙 (Rep(U))) A C).1)
    (he : e.hom ≫ (squareZeroTestCotangentPullback (D(U)).isAlgebraicStack hS q
        (𝟙 (Rep(U))) A C).2 =
      (dmDerivedPullbackIdentityIso (schemeStack U) (D(U))).inv.app
        (A.cotangentObject (D(U)) hS) ≫
      (RelativeDmCotangentDescent (D(U)) (D(U)) hS hS q ((𝟙 (Rep(U))) ≫ q)
        (𝟙 (Rep(U))) (𝟙 S.toSchPseudofunctor)
        (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) ((𝟙 (Rep(U))) ≫ q)).symm A C).val) :
    let δ := (RelativeDmCotangentDescent (D(U)) (D(U)) hS (D(U')).isAlgebraicStack q
      (schemeStackMap j) (𝟙 (Rep(U))) q'
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) q ≪≫ γ) A B).val
    let d := (dmDerivedPullbackIdentityIso (schemeStack U) (D(U))).inv.app
      (A.cotangentObject (D(U)) hS) ≫ δ ≫ (schemeCotangentPresentationIso j B).inv
    e.hom ≫ squareZeroObstructionClass (D(U)).isAlgebraicStack hS j hj q (𝟙 (Rep(U))) q'
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) q ≪≫ γ) A C B =
      d ≫ (DerivedCategory.TStructure.t.truncGEπ (-1)).app
        (dmEtaleCotangentComplex (schemeStackMap j) (D(U)) (D(U'))) ≫
      (cotangentSquareZeroQuotientTruncation (Morph j).structureMap
        (squareZeroEtaleQuotient j hj).1 (squareZeroEtaleQuotient j hj).2).hom := by
  intro δ d
  have h := squareZeroTestComparison_comp_eq j (D(U)) (D(U')) hS q q' γ A C B
  dsimp only at h
  rw [squareZeroObstructionClass_unfold, squareZeroCotangentComparison_snd_eq]
  dsimp only [d]
  let u := (dmDerivedPullbackIdentityIso (schemeStack U) (D(U))).inv.app
    (A.cotangentObject (D(U)) hS)
  erw [← Category.assoc e.hom, ← Category.assoc e.hom, he, Category.assoc u, h]
  erw [Category.assoc u, Category.assoc u, Category.assoc δ]

end HodgeAtoms.Stack
