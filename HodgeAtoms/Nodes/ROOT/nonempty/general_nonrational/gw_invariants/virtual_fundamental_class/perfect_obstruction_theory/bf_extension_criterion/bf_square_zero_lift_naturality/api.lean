module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bf_square_zero_lift_naturality
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bf_square_zero_lift_naturality

public noncomputable section

namespace HodgeAtoms

open AlgebraicGeometry CategoryTheory HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option hygiene false in
set_option quotPrecheck false in
local notation "Modules" X:max =>
  SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing
    (StackInGroupoids.toSchPseudofunctor X)))

local notation "SchemeDM" T:max =>
  algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

local notation "Thickening" =>
  HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening

local notation "BaseChanged" p:max h:max => twoFibreProductStack p h

set_option hygiene false in
set_option quotPrecheck false in
local notation "Projection" p:max h:max T:max =>
  (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h :
    StackInGroupoids.Hom (BaseChanged p h) (schemeStack T))

set_option hygiene false in
set_option quotPrecheck false in
local notation "DiagonalBase" p:max h:max T:max =>
  twoFibreProductStack (X := BaseChanged p h) (Y := schemeStack T) (Z := BaseChanged p h)
    (Projection p h T) (Projection p h T)

set_option backward.isDefEq.respectTransparency false in
/-- Unfolding equation for `bfSquareZeroPulledClasses`. -/
theorem bfSquareZeroPulledClasses_def
    {X S : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    {T T' : Scheme.{u}} [IsAffine T] (i : T ⟶ T') (hi : Thickening i)
    (p : StackInGroupoids.Hom X S) (hp : HasSeparatedUnramifiedDiagonal p)
    (g : (schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (h' : (schemeStack T').toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (γ : g ≫ p ≅ schemeStackMap i ≫ h')
    (A : RelativeDmCotangentPresentation p)
    (C : RelativeDmCotangentPresentation (X := BaseChanged p h') (S := schemeStack T')
      (Projection p h' T'))
    (B : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T')
      (schemeStackMap i))
    (AΔ : RelativeDmCotangentPresentation (X := BaseChanged p h') (S := DiagonalBase p h' T')
      (relativeStackDiagonal.{u, u + 1} (C := Scheme.{u}) (Projection p h' T')))
    [HasDerivedCategory.{u + 1} (Modules X)]
    [HasDerivedCategory.{u + 1} (Modules (BaseChanged p h'))]
    [HasDerivedCategory.{u + 1} (Modules (schemeStack T))]
    {E : DerivedCategory (Modules X)} (φ : E ⟶ A.cotangentObject hX hS) :
    bfSquareZeroPulledClasses hX hS i hi p hp g h' γ A C B AΔ φ =
      let P := squareZeroObstructionAndExtensions (X := X) (S := S)
        hX.isAlgebraicStack hS i hi p hp g h' γ A C B AΔ
      let F := dmStackDerivedPullback (X := X) (X' := schemeStack T) g hX (SchemeDM T)
      let e := (bfSquareZeroCotangentModel hX hS i p hp g h' γ A C).choose
      let f := F.map φ ≫ e.hom
      let ι := inducedEtaleRingedToposMorphism (X := schemeStack T') (X' := schemeStack T)
        (schemeStackMap i) (SchemeDM T') (SchemeDM T)
      let J := cotangentKernelInQuotientRing.{u + 1} ι.structureMap
      let shift := ((DerivedCategory.singleFunctors (Modules (schemeStack T))).shiftIso
        1 (-1) 0 (by simp)).hom.app J
      (f ≫ P.2.2.1 ≫ shift, fun x y : P.2.1 => f ≫ P.2.2.2.1 x y) := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Unfolding equation for `bfSquareZeroLiftNaturality`. -/
theorem bfSquareZeroLiftNaturality_def
    {X S : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    (p : StackInGroupoids.Hom X S) (hp : HasSeparatedUnramifiedDiagonal p)
    (A : RelativeDmCotangentPresentation p)
    [derivedX : HasDerivedCategory.{u + 1} (Modules X)]
    {E : DerivedCategory (Modules X)} (φ : E ⟶ A.cotangentObject hX hS) :
    bfSquareZeroLiftNaturality hX hS p hp A φ =
      ∀ (T T' U U' : Scheme.{u}) [affineT : IsAffine T] [IsAffine T'] [affineU : IsAffine U]
        [IsAffine U']
        (i : T ⟶ T') (j : U ⟶ U') (hi : Thickening i) (hj : Thickening j)
        (a : U ⟶ T) (b : U' ⟶ T') (w : a ≫ i = j ≫ b)
        (g : (schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
        (h' : (schemeStack T').toSchPseudofunctor ⟶ S.toSchPseudofunctor)
        (γ : g ≫ p ≅ schemeStackMap i ≫ h'),
      let gu : (schemeStack U).toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
        schemeStackMap a ≫ g
      let hu : (schemeStack U').toSchPseudofunctor ⟶ S.toSchPseudofunctor :=
        schemeStackMap b ≫ h'
      let γu : gu ≫ p ≅ schemeStackMap j ≫ hu :=
        squareZeroLiftingCellPullback (X := X) (S := S) (i := i) (j := j) (a := a) (b := b)
          w p g h' γ
      ∀ (Ci : RelativeDmCotangentPresentation (X := BaseChanged p h') (S := schemeStack T')
          (Projection p h' T'))
        (Cj : RelativeDmCotangentPresentation (X := BaseChanged p hu) (S := schemeStack U')
          (Projection p hu U'))
        (Bi : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T')
          (schemeStackMap i))
        (Bj : RelativeDmCotangentPresentation (X := schemeStack U) (S := schemeStack U')
          (schemeStackMap j))
        (Ai : RelativeDmCotangentPresentation (X := BaseChanged p h') (S := DiagonalBase p h' T')
          (relativeStackDiagonal.{u, u + 1} (C := Scheme.{u}) (Projection p h' T')))
        (Aj : RelativeDmCotangentPresentation (X := BaseChanged p hu) (S := DiagonalBase p hu U')
          (relativeStackDiagonal.{u, u + 1} (C := Scheme.{u}) (Projection p hu U')))
        [derivedYi : HasDerivedCategory.{u + 1} (Modules (BaseChanged p h'))]
        [derivedYj : HasDerivedCategory.{u + 1} (Modules (BaseChanged p hu))]
        [derivedT : HasDerivedCategory.{u + 1} (Modules (schemeStack T))]
        [derivedU : HasDerivedCategory.{u + 1} (Modules (schemeStack U))],
      let opi := @bfSquareZeroPulledClasses X S hX hS T T' affineT i hi p hp
        g h' γ A Ci Bi Ai derivedX derivedYi derivedT E φ
      let opj := @bfSquareZeroPulledClasses X S hX hS U U' affineU j hj p hp
        gu hu γu A Cj Bj Aj derivedX derivedYj derivedU E φ
      let e := (@dmDerivedPullbackCompIso X (schemeStack T) (schemeStack U)
        g (schemeStackMap a) hX (SchemeDM T) (SchemeDM U) derivedX derivedT derivedU).symm.app E
      let restrict := @squareZeroEtaleHomRestriction T T' U U' i j hi hj a b w
        derivedT derivedU _ _ e
      let ρ := squareZeroLiftClassesPullback (X := X) (S := S)
        (i := i) (j := j) (a := a) (b := b) w p g h' γ
      restrict (-1) opi.1 = opj.1 ∧
        ∀ x y, restrict 0 (opi.2 x y) = opj.2 (ρ x) (ρ y) := by
  rfl

end HodgeAtoms
