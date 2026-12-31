module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bf_square_zero_lift_naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bf_square_zero_lift_naturality.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.bf_square_zero_lift_naturality_of_cotangent_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroEtaleHomRestriction.api
public meta import HodgeAtoms.Blueprint.Attr

public noncomputable section

namespace HodgeAtoms.Stack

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
/-- Pullback of the identity BF difference to an affine chart followed by
the conormal coefficient map gives the difference of the restricted lifts. -/
theorem traceKernel_restricted_difference
    {X S : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    (p : StackInGroupoids.Hom X S) (hp : HasSeparatedUnramifiedDiagonal p)
    (A : RelativeDmCotangentPresentation p)
    [derivedX : HasDerivedCategory.{u + 1} (Modules X)]
    :
    let E := A.cotangentObject hX hS
    let φ := 𝟙 E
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
      let ρ := squareZeroLiftClassesPullback (X := X) (S := S)
        (i := i) (j := j) (a := a) (b := b) w p g h' γ
      let F := inducedEtaleRingedToposMorphism (schemeStackMap a) (SchemeDM T) (SchemeDM U)
      let H := inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM T') (SchemeDM T)
      let J := cotangentKernelInQuotientRing.{u+1} H.structureMap
      ∀ x y, e.inv ≫ (Sheaf.ringedToposTotalLeftPullback _ _ F).map (opi.2 x y) ≫
        ringedToposSinglePullbackComparison F 0 J ≫
        (DerivedCategory.singleFunctor _ 0).map (squareZeroEtaleCoefficientMap hi hj w) =
          opj.2 (ρ x) (ρ y) := by
  intro E φ T T' U U' _ _ _ _ i j hi hj a b w g h' γ gu hu γu Ci Cj Bi Bj Ai Aj _ _ _ _
    opi opj e ρ F H J x y
  have hn := bfSquareZeroLiftNaturality_of_cotangentHom hX hS p hp A φ
  rw [bfSquareZeroLiftNaturality_def] at hn
  have hr := (hn T T' U U' i j hi hj a b w g h' γ Ci Cj Bi Bj Ai Aj).2 x y
  rw [squareZeroEtaleHomRestriction_eq] at hr
  exact hr

end HodgeAtoms.Stack
