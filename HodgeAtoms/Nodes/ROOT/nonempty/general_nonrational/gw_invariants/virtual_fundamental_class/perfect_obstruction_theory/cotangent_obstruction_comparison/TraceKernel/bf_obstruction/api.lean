module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bf_square_zero_lift_naturality.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bfExtensionCriterionAffineLocalHomology.descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change.api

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
/-- The intrinsic BF obstruction is the descent of the test square followed by the conormal projection. -/
theorem traceKernel_bf_obstruction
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
    (C₀ : RelativeDmCotangentPresentation (X := schemeStack T) (S := S) (g ≫ p)) :
    let ι := inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM T') (SchemeDM T)
    let e := cotangentSquareZeroQuotientTruncation ι.structureMap
      (squareZeroEtaleQuotient i hi).1 (squareZeroEtaleQuotient i hi).2
    (bfSquareZeroPulledClasses hX hS i hi p hp g h' γ A C B AΔ
      (𝟙 (A.cotangentObject hX hS))).1 =
      (RelativeDmCotangentDescent (X' := schemeStack T) (S' := schemeStack T') hX (SchemeDM T) hS (SchemeDM T').isAlgebraicStack
        p (schemeStackMap i) g h' γ A B).val ≫
        (dmCotangentPresentationIso (X := schemeStack T) (S := schemeStack T') (SchemeDM T) (SchemeDM T') (schemeStackMap i) B).inv ≫
        conormalTruncationMap e := by
  intro ι e
  rw [bfSquareZeroPulledClasses_def, conormalTruncationMap_def]
  dsimp only
  rw [CategoryTheory.Functor.map_id, Category.id_comp]
  have H := squareZeroBaseChangedObstruction_eq_descent hX hS p hp A i hi g h' γ C C₀ B
  dsimp only [squareZeroObstructionAndExtensions]
  rw [← Category.assoc, H]
  simp only [Category.assoc]
  rfl

end HodgeAtoms.Stack
