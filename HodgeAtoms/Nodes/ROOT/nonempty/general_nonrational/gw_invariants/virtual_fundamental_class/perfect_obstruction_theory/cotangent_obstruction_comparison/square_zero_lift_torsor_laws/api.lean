module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_and_extensions
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_and_extensions

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open Opposite
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

attribute [local instance] HasDerivedCategory.standard

local notation "Thickening" =>
  HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening

/-- The vanishing detection in the packaged square-zero obstruction data. -/
theorem squareZeroObstructionAndExtensions_vanishing_iff
    {X S : StackInGroupoids.{u}} (hX : IsAlgebraicStack X) (hS : IsAlgebraicStack S)
    {T T' : Scheme.{u}} [IsAffine T] (i : T ⟶ T')
    (hi : Thickening i)
    (p : StackInGroupoids.Hom X S) (hp : HasSeparatedUnramifiedDiagonal p)
    (g : (schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (h' : (schemeStack T').toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (γ : g ≫ p ≅ schemeStackMap i ≫ h')
    (A : RelativeDmCotangentPresentation (X := X) (S := S) p)
    (C : RelativeDmCotangentPresentation (X := twoFibreProductStack p h') (S := schemeStack T')
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h'))
    (B : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T')
      (schemeStackMap i))
    (AΔ : RelativeDmCotangentPresentation (X := twoFibreProductStack p h')
      (S := twoFibreProductStack (X := twoFibreProductStack p h') (Y := schemeStack T')
        (Z := twoFibreProductStack p h')
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h')
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h'))
      (relativeStackDiagonal.{u, u + 1} (C := Scheme.{u})
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h')))
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf
      (structureSheafCommRing (twoFibreProductStack p h').toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf
      (structureSheafCommRing (schemeStack T).toSchPseudofunctor)))] :
    let P₀ := squareZeroObstructionAndExtensions hX hS i hi p hp g h' γ A C B AΔ
    P₀.2.2.1 = 0 ↔ Nonempty P₀.2.1 := by
  dsimp only [squareZeroObstructionAndExtensions]
  exact squareZeroBaseChangedObstruction_eq_zero_iff hX hS i hi p hp g h' γ B A C

/-- The canonical difference of two lifts in the packaged square-zero obstruction data
acts back to the first lift under the torsor action. -/
theorem squareZeroObstructionAndExtensions_difference_vadd
    {X S : StackInGroupoids.{u}} (hX : IsAlgebraicStack X) (hS : IsAlgebraicStack S)
    {T T' : Scheme.{u}} [IsAffine T] (i : T ⟶ T')
    (hi : Thickening i)
    (p : StackInGroupoids.Hom X S) (hp : HasSeparatedUnramifiedDiagonal p)
    (g : (schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (h' : (schemeStack T').toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (γ : g ≫ p ≅ schemeStackMap i ≫ h')
    (A : RelativeDmCotangentPresentation (X := X) (S := S) p)
    (C : RelativeDmCotangentPresentation (X := twoFibreProductStack p h') (S := schemeStack T')
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h'))
    (B : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T')
      (schemeStackMap i))
    (AΔ : RelativeDmCotangentPresentation (X := twoFibreProductStack p h')
      (S := twoFibreProductStack (X := twoFibreProductStack p h') (Y := schemeStack T')
        (Z := twoFibreProductStack p h')
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h')
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h'))
      (relativeStackDiagonal.{u, u + 1} (C := Scheme.{u})
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h')))
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf
      (structureSheafCommRing (twoFibreProductStack p h').toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf
      (structureSheafCommRing (schemeStack T).toSchPseudofunctor)))] :
    let P₀ := squareZeroObstructionAndExtensions hX hS i hi p hp g h' γ A C B AΔ
    ∀ (hne : Nonempty P₀.2.1) (x y : P₀.2.1),
      let action := (P₀.2.2.2.2.1 hne).toAddAction.toAddSemigroupAction.toVAdd
      action.vadd (P₀.2.2.2.1 x y) y = x := by
  intro P₀ hne x y
  let tors := P₀.2.2.2.2.1 hne
  exact tors.vsub_vadd' x y

end HodgeAtoms.Stack
