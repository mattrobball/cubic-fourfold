module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iter
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_iter_iso_pullback

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- First Chern iterates commute with flat pullback along an isomorphism, for a named
pullback sheaf. -/
@[blueprint "first_chern_iter_iso_pullback_chow"]
theorem firstChernIter_iso_pullback_chow
    {K : Type u} [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y)
    (hfFlat : IsFlatMorphismDMStacks f.left)
    (hfDim : IsPureRelativeDimensionDMStacks f.left 0)
    (hfProper : IsProperMorphismDMStacks hX hY f)
    (hfIso : IsIso f.left)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    [instL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L]
    (Lp : SheafOfModules.{u + 1} (structureSheaf X.X.toSchPseudofunctor))
    [instLp : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor) Lp]
    (hLp : Lp = rationalSectionPullbackTarget
      (f.left : StackInGroupoids.Hom X.X Y.X) hX.1 hY.1 L)
    (m : ℤ) (e : ℕ) (γ : rationalChowGroup Y.X m) :
    cast (congrArg (rationalChowGroup X.X) (show m + ((0 : ℕ) : ℤ) - (e : ℤ) = m - (e : ℤ) by omega))
      ((firstChernChowOperationIter X hX Lp e (m + ((0 : ℕ) : ℤ)))
        ((rationalChowFlatPullback hX hY f hfFlat 0 hfDim m) γ)) =
    cast (congrArg (rationalChowGroup X.X) (show m - (e : ℤ) + ((0 : ℕ) : ℤ) = m - (e : ℤ) by simp))
      ((rationalChowFlatPullback hX hY f hfFlat 0 hfDim (m - (e : ℤ)))
        (firstChernChowOperationIter Y hY L e m γ)) := by
  subst hLp
  exact firstChernIter_iso_pullback hX hY f hfFlat hfDim hfProper hfIso L m e γ

end HodgeAtoms.Stack
