module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.CategoryTheory.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.Sites.Adjunction
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.Sites.CommRingCat
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z

/-- Pasting invertible 2-cells gives an invertible horizontal composite. -/
@[blueprint "HodgeAtoms.Stack.isIsoRightAdjointSquareHcomp"]
theorem isIsoRightAdjointSquareHcomp {𝓑 : Type*} [Bicategory 𝓑]
    {a b c d e f : 𝓑} {r₁ : b ⟶ a} {r₂ : e ⟶ d} {r₃ : c ⟶ b} {r₄ : f ⟶ e}
    {g : a ⟶ d} {h : b ⟶ e} {k : c ⟶ f}
    (α : r₁ ≫ g ⟶ h ≫ r₂) (β : r₃ ≫ h ⟶ k ≫ r₄) [IsIso α] [IsIso β] :
    IsIso (rightAdjointSquare.hcomp α β) := by
  unfold rightAdjointSquare.hcomp
  infer_instance



end HodgeAtoms.Stack
