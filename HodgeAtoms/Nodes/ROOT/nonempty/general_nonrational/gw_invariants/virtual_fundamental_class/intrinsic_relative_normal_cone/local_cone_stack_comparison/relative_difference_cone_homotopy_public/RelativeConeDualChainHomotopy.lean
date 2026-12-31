module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Preadditive.FreydCategory.Homotopy
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic

@[expose] public noncomputable section

open CategoryTheory Pseudofunctor Opposite AlgebraicGeometry MonoidalCategory
open scoped Pseudofunctor.StrongTrans AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u v




/-- A dual two-term homotopy whose diagonal also factors the difference on the right. -/
structure RelativeConeDualChainHomotopy {C : Type u} [Category.{v, u} C] [Preadditive C]
    {a b : Arrow C} (f g : a ⟶ b) extends Arrow.LeftHomotopy g f where
  right_comm : hom ≫ b.hom = g.right - f.right


end HodgeAtoms.Stack
