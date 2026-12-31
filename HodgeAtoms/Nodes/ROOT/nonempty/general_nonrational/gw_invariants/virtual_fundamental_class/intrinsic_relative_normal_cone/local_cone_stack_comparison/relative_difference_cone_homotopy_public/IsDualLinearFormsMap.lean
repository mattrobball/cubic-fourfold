module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Preadditive.FreydCategory.Homotopy
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic

public noncomputable section

open CategoryTheory Pseudofunctor Opposite AlgebraicGeometry MonoidalCategory
open scoped Pseudofunctor.StrongTrans AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u v

local notation "PB" T:arg => Scheme.Modules.pullback (Over.hom T)
local notation "Forms" M:arg O:arg =>
  Pseudofunctor.presheafHom (Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁) M O


/-- The dual of a module map on sheaf models of linear forms is given by
precomposition after pullback. -/
def IsDualLinearFormsMap {X : Scheme.{u}} {M N : X.Modules}
    {A B : Sheaf (Scheme.fppfTopology.over X) AddCommGrpCat.{u}} (f : M ⟶ N)
    (eA : A.obj ⋙ forget AddCommGrpCat ≅ Forms N (𝟙_ (Scheme.Modules X)))
    (eB : B.obj ⋙ forget AddCommGrpCat ≅ Forms M (𝟙_ (Scheme.Modules X)))
    (φ : A ⟶ B) : Prop :=
  ∀ (T : Over X) (a : A.obj.obj (op T)),
    eB.hom.app (op T) (φ.hom.app (op T) a) = (PB T).map f ≫ eA.hom.app (op T) a



end HodgeAtoms.Stack
