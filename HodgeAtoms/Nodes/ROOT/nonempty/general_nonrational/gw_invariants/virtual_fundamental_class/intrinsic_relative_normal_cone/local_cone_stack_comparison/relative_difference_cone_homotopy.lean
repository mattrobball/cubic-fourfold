module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Preadditive.FreydCategory.Homotopy
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Sites.Abelian

public noncomputable section

open CategoryTheory Pseudofunctor Opposite AlgebraicGeometry MonoidalCategory
open scoped Pseudofunctor.StrongTrans AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u v

local notation "PB" T:arg => Scheme.Modules.pullback (Over.hom T)
local notation "Forms" M:arg O:arg =>
  Pseudofunctor.presheafHom (Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁) M O

/-- The chosen underlying-sheaf isomorphism preserves addition on sections. -/
def LinearFormsModelAdditive {X : Scheme.{u}} {M : X.Modules}
    {L : Sheaf (Scheme.fppfTopology.over X) AddCommGrpCat.{u}}
    (e : L.obj ⋙ forget AddCommGrpCat ≅ Forms M (𝟙_ (Scheme.Modules X))) : Prop :=
  ∀ (T : Over X) (x y : L.obj.obj (op T)),
    let value (z : L.obj.obj (op T)) :
        (PB T).obj M ⟶ (PB T).obj (𝟙_ (Scheme.Modules X)) := e.hom.app (op T) z
    value (x + y) = value x + value y




end HodgeAtoms.Stack
