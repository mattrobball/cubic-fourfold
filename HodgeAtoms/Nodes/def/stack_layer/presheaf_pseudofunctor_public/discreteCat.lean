module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete

/-! # The discrete pseudofunctor of a presheaf of sets

For a presheaf of sets `F` on any category `C`, the pseudofunctor `T ↦ F(T)` into `Cat`, each set
`F(T)` viewed as a discrete category (objects lifted one universe up, as TauCeti's
`SchPseudofunctor` has them). On `C = Scheme.{u}` and `F : SchemePresheaf.{u}` it is a
`TauCeti.AlgebraicGeometry.SchPseudofunctor.{u}`.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe w l v u

attribute [local instance] CategoryTheory.uliftCategory

/-- `A ↦ ULift (Discrete A)`: a type as a discrete category, with objects in `Type (max w l)` and
morphisms in `Type w`. -/
def discreteCat : Type w ⥤ Cat.{w, max w l} where
  obj A := Cat.of (ULift.{l} (Discrete A))
  map f := Functor.toCatHom
    { obj := fun a => ⟨⟨f a.down.as⟩⟩
      map := fun {a b} h => ⟨congrArg f h.eq⟩ }
  map_id _ := rfl
  map_comp _ _ := rfl








end HodgeAtoms.Stack
