module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import TauCeti.CategoryTheory.Sites.Descent.Discrete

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


variable {C : Type u} [Category.{v} C] (F : Cᵒᵖ ⥤ Type w)





instance instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
    {T : C} (M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} F).obj (.mk (op T))) :
    Subsingleton (M ⟶ N) :=
  inferInstanceAs (Subsingleton ((show ULift.{w + 1} (Discrete (F.obj (op T))) from M).down ⟶
    (show ULift.{w + 1} (Discrete (F.obj (op T))) from N).down))


end HodgeAtoms.Stack
