module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre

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




/-- The morphism between objects of a fibre with the same underlying point. -/
def homOfEq {T : C} {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} F).obj (.mk (op T))}
    (h : pt F M = pt F N) : M ⟶ N :=
  CategoryTheory.Pseudofunctor.ofPresheaf.homMk h


/-- Every fibre of `ofPresheaf F` is a groupoid. -/
instance isGroupoid (T : C) :
    IsGroupoid ((CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} F).obj (.mk (op T))) where
  all_isIso φ := ⟨⟨homOfEq F (hom_eq F φ).symm, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

end HodgeAtoms.Stack
