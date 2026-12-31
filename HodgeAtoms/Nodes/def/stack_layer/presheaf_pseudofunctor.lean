module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt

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


lemma pt_map {T T' : C} (g : T' ⟶ T)
    (M : (CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} F).obj (.mk (op T))) :
    pt F (((CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} F).map g.op.toLoc).toFunctor.obj M) =
      F.map g.op (pt F M) :=
  rfl





end HodgeAtoms.Stack
