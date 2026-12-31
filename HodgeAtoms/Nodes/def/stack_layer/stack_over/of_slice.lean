module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullObj_g
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.g_eq_of_hom
public import Mathlib.CategoryTheory.Groupoid.Discrete
import Mathlib.Topology.Sheaves.Presheaf
import TauCeti.AlgebraicGeometry.Stack.Basic
public import TauCeti.CategoryTheory.Sites.Descent.Discrete

/-! # A stack born over a scheme `S` as a stack over `S`

A pseudofunctor `F` on the slice `Sch/S` with groupoid fibres that is an fppf stack gives, through
its slice extension, a stack over `S` in the bundled sense: the stack is the slice extension of `F`
and the structure morphism to `h_S` sends an object `(g, x)` over `T` to `g : T ⟶ S`.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory

namespace HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension

universe v u

attribute [local instance] CategoryTheory.uliftCategory

/-- For any category `C`, an object `S` and a pseudofunctor `F` on `C/S` into `Cat.{v, v + 1}`, the
strong transformation from the slice extension of `F` to the discrete pseudofunctor of the
representable presheaf `Hom(-, S)`: over `T` it sends `(g, x)` to `g`. -/
def sliceToBase {C : Type u} [Category.{v} C] {S : C}
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{v, v + 1}) :
    (sliceExtension F).StrongTrans
      (Pseudofunctor.ofPresheaf.{max u (v + 1)} (yoneda.obj S)) where
  app T := Functor.toCatHom
    { obj := fun a =>
        (show ULift.{max u (v + 1)} (Discrete (T.as.unop ⟶ S)) from ⟨⟨(SliceExtension.g (show ((totalProj F).Fiber T.as.unop) from a))⟩⟩)
      map := fun {a b} φ => ⟨by
        change ((totalProj F).Fiber T.as.unop) at a b
        change a ⟶ b at φ
        exact SliceExtension.g_eq_of_hom φ⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  naturality {T U} f := Cat.Hom.isoMk (NatIso.ofComponents
    (fun a => eqToIso (by
      apply ULift.ext
      apply Discrete.ext
      exact SliceExtension.pullObj_g f.as.unop (show (totalProj F).Fiber T.as.unop from a)))
    (fun _ => Discrete.hom_eq))
  naturality_naturality _ := by
    ext x
    exact Discrete.hom_eq
  naturality_id _ := by
    ext x
    exact Discrete.hom_eq
  naturality_comp _ _ := by
    ext x
    exact Discrete.hom_eq


end HodgeAtoms.Stack
