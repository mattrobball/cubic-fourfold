module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono

/-! # The points of a stack over `S` which lie over a given `S`-scheme

For a stack `X` over a scheme `S`, the fibre of the slice pseudofunctor of `X` over `g : T ⟶ S`
is the full subcategory of `X(T)` of the points mapping to `g` in `h_S(T) = Hom(T, S)`. As the
fibres of `h_S` are discrete, this full subcategory is the whole fibre of `X ⟶ h_S` over `g`.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

universe u

/-- Let `X` be a stack over `S`. The property of a point `x` of `X` over an `S`-scheme
`g : T ⟶ S` that its image in `h_S(T)` is `g`. -/
@[blueprint "stack_over_slice_property"]
def StackOver.sliceProperty {S : Scheme.{u}} (X : StackOver S) :
    (X.X.toSchPseudofunctor.over S).ObjectProperty where
  prop U := fun x => (X.toBase.app ⟨op U.as.unop.left⟩).toFunctor.obj x = ⟨⟨U.as.unop.hom⟩⟩

/-- The defining equation of `StackOver.sliceProperty`. -/
theorem StackOver.sliceProperty_iff {S : Scheme.{u}} (X : StackOver S) (U : Over S)
    (x : X.X.toSchPseudofunctor.obj ⟨op U.left⟩) :
    X.sliceProperty.prop ⟨op U⟩ x ↔
      (X.toBase.app ⟨op U.left⟩).toFunctor.obj x = ⟨⟨U.hom⟩⟩ :=
  Iff.rfl

/-- The points lying over the structure morphism are stable under isomorphism. -/
instance {S : Scheme.{u}} (X : StackOver S) : X.sliceProperty.IsClosedUnderIsomorphisms where
  isClosedUnderIsomorphisms U :=
    { of_iso := fun e hx =>
        (eq_of_hom_schemeFibre
          ((X.toBase.app ⟨op U.as.unop.left⟩).toFunctor.map e.inv)).trans hx }

/-- The points lying over the structure morphism are stable under pullback. -/
instance {S : Scheme.{u}} (X : StackOver S) : X.sliceProperty.IsClosedUnderMapObj where
  map_obj {U V x} hx f := by
    have hnat := eq_of_hom_schemeFibre
      ((X.toBase.naturality f.as.unop.left.op.toLoc).hom.toNatTrans.app x)
    have hw : f.as.unop.left ≫ U.as.unop.hom = V.as.unop.hom := Over.w f.as.unop
    have hx' : (X.toBase.app ⟨op U.as.unop.left⟩).toFunctor.obj x = ⟨⟨U.as.unop.hom⟩⟩ := hx
    refine hnat.trans ((congrArg (((schemeStack S).toSchPseudofunctor.map
      f.as.unop.left.op.toLoc).toFunctor.obj) hx').trans ?_)
    exact congrArg (fun k => (⟨⟨k⟩⟩ :
      (schemeStack S).toSchPseudofunctor.obj ⟨op V.as.unop.left⟩)) hw

end HodgeAtoms.Stack
