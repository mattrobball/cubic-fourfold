module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
import Mathlib.CategoryTheory.Subfunctor.Image

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u

/-- Restriction of a morphism of presheaves over `S` to the big fppf site of `S`, constructed
via `CategoryTheory.Subfunctor.lift`. -/
@[blueprint "space_restriction_map"]
def spaceRestrictionMap {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F F' : SchemePresheaf.{u}} {q : F ⟶ yoneda.obj S} {q' : F' ⟶ yoneda.obj S}
    (f : F ⟶ F') (hf : f ≫ q' = q) :
    (spaceRestriction B S hS F q).toFunctor ⟶ (spaceRestriction B S hS F' q').toFunctor :=
  Subfunctor.lift
    ((spaceRestriction B S hS F q).ι ≫ Functor.whiskerLeft (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).op f)
    (by
      rintro X _ ⟨x, rfl⟩
      rw [mem_spaceRestriction_iff]
      have hx := (mem_spaceRestriction_iff B S hS F q X x.1).1 x.2
      have hcomp := congrArg (fun φ => φ.app ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).op.obj X) x.1) hf
      simp only [NatTrans.comp_app, types_comp_apply] at hcomp
      exact hcomp.trans hx)

end HodgeAtoms.Stack.StacksBridge
