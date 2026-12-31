module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Subfunctor.Basic
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import StacksFrontier.AlgebraicGeometry.Topologies.Fppf

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u

/-- The restriction to the big fppf site of `S` of a presheaf `F` on all schemes over `S`
(through `q : F ⟶ h_S`): the subfunctor of `T ↦ F(T)` on `BigFppfOver B S hS` whose sections
over `T` are the `x ∈ F(T)` lying over the structure map `T ⟶ S`. -/
@[blueprint "def.stack_layer.stacks_bridge.space_restriction"]
def spaceRestriction (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : SchemePresheaf.{u}) (q : F ⟶ yoneda.obj S) :
    Subfunctor ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).op ⋙ F) where
  obj X := {x | q.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x =
    B.inclusion.map X.unop.hom}
  map {X Y} f x hx := by
    change q.app _ (F.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map f.unop).op x) = _
    rw [NatTrans.naturality_apply]
    change (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map f.unop ≫ q.app _ x = _
    refine (congrArg (fun y => (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map f.unop ≫ y) hx).trans ?_
    rw [← Over.w f.unop]
    rfl

/-- Membership in `spaceRestriction`: a section of `F` over `T` lies over the structure map
of `T`. -/
theorem mem_spaceRestriction_iff (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : SchemePresheaf.{u}) (q : F ⟶ yoneda.obj S) (X : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ)
    (x : F.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))) :
    x ∈ (spaceRestriction B S hS F q).obj X ↔
      q.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x = B.inclusion.map X.unop.hom :=
  Iff.rfl

end HodgeAtoms.Stack.StacksBridge
