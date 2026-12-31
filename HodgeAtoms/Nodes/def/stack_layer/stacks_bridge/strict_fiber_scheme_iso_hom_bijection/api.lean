module
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.strict_fiber_scheme_iso_hom_bijection
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.strict_fiber_hom_bijection
import all HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.strict_fiber_scheme_iso_hom_bijection
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
namespace HodgeAtoms.Stack.StacksBridge
universe u
set_option backward.isDefEq.respectTransparency false in
/-- On objects already presented over the fixed site base, the canonical comparison
acts by the scheme-isomorphism pullback on the canonical fibre hom. -/
theorem strictFiberSchemeHomEquiv_apply_hom
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (𝒳 : StackOver S)
    (V : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (W : Scheme.{u}) (e : W ≅ V.left.obj)
    (x y : 𝒳.X.toSchPseudofunctor.obj (.mk (op V.left.obj)))
    (hx : 𝒳.str x = V.hom.hom) (hy : 𝒳.str y = V.hom.hom)
    (φ : Functor.Fiber.mk (toBigFppfProj_obj B S hS 𝒳 (⟨⟨V,x⟩,hx⟩ : ToBigFppfObj B S hS 𝒳)) ⟶
        Functor.Fiber.mk (toBigFppfProj_obj B S hS 𝒳 (⟨⟨V,y⟩,hy⟩ : ToBigFppfObj B S hS 𝒳))) :
    ((strictFiberSchemeHomEquiv B S hS 𝒳 V W e _ _) φ).hom =
      (𝒳.X.toSchPseudofunctor.map e.hom.op.toLoc).toFunctor.map
        (strictFiberHomEquiv B S hS 𝒳 V x y hx hy φ) := by
  rfl
end HodgeAtoms.Stack.StacksBridge
