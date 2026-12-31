module
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.strict_fiber_pullback_iso
import all HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.strict_fiber_pullback_iso
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
namespace HodgeAtoms.Stack.StacksBridge
universe u
set_option backward.isDefEq.respectTransparency false in
/-- The normalized lift comparison is given by its fibre component followed by the
pseudofunctor composition constraints and the commuting-square equality. -/
theorem strictFiberPullbackIso_hom_canonical
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (𝒳 : StackOver S)
    (U V : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (Z W : Scheme.{u})
    (eU : Z ≅ U.left.obj) (eV : W ≅ V.left.obj) (k : Z ⟶ W)
    (r : U ⟶ V) (hr : eU.hom ≫ r.left.hom = k ≫ eV.hom)
    (a : 𝒳.X.toSchPseudofunctor.obj (.mk (op V.left.obj)))
    (l : 𝒳.X.toSchPseudofunctor.obj (.mk (op U.left.obj)))
    (ha : 𝒳.str a = V.hom.hom) (hl : 𝒳.str l = U.hom.hom)
    (β : l ⟶ (𝒳.X.toSchPseudofunctor.map r.left.hom.op.toLoc).toFunctor.obj a)
    (hβ : (toBigFppfProj B S hS 𝒳).IsHomLift r
      (show (⟨⟨U,l⟩,hl⟩ : ToBigFppfObj B S hS 𝒳) ⟶ ⟨⟨V,a⟩,ha⟩ from ⟨r,β⟩)) :
    (strictFiberPullbackIso B S hS 𝒳 U V Z W eU eV k r hr
      (Functor.Fiber.mk (toBigFppfProj_obj B S hS 𝒳 ⟨⟨V,a⟩,ha⟩))
      (Functor.Fiber.mk (toBigFppfProj_obj B S hS 𝒳 ⟨⟨U,l⟩,hl⟩)) ⟨r,β⟩ hβ).hom =
      (𝒳.X.toSchPseudofunctor.map eU.hom.op.toLoc).toFunctor.map β ≫
      (Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp
        r.left.hom.op.toLoc eU.hom.op.toLoc)).inv.app a ≫
      eqToHom (congrArg (fun f : Z ⟶ V.left.obj =>
        (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj a) hr) ≫
      (Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp
        eV.hom.op.toLoc k.op.toLoc)).hom.app a := by
  rfl
end HodgeAtoms.Stack.StacksBridge
