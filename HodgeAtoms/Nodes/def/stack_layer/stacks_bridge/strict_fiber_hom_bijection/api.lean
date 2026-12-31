module
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.strict_fiber_hom_bijection
import all HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.strict_fiber_hom_bijection
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
namespace HodgeAtoms.Stack.StacksBridge
universe u
set_option backward.isDefEq.respectTransparency false in
/-- The inverse hom bijection is the identity-base total morphism with the inverse
pseudofunctor identity constraint. -/
theorem strictFiberHomEquiv_symm_val
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (𝒳 : StackOver S)
    (V : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    (x y : 𝒳.X.toSchPseudofunctor.obj (.mk (op V.left.obj)))
    (hx : 𝒳.str x = V.hom.hom) (hy : 𝒳.str y = V.hom.hom) (g : x ⟶ y) :
    ((strictFiberHomEquiv B S hS 𝒳 V x y hx hy).symm g).val =
      (⟨𝟙 V, g ≫ (Cat.Hom.toNatIso
        (𝒳.X.toSchPseudofunctor.mapId (.mk (op V.left.obj)))).inv.app y⟩ :
        ToBigFppfHom ⟨⟨V,x⟩,hx⟩ ⟨⟨V,y⟩,hy⟩) := by
  rfl

end HodgeAtoms.Stack.StacksBridge
