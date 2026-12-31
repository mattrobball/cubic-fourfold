module

public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.lift_iso
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.compare_iso
import all HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.lift_iso

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.StacksBridge

universe u w

/-- Unfolding equation for `atlasLiftIso`: it is `atlasCompareIso` applied twice to the
same lift isomorphism, with the middle isomorphism built from the composition
comparisons of `𝒳` and `eqToIso` of the equality of composites. -/
theorem atlasLiftIso_eq {S : Scheme.{u}} {𝒳 : StackOver S}
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor)
    {T V' W : Scheme.{u}} (e : V' ⟶ T)
    {x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))} {s : V' ⟶ A.U}
    (ε : (A.map.app (.mk (op V'))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (V' ⟶ A.U)) from ⟨⟨s⟩⟩) ≅
      (𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x)
    (f₁ f₂ : W ⟶ V') (h : f₁ ≫ e = f₂ ≫ e) :
    atlasLiftIso A e ε f₁ f₂ h =
      atlasCompareIso A ε ε f₁ f₂
        (((Cat.Hom.toNatIso
          (𝒳.X.toSchPseudofunctor.mapComp e.op.toLoc f₁.op.toLoc)).app x).symm ≪≫
        eqToIso (congrArg (fun q : W ⟶ T =>
          (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) h) ≪≫
        ((Cat.Hom.toNatIso
          (𝒳.X.toSchPseudofunctor.mapComp e.op.toLoc f₂.op.toLoc)).app x)) := by
  rfl

end HodgeAtoms.Stack.StacksBridge
