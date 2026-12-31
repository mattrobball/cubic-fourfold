module

public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.beta_hom
import all HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.beta_hom

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.StacksBridge

universe u w

/-- Unfolding equation for `atlasBetaHom`: it is the composition comparison, the pullback
of `αhom`, and the inverse `ψ`-naturality component. -/
theorem atlasBetaHom_eq {S : Scheme.{u}} {𝒳 𝒴 : StackOver S}
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor)
    (ψ : (schemeStack A.U).toSchPseudofunctor.StrongTrans 𝒴.X.toSchPseudofunctor)
    {T V' W : Scheme.{u}} (e : V' ⟶ T)
    {y : 𝒴.X.toSchPseudofunctor.obj (.mk (op T))} {s : V' ⟶ A.U}
    (αhom : (𝒴.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj y ⟶
      (ψ.app (.mk (op V'))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (V' ⟶ A.U)) from ⟨⟨s⟩⟩))
    (f : W ⟶ V') :
    atlasBetaHom A ψ e αhom f =
      (𝒴.X.toSchPseudofunctor.mapComp' e.op.toLoc f.op.toLoc (f ≫ e).op.toLoc
          (by rfl)).hom.toNatTrans.app y ≫
        (𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map αhom ≫
        ((Cat.Hom.toNatIso (ψ.naturality f.op.toLoc)).app
          (show ULift.{u + 1} (Discrete (V' ⟶ A.U)) from ⟨⟨s⟩⟩)).inv := by
  rfl

end HodgeAtoms.Stack.StacksBridge
