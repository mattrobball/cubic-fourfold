module

public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.compare_iso
import all HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.compare_iso

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.StacksBridge

universe u w

/-- Unfolding equation for `atlasCompareIso`: it is the atlas naturality component, the
pullback of `ε₁`, the middle isomorphism `κ`, the pullback of `ε₂.symm`, and the inverse
atlas naturality component. -/
theorem atlasCompareIso_eq {S : Scheme.{u}} {𝒳 : StackOver S}
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor)
    {T₁ T₂ V₁ V₂ W : Scheme.{u}} {e₁ : V₁ ⟶ T₁} {e₂ : V₂ ⟶ T₂}
    {x₁ : 𝒳.X.toSchPseudofunctor.obj (.mk (op T₁))}
    {x₂ : 𝒳.X.toSchPseudofunctor.obj (.mk (op T₂))}
    {s₁ : V₁ ⟶ A.U} {s₂ : V₂ ⟶ A.U}
    (ε₁ : (A.map.app (.mk (op V₁))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (V₁ ⟶ A.U)) from ⟨⟨s₁⟩⟩) ≅
      (𝒳.X.toSchPseudofunctor.map e₁.op.toLoc).toFunctor.obj x₁)
    (ε₂ : (A.map.app (.mk (op V₂))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (V₂ ⟶ A.U)) from ⟨⟨s₂⟩⟩) ≅
      (𝒳.X.toSchPseudofunctor.map e₂.op.toLoc).toFunctor.obj x₂)
    (f₁ : W ⟶ V₁) (f₂ : W ⟶ V₂)
    (κ : (𝒳.X.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.obj
        ((𝒳.X.toSchPseudofunctor.map e₁.op.toLoc).toFunctor.obj x₁) ≅
      (𝒳.X.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.obj
        ((𝒳.X.toSchPseudofunctor.map e₂.op.toLoc).toFunctor.obj x₂)) :
    atlasCompareIso A ε₁ ε₂ f₁ f₂ κ =
      ((Cat.Hom.toNatIso (A.map.naturality f₁.op.toLoc)).app
        (show ULift.{u + 1} (Discrete (V₁ ⟶ A.U)) from ⟨⟨s₁⟩⟩)) ≪≫
      (𝒳.X.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.mapIso ε₁ ≪≫
      κ ≪≫
      (𝒳.X.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.mapIso ε₂.symm ≪≫
      ((Cat.Hom.toNatIso (A.map.naturality f₂.op.toLoc)).app
        (show ULift.{u + 1} (Discrete (V₂ ⟶ A.U)) from ⟨⟨s₂⟩⟩)).symm := by
  rfl

end HodgeAtoms.Stack.StacksBridge
