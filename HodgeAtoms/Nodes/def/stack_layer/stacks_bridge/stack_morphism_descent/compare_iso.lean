module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.StacksBridge

universe u w


/-- The comparison isomorphism in `𝒳` between the images of two atlas lifts over a common
scheme `W`, built from the two lift isomorphisms `ε` and a given isomorphism `κ` of their
pullback targets. -/
@[blueprint "def.stack_layer.stacks_bridge.stack_morphism_descent.compare_iso"]
noncomputable def atlasCompareIso {S : Scheme.{u}} {𝒳 : StackOver S}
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
    (A.map.app (.mk (op W))).toFunctor.obj
        (((schemeStack A.U).toSchPseudofunctor.map f₁.op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (V₁ ⟶ A.U)) from ⟨⟨s₁⟩⟩)) ≅
      (A.map.app (.mk (op W))).toFunctor.obj
        (((schemeStack A.U).toSchPseudofunctor.map f₂.op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (V₂ ⟶ A.U)) from ⟨⟨s₂⟩⟩)) :=
  ((Cat.Hom.toNatIso (A.map.naturality f₁.op.toLoc)).app
    (show ULift.{u + 1} (Discrete (V₁ ⟶ A.U)) from ⟨⟨s₁⟩⟩)) ≪≫
  (𝒳.X.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.mapIso ε₁ ≪≫
  κ ≪≫
  (𝒳.X.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.mapIso ε₂.symm ≪≫
  ((Cat.Hom.toNatIso (A.map.naturality f₂.op.toLoc)).app
    (show ULift.{u + 1} (Discrete (V₂ ⟶ A.U)) from ⟨⟨s₂⟩⟩)).symm

end HodgeAtoms.Stack.StacksBridge
