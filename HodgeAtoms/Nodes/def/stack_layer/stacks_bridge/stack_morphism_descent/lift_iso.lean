module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.compare_iso

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.StacksBridge

universe u w


/-- The comparison isomorphism in `𝒳` between two pullbacks of an atlas lift of `x` to a
common scheme `W`, built from `ε` and the composition isomorphisms of `𝒳`. -/
@[blueprint "def.stack_layer.stacks_bridge.stack_morphism_descent.lift_iso"]
noncomputable def atlasLiftIso {S : Scheme.{u}} {𝒳 : StackOver S}
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor)
    {T V' W : Scheme.{u}} (e : V' ⟶ T)
    {x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))} {s : V' ⟶ A.U}
    (ε : (A.map.app (.mk (op V'))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (V' ⟶ A.U)) from ⟨⟨s⟩⟩) ≅
      (𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x)
    (f₁ f₂ : W ⟶ V') (h : f₁ ≫ e = f₂ ≫ e) :
    (A.map.app (.mk (op W))).toFunctor.obj
        (((schemeStack A.U).toSchPseudofunctor.map f₁.op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (V' ⟶ A.U)) from ⟨⟨s⟩⟩)) ≅
      (A.map.app (.mk (op W))).toFunctor.obj
        (((schemeStack A.U).toSchPseudofunctor.map f₂.op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (V' ⟶ A.U)) from ⟨⟨s⟩⟩)) :=
  atlasCompareIso A ε ε f₁ f₂
    (((Cat.Hom.toNatIso
      (𝒳.X.toSchPseudofunctor.mapComp e.op.toLoc f₁.op.toLoc)).app x).symm ≪≫
    eqToIso (congrArg (fun q : W ⟶ T =>
      (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) h) ≪≫
    ((Cat.Hom.toNatIso
      (𝒳.X.toSchPseudofunctor.mapComp e.op.toLoc f₂.op.toLoc)).app x))

end HodgeAtoms.Stack.StacksBridge
