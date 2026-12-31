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


/-- The pullback of the descent identification `αhom` along `f : W ⟶ V'`, transported to
the `ψ`-value at the pulled-back lift. -/
@[blueprint "def.stack_layer.stacks_bridge.stack_morphism_descent.beta_hom"]
noncomputable def atlasBetaHom {S : Scheme.{u}} {𝒳 𝒴 : StackOver S}
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor)
    (ψ : (schemeStack A.U).toSchPseudofunctor.StrongTrans 𝒴.X.toSchPseudofunctor)
    {T V' W : Scheme.{u}} (e : V' ⟶ T)
    {y : 𝒴.X.toSchPseudofunctor.obj (.mk (op T))} {s : V' ⟶ A.U}
    (αhom : (𝒴.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj y ⟶
      (ψ.app (.mk (op V'))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (V' ⟶ A.U)) from ⟨⟨s⟩⟩))
    (f : W ⟶ V') :
    (𝒴.X.toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj y ⟶
      (ψ.app (.mk (op W))).toFunctor.obj
        (((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (V' ⟶ A.U)) from ⟨⟨s⟩⟩)) :=
  (𝒴.X.toSchPseudofunctor.mapComp' e.op.toLoc f.op.toLoc (f ≫ e).op.toLoc
      (by rfl)).hom.toNatTrans.app y ≫
    (𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map αhom ≫
    ((Cat.Hom.toNatIso (ψ.naturality f.op.toLoc)).app
      (show ULift.{u + 1} (Discrete (V' ⟶ A.U)) from ⟨⟨s⟩⟩)).inv

end HodgeAtoms.Stack.StacksBridge
