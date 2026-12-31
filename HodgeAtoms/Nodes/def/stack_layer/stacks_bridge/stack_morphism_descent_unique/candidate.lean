module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.lift_iso
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.compare_iso

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.StacksBridge

universe u w

/-- The transport of an atlas component of an invertible modification `ηF` to a pullback
of an object of `𝒳` along a scheme morphism with an atlas lift: an isomorphism from the
pullback of `F x` to the value of `ψ` at the lift point. Step of
`def.stack_layer.stacks_bridge.stack_morphism_descent_unique`. -/
@[blueprint "def.stack_layer.stacks_bridge.stack_morphism_descent_unique.candidate"]
noncomputable def atlasBetaIso {S : Scheme.{u}} {𝒳 𝒴 : StackOver S}
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor)
    (ψ : (schemeStack A.U).toSchPseudofunctor.StrongTrans 𝒴.X.toSchPseudofunctor)
    (F : 𝒳.X.toSchPseudofunctor.StrongTrans 𝒴.X.toSchPseudofunctor)
    (ηF : Pseudofunctor.StrongTrans.Modification (A.map.vcomp F) ψ)
    (hηF : ∀ (T : Scheme.{u})
      (a : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))),
      IsIso ((ηF.app (.mk (op T))).toNatTrans.app a))
    {T V : Scheme.{u}} (e : V ⟶ T)
    {x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))}
    {a : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op V))}
    (ε : (A.map.app (.mk (op V))).toFunctor.obj a ≅
      (𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x) :
    (𝒴.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj
        ((F.app (.mk (op T))).toFunctor.obj x) ≅
      (ψ.app (.mk (op V))).toFunctor.obj a :=
  ((Cat.Hom.toNatIso (F.naturality e.op.toLoc)).app x).symm ≪≫
    (F.app (.mk (op V))).toFunctor.mapIso ε.symm ≪≫
    @asIso _ _ _ _ ((ηF.app (.mk (op V))).toNatTrans.app a) (hηF V a)

/-- Unfolding equation for `atlasBetaIso`: its underlying morphism is the inverse
naturality component, the image of `ε.inv`, and the component of `ηF`. Step of
`def.stack_layer.stacks_bridge.stack_morphism_descent_unique`. -/
@[blueprint "def.stack_layer.stacks_bridge.stack_morphism_descent_unique.candidate.atlasBetaIso_hom"]
theorem atlasBetaIso_hom {S : Scheme.{u}} {𝒳 𝒴 : StackOver S}
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor)
    (ψ : (schemeStack A.U).toSchPseudofunctor.StrongTrans 𝒴.X.toSchPseudofunctor)
    (F : 𝒳.X.toSchPseudofunctor.StrongTrans 𝒴.X.toSchPseudofunctor)
    (ηF : Pseudofunctor.StrongTrans.Modification (A.map.vcomp F) ψ)
    (hηF : ∀ (T : Scheme.{u})
      (a : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))),
      IsIso ((ηF.app (.mk (op T))).toNatTrans.app a))
    {T V : Scheme.{u}} (e : V ⟶ T)
    {x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))}
    {a : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op V))}
    (ε : (A.map.app (.mk (op V))).toFunctor.obj a ≅
      (𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x) :
    (atlasBetaIso A ψ F ηF hηF e ε).hom =
      ((Cat.Hom.toNatIso (F.naturality e.op.toLoc)).app x).inv ≫
        (F.app (.mk (op V))).toFunctor.map ε.inv ≫
        (ηF.app (.mk (op V))).toNatTrans.app a := by
  rfl

/-- The candidate isomorphism at an atlas lift: the transport of `ηp` followed by the
inverse transport of `ηq`, an isomorphism between the pullbacks of `p x` and `q x` to the
lift scheme. Step of `def.stack_layer.stacks_bridge.stack_morphism_descent_unique`. -/
@[blueprint "def.stack_layer.stacks_bridge.stack_morphism_descent_unique.candidate_iso"]
noncomputable def atlasCandidateIso {S : Scheme.{u}} {𝒳 𝒴 : StackOver S}
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor)
    (ψ : (schemeStack A.U).toSchPseudofunctor.StrongTrans 𝒴.X.toSchPseudofunctor)
    (F G : 𝒳.X.toSchPseudofunctor.StrongTrans 𝒴.X.toSchPseudofunctor)
    (ηF : Pseudofunctor.StrongTrans.Modification (A.map.vcomp F) ψ)
    (ηG : Pseudofunctor.StrongTrans.Modification (A.map.vcomp G) ψ)
    (hηF : ∀ (T : Scheme.{u})
      (a : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))),
      IsIso ((ηF.app (.mk (op T))).toNatTrans.app a))
    (hηG : ∀ (T : Scheme.{u})
      (a : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))),
      IsIso ((ηG.app (.mk (op T))).toNatTrans.app a))
    {T V : Scheme.{u}} (e : V ⟶ T)
    {x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))}
    {a : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op V))}
    (ε : (A.map.app (.mk (op V))).toFunctor.obj a ≅
      (𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x) :
    (𝒴.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj
        ((F.app (.mk (op T))).toFunctor.obj x) ≅
      (𝒴.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj
        ((G.app (.mk (op T))).toFunctor.obj x) :=
  atlasBetaIso A ψ F ηF hηF e ε ≪≫ (atlasBetaIso A ψ G ηG hηG e ε).symm

/-- Unfolding equation for `atlasCandidateIso`: its underlying morphism is the transport
of `ηF` followed by the inverse transport of `ηG`. Step of
`def.stack_layer.stacks_bridge.stack_morphism_descent_unique`. -/
@[blueprint "def.stack_layer.stacks_bridge.stack_morphism_descent_unique.candidate.atlasCandidateIso_hom"]
theorem atlasCandidateIso_hom {S : Scheme.{u}} {𝒳 𝒴 : StackOver S}
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor)
    (ψ : (schemeStack A.U).toSchPseudofunctor.StrongTrans 𝒴.X.toSchPseudofunctor)
    (F G : 𝒳.X.toSchPseudofunctor.StrongTrans 𝒴.X.toSchPseudofunctor)
    (ηF : Pseudofunctor.StrongTrans.Modification (A.map.vcomp F) ψ)
    (ηG : Pseudofunctor.StrongTrans.Modification (A.map.vcomp G) ψ)
    (hηF : ∀ (T : Scheme.{u})
      (a : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))),
      IsIso ((ηF.app (.mk (op T))).toNatTrans.app a))
    (hηG : ∀ (T : Scheme.{u})
      (a : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))),
      IsIso ((ηG.app (.mk (op T))).toNatTrans.app a))
    {T V : Scheme.{u}} (e : V ⟶ T)
    {x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))}
    {a : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op V))}
    (ε : (A.map.app (.mk (op V))).toFunctor.obj a ≅
      (𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x) :
    (atlasCandidateIso A ψ F G ηF ηG hηF hηG e ε).hom =
      (atlasBetaIso A ψ F ηF hηF e ε).hom ≫ (atlasBetaIso A ψ G ηG hηG e ε).inv := by
  rfl

end HodgeAtoms.Stack.StacksBridge
