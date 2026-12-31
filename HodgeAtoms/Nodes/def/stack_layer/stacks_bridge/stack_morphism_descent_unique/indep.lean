module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic.api
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent_unique.candidate
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent_unique.theta

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.StacksBridge

universe u w

/-- Independence of the candidate isomorphism from the choice of atlas lift: at two lift
points joined by `eθ`, with lift isomorphisms related by `eθ`, the candidate
isomorphisms coincide, since `θ eθ` cancels between the two transports. Step of
`def.stack_layer.stacks_bridge.stack_morphism_descent_unique`. -/
@[blueprint "def.stack_layer.stacks_bridge.stack_morphism_descent_unique.indep"]
theorem atlasCandidateIso_indep {S : Scheme.{u}} {𝒳 𝒴 : StackOver S}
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
    (θ : ∀ {T : Scheme.{u}}
      {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))},
      ((A.map.app (.mk (op T))).toFunctor.obj a ≅
        (A.map.app (.mk (op T))).toFunctor.obj b) →
      ((ψ.app (.mk (op T))).toFunctor.obj a ≅
        (ψ.app (.mk (op T))).toFunctor.obj b))
    (hηFθ : ∀ {T : Scheme.{u}}
      {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))}
      (e : (A.map.app (.mk (op T))).toFunctor.obj a ≅
        (A.map.app (.mk (op T))).toFunctor.obj b),
      ((F.app (.mk (op T))).toFunctor.mapIso e).hom ≫
        (ηF.app (.mk (op T))).toNatTrans.app b =
      (ηF.app (.mk (op T))).toNatTrans.app a ≫ (θ e).hom)
    (hηGθ : ∀ {T : Scheme.{u}}
      {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))}
      (e : (A.map.app (.mk (op T))).toFunctor.obj a ≅
        (A.map.app (.mk (op T))).toFunctor.obj b),
      ((G.app (.mk (op T))).toFunctor.mapIso e).hom ≫
        (ηG.app (.mk (op T))).toNatTrans.app b =
      (ηG.app (.mk (op T))).toNatTrans.app a ≫ (θ e).hom)
    {T W : Scheme.{u}} (g : W ⟶ T)
    {x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))}
    {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op W))}
    (eθ : (A.map.app (.mk (op W))).toFunctor.obj a ≅
      (A.map.app (.mk (op W))).toFunctor.obj b)
    (ε₁ : (A.map.app (.mk (op W))).toFunctor.obj a ≅
      (𝒳.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x)
    (ε₂ : (A.map.app (.mk (op W))).toFunctor.obj b ≅
      (𝒳.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x)
    (hε : ε₁ = eθ ≪≫ ε₂) :
    atlasCandidateIso A ψ F G ηF ηG hηF hηG g ε₂ =
      atlasCandidateIso A ψ F G ηF ηG hηF hηG g ε₁ := by
  have hP : (atlasBetaIso A ψ F ηF hηF g ε₂).hom =
      (atlasBetaIso A ψ F ηF hηF g ε₁).hom ≫ (θ eθ).hom := by
    rw [atlasBetaIso_theta A ψ F ηF hηF θ hηFθ g eθ ε₁ ε₂ hε]
    simp [Iso.trans_hom]
  have hQinv : (atlasBetaIso A ψ G ηG hηG g ε₂).inv =
      (θ eθ).inv ≫ (atlasBetaIso A ψ G ηG hηG g ε₁).inv := by
    have h := congrArg Iso.inv (atlasBetaIso_theta A ψ G ηG hηG θ hηGθ g eθ ε₁ ε₂ hε)
    simpa [Iso.trans_inv] using h
  apply Iso.ext
  rw [atlasCandidateIso_hom, atlasCandidateIso_hom, hP, hQinv]
  simp [Category.assoc]

end HodgeAtoms.Stack.StacksBridge
