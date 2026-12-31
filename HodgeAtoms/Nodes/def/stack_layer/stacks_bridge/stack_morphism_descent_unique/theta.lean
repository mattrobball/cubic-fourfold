module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic.api
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent_unique.candidate

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.StacksBridge

universe u w

set_option backward.isDefEq.respectTransparency false in
/-- The `θ`-relation for the transported atlas component: at two lift points joined by
`eθ`, with lift isomorphisms related by `eθ`, the transports differ by `θ eθ`. This is
the `θ`-compatibility of `ηF` transported along the naturality isomorphisms. Step of
`def.stack_layer.stacks_bridge.stack_morphism_descent_unique`. -/
@[blueprint "def.stack_layer.stacks_bridge.stack_morphism_descent_unique.theta"]
theorem atlasBetaIso_theta {S : Scheme.{u}} {𝒳 𝒴 : StackOver S}
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor)
    (ψ : (schemeStack A.U).toSchPseudofunctor.StrongTrans 𝒴.X.toSchPseudofunctor)
    (F : 𝒳.X.toSchPseudofunctor.StrongTrans 𝒴.X.toSchPseudofunctor)
    (ηF : Pseudofunctor.StrongTrans.Modification (A.map.vcomp F) ψ)
    (hηF : ∀ (T : Scheme.{u})
      (a : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))),
      IsIso ((ηF.app (.mk (op T))).toNatTrans.app a))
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
    atlasBetaIso A ψ F ηF hηF g ε₂ =
      atlasBetaIso A ψ F ηF hηF g ε₁ ≪≫ θ eθ := by
  have hηb : ∀ {Z : 𝒴.X.toSchPseudofunctor.obj (.mk (op W))}
        (t : (ψ.app (.mk (op W))).toFunctor.obj a ⟶ Z),
      (F.app (.mk (op W))).toFunctor.map eθ.inv ≫
        (ηF.app (.mk (op W))).toNatTrans.app a ≫ t =
      (ηF.app (.mk (op W))).toNatTrans.app b ≫ (θ eθ).inv ≫ t := by
    intro Z t
    have h := hηFθ eθ
    simp only [Functor.mapIso_hom] at h
    refine (cancel_epi ((F.app (.mk (op W))).toFunctor.map eθ.hom)).mp ?_
    simp only [← Category.assoc, ← Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
    rw [h]
    simp [Category.assoc]
  apply Iso.ext
  simp only [atlasBetaIso_hom, Iso.trans_hom, hε, Iso.trans_inv, Functor.map_comp,
    Category.assoc]
  rw [hηb]
  simp

end HodgeAtoms.Stack.StacksBridge
