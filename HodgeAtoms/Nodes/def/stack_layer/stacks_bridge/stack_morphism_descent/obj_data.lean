module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic.api
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.lift_iso
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.beta_hom
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.obj_data.atlas_lift
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.obj_data.descent_obj

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.StacksBridge

universe u w


/-- Object descent data along a smooth atlas: assignments of an étale surjective cover
`ce x`, a lift `cs x` to the atlas scheme, a lift isomorphism `cε x`, an object `pobj x` of
`𝒴` and a descent identification `cα x`, with `pobj x` over the same structure map as `x`
and the two pullbacks of `cα x` to a common scheme related by `θ` of the lift comparison.
Step of `def.stack_layer.stacks_bridge.stack_morphism_descent`. -/
@[blueprint "def.stack_layer.stacks_bridge.stack_morphism_descent.obj_data"]
theorem exists_atlasDescentObjData {S : Scheme.{u}} {𝒳 𝒴 : StackOver S}
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor)
    (ψ : (schemeStack A.U).toSchPseudofunctor.StrongTrans 𝒴.X.toSchPseudofunctor)
    (hψstr : ∀ (T : Scheme.{u}) (h : T ⟶ A.U),
      𝒴.str ((ψ.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h⟩⟩)) = h ≫ 𝒳.atlasStr A)
    (θ : ∀ {T : Scheme.{u}}
      {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))},
      ((A.map.app (.mk (op T))).toFunctor.obj a ≅
        (A.map.app (.mk (op T))).toFunctor.obj b) →
      ((ψ.app (.mk (op T))).toFunctor.obj a ≅
        (ψ.app (.mk (op T))).toFunctor.obj b))
    (hθnat : ∀ {T' T : Scheme.{u}} (f : T' ⟶ T)
      {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))}
      (e : (A.map.app (.mk (op T))).toFunctor.obj a ≅
        (A.map.app (.mk (op T))).toFunctor.obj b),
      ((Cat.Hom.toNatIso (ψ.naturality f.op.toLoc)).app a).hom ≫
        ((𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (θ e).hom) =
      (θ ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app a ≪≫
        ((𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso e) ≪≫
        ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app b).symm)).hom ≫
        ((Cat.Hom.toNatIso (ψ.naturality f.op.toLoc)).app b).hom)
    (hθcoc : ∀ {T : Scheme.{u}}
      {a b c : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))}
      (e₁ : (A.map.app (.mk (op T))).toFunctor.obj a ≅
        (A.map.app (.mk (op T))).toFunctor.obj b)
      (e₂ : (A.map.app (.mk (op T))).toFunctor.obj b ≅
        (A.map.app (.mk (op T))).toFunctor.obj c),
      θ (e₁ ≪≫ e₂) = θ e₁ ≪≫ θ e₂) :
    ∃ (pobj : ∀ ⦃T : Scheme.{u}⦄,
        𝒳.X.toSchPseudofunctor.obj (.mk (op T)) →
        𝒴.X.toSchPseudofunctor.obj (.mk (op T)))
      (cov : ∀ ⦃T : Scheme.{u}⦄,
        𝒳.X.toSchPseudofunctor.obj (.mk (op T)) → Scheme.{u})
      (ce : ∀ ⦃T : Scheme.{u}⦄ (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))),
        cov x ⟶ T)
      (cs : ∀ ⦃T : Scheme.{u}⦄ (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))),
        cov x ⟶ A.U)
      (cε : ∀ ⦃T : Scheme.{u}⦄ (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))),
        (A.map.app (.mk (op (cov x)))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩) ≅
          (𝒳.X.toSchPseudofunctor.map (ce x).op.toLoc).toFunctor.obj x)
      (cα : ∀ ⦃T : Scheme.{u}⦄ (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))),
        (𝒴.X.toSchPseudofunctor.map (ce x).op.toLoc).toFunctor.obj (pobj x) ≅
          (ψ.app (.mk (op (cov x)))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)),
      ∀ ⦃T : Scheme.{u}⦄ (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))),
        Etale (ce x) ∧ Surjective (ce x) ∧ 𝒴.str (pobj x) = 𝒳.str x ∧
        ∀ {W : Scheme.{u}} (f₁ f₂ : W ⟶ cov x) (h : f₁ ≫ ce x = f₂ ≫ ce x),
          atlasBetaHom A ψ (ce x) (cα x).hom f₁ ≫
              (θ (atlasLiftIso A (ce x) (cε x) f₁ f₂ h)).hom =
            eqToHom (congrArg (fun q : W ⟶ T =>
              (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x)) h) ≫
              atlasBetaHom A ψ (ce x) (cα x).hom f₂ := by
  -- Step 1 (atlas_lift): choose étale surjective atlas lifts for every object.
  have hex : ∀ ⦃T : Scheme.{u}⦄ (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))),
      ∃ (cov : Scheme.{u}) (e : cov ⟶ T) (s : cov ⟶ A.U)
        (ε : (A.map.app (.mk (op cov))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (cov ⟶ A.U)) from ⟨⟨s⟩⟩) ≅
          (𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x),
        Etale e ∧ Surjective e :=
    fun {T} x => atlasLift_exists A x
  choose cov ce cs cε hce using hex
  -- Step 2 (descent_obj): descend along these covers using effective descent for `𝒴`.
  obtain ⟨pobj, cα, hp⟩ :=
    exists_atlasDescentObjData_ofLift A ψ hψstr θ hθnat hθcoc cov ce cs cε
      (fun {T} x => hce x)
  exact ⟨pobj, cov, ce, cs, cε, cα,
    fun {T} x => ⟨(hce x).1, (hce x).2, (hp x).1, (hp x).2⟩⟩

end HodgeAtoms.Stack.StacksBridge
