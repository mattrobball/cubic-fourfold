module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic.api
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.lift_iso
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.compare_iso
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.beta_hom
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_bridge
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.modification_theta
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.modification_nat

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.StacksBridge

universe u w


/-- The descent modification: given the object and morphism descent data, the descended
strong transformation and the atlas components, an invertible modification from the
composite of the atlas map with the descended transformation to `ψ`, compatible with `θ`.
Step of `def.stack_layer.stacks_bridge.stack_morphism_descent`. -/
@[blueprint "def.stack_layer.stacks_bridge.stack_morphism_descent.modification"]
theorem exists_atlasDescentModification {S : Scheme.{u}} {𝒳 𝒴 : StackOver S}
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor)
    (ψ : (schemeStack A.U).toSchPseudofunctor.StrongTrans 𝒴.X.toSchPseudofunctor)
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
      θ (e₁ ≪≫ e₂) = θ e₁ ≪≫ θ e₂)
    (pobj : ∀ ⦃T : Scheme.{u}⦄,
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
          (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩))
    (hdata : ∀ ⦃T : Scheme.{u}⦄ (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))),
      Etale (ce x) ∧ Surjective (ce x) ∧ 𝒴.str (pobj x) = 𝒳.str x ∧
      ∀ {W : Scheme.{u}} (f₁ f₂ : W ⟶ cov x) (h : f₁ ≫ ce x = f₂ ≫ ce x),
        atlasBetaHom A ψ (ce x) (cα x).hom f₁ ≫
            (θ (atlasLiftIso A (ce x) (cε x) f₁ f₂ h)).hom =
          eqToHom (congrArg (fun q : W ⟶ T =>
            (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x)) h) ≫
            atlasBetaHom A ψ (ce x) (cα x).hom f₂)
    (pmap : ∀ ⦃T : Scheme.{u}⦄
      {x₁ x₂ : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))},
      (x₁ ⟶ x₂) → (pobj x₁ ⟶ pobj x₂))
    (hpmap : ∀ ⦃T : Scheme.{u}⦄ {x₁ x₂ : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))}
      (φ : x₁ ⟶ x₂) {W : Scheme.{u}} (π₁ : W ⟶ cov x₁) (π₂ : W ⟶ cov x₂)
      (hW : π₁ ≫ ce x₁ = π₂ ≫ ce x₂),
      (𝒴.X.toSchPseudofunctor.map (π₁ ≫ ce x₁).op.toLoc).toFunctor.map (pmap φ) =
        atlasBetaHom A ψ (ce x₁) (cα x₁).hom π₁ ≫
          (θ (atlasCompareIso A (cε x₁) (cε x₂) π₁ π₂
            (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                (ce x₁).op.toLoc π₁.op.toLoc (π₁ ≫ ce x₁).op.toLoc rfl)).app x₁).symm ≪≫
              eqToIso (congrArg (fun q : W ⟶ T =>
                (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₁) hW) ≪≫
              (𝒳.X.toSchPseudofunctor.map (π₂ ≫ ce x₂).op.toLoc).toFunctor.mapIso
                (asIso φ) ≪≫
              ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                (ce x₂).op.toLoc π₂.op.toLoc (π₂ ≫ ce x₂).op.toLoc rfl)).app x₂)))).hom ≫
          (((Cat.Hom.toNatIso (ψ.naturality π₂.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩)).hom ≫
            (𝒴.X.toSchPseudofunctor.map π₂.op.toLoc).toFunctor.map (cα x₂).inv ≫
            (𝒴.X.toSchPseudofunctor.mapComp' (ce x₂).op.toLoc π₂.op.toLoc
              (π₂ ≫ ce x₂).op.toLoc rfl).inv.toNatTrans.app (pobj x₂)) ≫
          eqToHom (congrArg (fun q : W ⟶ T =>
            (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂)) hW.symm))
    (pLeft : 𝒳.X.toSchPseudofunctor.StrongTrans 𝒴.X.toSchPseudofunctor)
    (hobj : ∀ ⦃T : Scheme.{u}⦄ (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))),
      (pLeft.app (.mk (op T))).toFunctor.obj x = pobj x)
    (hpmapEq : ∀ ⦃T : Scheme.{u}⦄
      {x₁ x₂ : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))} (φ : x₁ ⟶ x₂),
      eqToHom (hobj x₁) ≫ pmap φ =
        (pLeft.app (.mk (op T))).toFunctor.map φ ≫ eqToHom (hobj x₂))
    (hpLeftNat : ∀ ⦃T' T : Scheme.{u}⦄ (a : T' ⟶ T)
      (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T)))
      {W : Scheme.{u}}
      (π₁ : W ⟶ cov ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))
      (π₂ : W ⟶ cov x)
      (hW : (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a =
        π₂ ≫ ce x),
      eqToHom (congrArg (fun z =>
          (𝒴.X.toSchPseudofunctor.map
            (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.obj z)
          (hobj ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))).symm ≫
        (𝒴.X.toSchPseudofunctor.map
          (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.map
          ((pLeft.naturality a.op.toLoc).hom.toNatTrans.app x) ≫
        eqToHom (congrArg (fun z =>
          (𝒴.X.toSchPseudofunctor.map
            (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.obj
            ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj z)) (hobj x)) =
        atlasBetaHom A ψ
            (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))
            (cα ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).hom π₁ ≫
          (θ (atlasCompareIso A
            (cε ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) (cε x) π₁ π₂
            (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
                π₁.op.toLoc
                (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
                rfl)).app
                  ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).symm ≪≫
              ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                a.op.toLoc
                (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
                ((π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫
                  a).op.toLoc rfl)).app x).symm ≪≫
              eqToIso (congrArg (fun q : W ⟶ T =>
                (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) hW) ≪≫
              ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                (ce x).op.toLoc π₂.op.toLoc (π₂ ≫ ce x).op.toLoc rfl)).app x)))).hom ≫
          (((Cat.Hom.toNatIso (ψ.naturality π₂.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).hom ≫
            (𝒴.X.toSchPseudofunctor.map π₂.op.toLoc).toFunctor.map (cα x).inv ≫
            (𝒴.X.toSchPseudofunctor.mapComp' (ce x).op.toLoc π₂.op.toLoc
              (π₂ ≫ ce x).op.toLoc rfl).inv.toNatTrans.app (pobj x)) ≫
          eqToHom (congrArg (fun q : W ⟶ T =>
            (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x)) hW.symm) ≫
          (𝒴.X.toSchPseudofunctor.mapComp'
            a.op.toLoc
            (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
            ((π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫
              a).op.toLoc rfl).hom.toNatTrans.app (pobj x))
    (αfam : ∀ ⦃T : Scheme.{u}⦄ (s : T ⟶ A.U),
      pobj ((A.map.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) ⟶
        (ψ.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))
    (hαfam : ∀ ⦃T W : Scheme.{u}⦄ (s : T ⟶ A.U)
      (f : W ⟶ cov ((A.map.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))),
      (𝒴.X.toSchPseudofunctor.map
          (f ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc).toFunctor.map
          (αfam s) =
        atlasBetaHom A ψ
            (ce ((A.map.app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))
            (cα ((A.map.app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).hom f ≫
          (θ (atlasCompareIso A
            (cε ((A.map.app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))
            ((Cat.Hom.toNatIso (A.map.naturality
                (f ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc)).app
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))
            f (𝟙 W)
            (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                (ce ((A.map.app (.mk (op T))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc
                f.op.toLoc
                (f ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc
                rfl)).app
                  ((A.map.app (.mk (op T))).toFunctor.obj
                    (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).symm ≪≫
              ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op W)))).app
                ((𝒳.X.toSchPseudofunctor.map
                  (f ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
                    (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc).toFunctor.obj
                  ((A.map.app (.mk (op T))).toFunctor.obj
                    (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))).symm))).hom ≫
          eqToHom (congrArg ((ψ.app (.mk (op W))).toFunctor.obj)
            (show ((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj
                (((schemeStack A.U).toSchPseudofunctor.map
                  (f ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
                    (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) =
              (((schemeStack A.U).toSchPseudofunctor.map
                (f ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) from
              HodgeAtoms.Stack.pt_injective (Category.id_comp
                ((f ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) ≫ s)))) ≫
          ((Cat.Hom.toNatIso (ψ.naturality
              (f ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc)).app
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)).hom) :
    ∃ η : Pseudofunctor.StrongTrans.Modification (A.map.vcomp pLeft) ψ,
      (∀ (T : Scheme.{u})
        (a : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))),
        IsIso ((η.app (.mk (op T))).toNatTrans.app a)) ∧
      ∀ {T : Scheme.{u}}
        {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))}
        (e : (A.map.app (.mk (op T))).toFunctor.obj a ≅
          (A.map.app (.mk (op T))).toFunctor.obj b),
        (((pLeft.app (.mk (op T))).toFunctor.mapIso e).hom ≫
          (η.app (.mk (op T))).toNatTrans.app b) =
          (η.app (.mk (op T))).toNatTrans.app a ≫ (θ e).hom := by
  classical
  -- The components of the modification at atlas points, from `αfam`.
  let ηc : ∀ {T : Scheme.{u}} (s : T ⟶ A.U),
      (pLeft.app (.mk (op T))).toFunctor.obj
          ((A.map.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) ⟶
        (ψ.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩) :=
    fun s => eqToHom (hobj _) ≫ αfam s
  refine ⟨{
    app := fun X => {
      toNatTrans := {
      app := fun a => ηc (show X.as.unop ⟶ A.U from pt (yoneda.obj A.U) a)
      naturality := fun {a b} φ => by
        obtain ⟨⟨sa⟩⟩ := a
        obtain ⟨⟨sb⟩⟩ := b
        have h : sa = sb := φ.eq
        subst h
        have hφ : φ = 𝟙 _ := by
          cases φ
          rfl
        rw [hφ]
        erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
          Category.id_comp, Category.comp_id] } }
    naturality := ?_
  }, ?_, ?_⟩
  · intro a b f
    obtain ⟨⟨T⟩⟩ := a
    obtain ⟨⟨T'⟩⟩ := b
    ext x
    obtain ⟨⟨s⟩⟩ := x
    exact atlasDescentModification_nat A ψ θ hθnat hθcoc pobj cov ce cs cε cα
      hdata pmap hpmap pLeft hobj hpmapEq hpLeftNat αfam hαfam f.as.unop s
  · intro T a
    obtain ⟨⟨s⟩⟩ := a
    show IsIso (ηc s)
    infer_instance
  · intro T a b e
    obtain ⟨⟨sa⟩⟩ := a
    obtain ⟨⟨sb⟩⟩ := b
    exact atlasDescentModification_theta A ψ θ hθnat hθcoc pobj cov ce cs cε cα
      hdata pmap hpmap pLeft hobj hpmapEq αfam hαfam sa sb e

end HodgeAtoms.Stack.StacksBridge
