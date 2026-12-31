module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic.api
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.lift_iso
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.compare_iso
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.beta_hom
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.beta_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.compare_iso.api
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_bridge
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.modification_faithful

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.StacksBridge

universe u w

/-- The `θ`-compatibility of the atlas components of the descent modification:
the image under `pLeft` of an isomorphism of atlas points followed by the component
`eqToHom ≫ αfam` at the second point equals the component at the first point followed
by `θ` of the isomorphism. Step of
`def.stack_layer.stacks_bridge.stack_morphism_descent.modification`. -/
@[blueprint "def.stack_layer.stacks_bridge.stack_morphism_descent.modification_theta"]
theorem atlasDescentModification_theta {S : Scheme.{u}} {𝒳 𝒴 : StackOver S}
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
    ∀ {T : Scheme.{u}} (sa sb : T ⟶ A.U)
      (e : (A.map.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨sa⟩⟩) ≅
        (A.map.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨sb⟩⟩)),
      (((pLeft.app (.mk (op T))).toFunctor.mapIso e).hom ≫
        (eqToHom (hobj _) ≫ αfam sb)) =
        (eqToHom (hobj _) ≫ αfam sa) ≫ (θ e).hom := by
  intro T sa sb
  set x₁ := (A.map.app (.mk (op T))).toFunctor.obj
    (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨sa⟩⟩) with hx₁
  set x₂ := (A.map.app (.mk (op T))).toFunctor.obj
    (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨sb⟩⟩) with hx₂
  intro e
  have hred : pmap e.hom ≫ αfam sb = αfam sa ≫ (θ e).hom := by
    haveI : Etale (ce x₁) := (hdata x₁).1
    haveI : Etale (ce x₂) := (hdata x₂).1
    haveI : Surjective (ce x₁) := (hdata x₁).2.1
    haveI : Surjective (ce x₂) := (hdata x₂).2.1
    have hqE : Etale (pullback.fst (ce x₁) (ce x₂) ≫ ce x₁) := inferInstance
    have hqS : Surjective (pullback.fst (ce x₁) (ce x₂) ≫ ce x₁) := inferInstance
    set π₁ := pullback.fst (ce x₁) (ce x₂) with hπ₁
    set π₂ := pullback.snd (ce x₁) (ce x₂) with hπ₂
    have hW : π₁ ≫ ce x₁ = π₂ ≫ ce x₂ := pullback.condition
    apply eq_of_pullback_map_eq_of_etale_surjective (π₁ ≫ ce x₁) hqE hqS
    simp only [Functor.map_comp]
    have hα2 : (𝒴.X.toSchPseudofunctor.map (π₁ ≫ ce x₁).op.toLoc).toFunctor.map (αfam sb) =
        eqToHom (congrArg (fun r : pullback (ce x₁) (ce x₂) ⟶ T =>
          (𝒴.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj (pobj x₂)) hW) ≫
        (𝒴.X.toSchPseudofunctor.map (π₂ ≫ ce x₂).op.toLoc).toFunctor.map (αfam sb) ≫
        eqToHom (congrArg (fun r : pullback (ce x₁) (ce x₂) ⟶ T =>
          (𝒴.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj
            ((ψ.app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨sb⟩⟩))) hW.symm) := by
      refine Eq.rec (motive := fun r h =>
        (𝒴.X.toSchPseudofunctor.map (π₁ ≫ ce x₁).op.toLoc).toFunctor.map (αfam sb) =
        eqToHom (congrArg (fun s : pullback (ce x₁) (ce x₂) ⟶ T =>
          (𝒴.X.toSchPseudofunctor.map s.op.toLoc).toFunctor.obj (pobj x₂)) h) ≫
        (𝒴.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.map (αfam sb) ≫
        eqToHom (congrArg (fun s : pullback (ce x₁) (ce x₂) ⟶ T =>
          (𝒴.X.toSchPseudofunctor.map s.op.toLoc).toFunctor.obj
            ((ψ.app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨sb⟩⟩))) h.symm)) ?_ hW
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    have hθn := hθnat (π₁ ≫ ce x₁) e
    have hθeq : ∀ {T' : Scheme.{u}}
        {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T'))} (p : a = b),
        (θ (eqToIso (congrArg ((A.map.app (.mk (op T'))).toFunctor.obj) p))).hom =
          eqToHom (congrArg ((ψ.app (.mk (op T'))).toFunctor.obj) p) := by
      intro T' a b p
      subst p
      have h := hθcoc (Iso.refl ((A.map.app (.mk (op T'))).toFunctor.obj a))
        (Iso.refl ((A.map.app (.mk (op T'))).toFunctor.obj a))
      simp only [Iso.refl_trans] at h
      have hh := congrArg Iso.hom h
      simp only [Iso.trans_hom] at hh
      have hid : (θ (Iso.refl ((A.map.app (.mk (op T'))).toFunctor.obj a))).hom = 𝟙 _ :=
        (cancel_epi (θ (Iso.refl ((A.map.app (.mk (op T'))).toFunctor.obj a))).hom).mp
          (by simpa using hh.symm)
      simpa using hid
    have hmid : ((Cat.Hom.toNatIso (ψ.naturality π₂.op.toLoc)).app
          (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩)).hom ≫
        (𝒴.X.toSchPseudofunctor.map π₂.op.toLoc).toFunctor.map (cα x₂).inv ≫
        (𝒴.X.toSchPseudofunctor.mapComp' (ce x₂).op.toLoc π₂.op.toLoc
          (π₂ ≫ ce x₂).op.toLoc rfl).inv.toNatTrans.app (pobj x₂) ≫
        eqToHom (congrArg (fun r : pullback (ce x₁) (ce x₂) ⟶ T =>
          (𝒴.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj (pobj x₂)) hW.symm) ≫
        eqToHom (congrArg (fun r : pullback (ce x₁) (ce x₂) ⟶ T =>
          (𝒴.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj (pobj x₂)) hW) ≫
        atlasBetaHom A ψ (ce x₂) (cα x₂).hom π₂ = 𝟙 _ := by
      have heq : eqToHom (congrArg (fun r : pullback (ce x₁) (ce x₂) ⟶ T =>
            (𝒴.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj (pobj x₂)) hW.symm) ≫
          eqToHom (congrArg (fun r : pullback (ce x₁) (ce x₂) ⟶ T =>
            (𝒴.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj (pobj x₂)) hW) = 𝟙 _ := by
        rw [eqToHom_trans]
        rfl
      simp only [← Category.assoc, heq, Category.id_comp]
      rw [atlasBetaHom_eq]
      simp
    have htail : ((Cat.Hom.toNatIso (ψ.naturality (π₂ ≫ ce x₂).op.toLoc)).app
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨sb⟩⟩)).hom ≫
        eqToHom (congrArg (fun r : pullback (ce x₁) (ce x₂) ⟶ T =>
          (𝒴.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj
            ((ψ.app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨sb⟩⟩))) hW.symm) =
      eqToHom (congrArg ((ψ.app (.mk (op (pullback (ce x₁) (ce x₂))))).toFunctor.obj)
          (congrArg (fun r : pullback (ce x₁) (ce x₂) ⟶ T =>
            ((schemeStack A.U).toSchPseudofunctor.map r.op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨sb⟩⟩)) hW.symm)) ≫
        ((Cat.Hom.toNatIso (ψ.naturality (π₁ ≫ ce x₁).op.toLoc)).app
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨sb⟩⟩)).hom := by
      refine Eq.rec (motive := fun (r : pullback (ce x₁) (ce x₂) ⟶ T) (h : π₁ ≫ ce x₁ = r) =>
        ((Cat.Hom.toNatIso (ψ.naturality r.op.toLoc)).app
          (show (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T)) from
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨sb⟩⟩))).hom ≫
        eqToHom (congrArg (fun s : pullback (ce x₁) (ce x₂) ⟶ T =>
          (𝒴.X.toSchPseudofunctor.map s.op.toLoc).toFunctor.obj
            ((ψ.app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨sb⟩⟩))) h.symm) =
      eqToHom (congrArg ((ψ.app (.mk (op (pullback (ce x₁) (ce x₂))))).toFunctor.obj)
          (congrArg (fun s : pullback (ce x₁) (ce x₂) ⟶ T =>
            ((schemeStack A.U).toSchPseudofunctor.map s.op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨sb⟩⟩)) h.symm)) ≫
        ((Cat.Hom.toNatIso (ψ.naturality (π₁ ≫ ce x₁).op.toLoc)).app
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨sb⟩⟩)).hom) ?_ hW
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    have hJ : ∀ {V T' : Scheme.{u}} (r : V ⟶ T')
        (pt : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T')))
        (hpt : ((schemeStack A.U).toSchPseudofunctor.map (𝟙 V).op.toLoc).toFunctor.obj
            (((schemeStack A.U).toSchPseudofunctor.map r.op.toLoc).toFunctor.obj pt) =
          ((schemeStack A.U).toSchPseudofunctor.map r.op.toLoc).toFunctor.obj pt),
        ((Cat.Hom.toNatIso (A.map.naturality (𝟙 V).op.toLoc)).app
            (((schemeStack A.U).toSchPseudofunctor.map r.op.toLoc).toFunctor.obj pt)).symm ≪≫
          eqToIso (congrArg ((A.map.app (.mk (op V))).toFunctor.obj) hpt) =
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op V)))).app
          ((A.map.app (.mk (op V))).toFunctor.obj
            (((schemeStack A.U).toSchPseudofunctor.map r.op.toLoc).toFunctor.obj pt))) := by
      intro V T' r pt hpt
      apply Iso.ext
      have hnat := CategoryTheory.Pseudofunctor.StrongTrans.naturality_id_hom_app A.map
        (.mk (op V))
        (((schemeStack A.U).toSchPseudofunctor.map r.op.toLoc).toFunctor.obj pt)
      have hnat' : (A.map.naturality (𝟙 V).op.toLoc).hom.toNatTrans.app
            (((schemeStack A.U).toSchPseudofunctor.map r.op.toLoc).toFunctor.obj pt) =
          (A.map.app (.mk (op V))).toFunctor.map
              (((schemeStack A.U).toSchPseudofunctor.mapId (.mk (op V))).hom.toNatTrans.app
                (((schemeStack A.U).toSchPseudofunctor.map r.op.toLoc).toFunctor.obj pt)) ≫
            (𝒳.X.toSchPseudofunctor.mapId (.mk (op V))).inv.toNatTrans.app
              ((A.map.app (.mk (op V))).toFunctor.obj
                (((schemeStack A.U).toSchPseudofunctor.map r.op.toLoc).toFunctor.obj pt)) := hnat
      have hsub : ∀ {X Y : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op V))}
          (f g : X ⟶ Y), f = g := by
        intro X Y f g
        obtain ⟨f⟩ := f
        obtain ⟨g⟩ := g
        congr 1
      have hdisc : ((schemeStack A.U).toSchPseudofunctor.mapId (.mk (op V))).hom.toNatTrans.app
            (((schemeStack A.U).toSchPseudofunctor.map r.op.toLoc).toFunctor.obj pt) =
          eqToHom hpt := hsub _ _
      have hmapEq : (A.map.app (.mk (op V))).toFunctor.map
            (((schemeStack A.U).toSchPseudofunctor.mapId (.mk (op V))).hom.toNatTrans.app
              (((schemeStack A.U).toSchPseudofunctor.map r.op.toLoc).toFunctor.obj pt)) =
          eqToHom (congrArg ((A.map.app (.mk (op V))).toFunctor.obj) hpt) := by
        rw [hdisc]
        have hg : ∀ {X Y : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op V))} (h : X = Y),
            (A.map.app (.mk (op V))).toFunctor.map (eqToHom h) =
              eqToHom (congrArg ((A.map.app (.mk (op V))).toFunctor.obj) h) := by
          intro X Y h
          subst h
          simp
        exact hg hpt
      have hinv : (𝒳.X.toSchPseudofunctor.mapId (.mk (op V))).inv.toNatTrans.app
            ((A.map.app (.mk (op V))).toFunctor.obj
              (((schemeStack A.U).toSchPseudofunctor.map r.op.toLoc).toFunctor.obj pt)) ≫
          (𝒳.X.toSchPseudofunctor.mapId (.mk (op V))).hom.toNatTrans.app
            ((A.map.app (.mk (op V))).toFunctor.obj
              (((schemeStack A.U).toSchPseudofunctor.map r.op.toLoc).toFunctor.obj pt)) =
          𝟙 ((A.map.app (.mk (op V))).toFunctor.obj
            (((schemeStack A.U).toSchPseudofunctor.map r.op.toLoc).toFunctor.obj pt)) := by
        have h := congrArg (fun t => t.toNatTrans.app
          ((A.map.app (.mk (op V))).toFunctor.obj
            (((schemeStack A.U).toSchPseudofunctor.map r.op.toLoc).toFunctor.obj pt)))
          (𝒳.X.toSchPseudofunctor.mapId (.mk (op V))).inv_hom_id
        simpa using h
      have stepL : ((Cat.Hom.toNatIso (A.map.naturality (𝟙 V).op.toLoc)).app
            (((schemeStack A.U).toSchPseudofunctor.map r.op.toLoc).toFunctor.obj pt)).hom ≫
          (((Cat.Hom.toNatIso (A.map.naturality (𝟙 V).op.toLoc)).app
            (((schemeStack A.U).toSchPseudofunctor.map r.op.toLoc).toFunctor.obj pt)).inv ≫
            eqToHom (congrArg ((A.map.app (.mk (op V))).toFunctor.obj) hpt)) =
          eqToHom (congrArg ((A.map.app (.mk (op V))).toFunctor.obj) hpt) := by
        rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
      have stepR : (A.map.naturality (𝟙 V).op.toLoc).hom.toNatTrans.app
            (((schemeStack A.U).toSchPseudofunctor.map r.op.toLoc).toFunctor.obj pt) ≫
          (𝒳.X.toSchPseudofunctor.mapId (.mk (op V))).hom.toNatTrans.app
            ((A.map.app (.mk (op V))).toFunctor.obj
              (((schemeStack A.U).toSchPseudofunctor.map r.op.toLoc).toFunctor.obj pt)) =
          eqToHom (congrArg ((A.map.app (.mk (op V))).toFunctor.obj) hpt) := by
        rw [hnat', hmapEq]
        refine (Category.assoc _ _ _).trans ?_
        refine (congrArg (fun k => eqToHom (congrArg ((A.map.app (.mk (op V))).toFunctor.obj)
          hpt) ≫ k) hinv).trans ?_
        exact Category.comp_id _
      refine (cancel_epi ((Cat.Hom.toNatIso (A.map.naturality (𝟙 V).op.toLoc)).app
        (((schemeStack A.U).toSchPseudofunctor.map r.op.toLoc).toFunctor.obj pt)).hom).mp ?_
      simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom]
      rw [stepL,
        show ((Cat.Hom.toNatIso (A.map.naturality (𝟙 V).op.toLoc)).app
            (((schemeStack A.U).toSchPseudofunctor.map r.op.toLoc).toFunctor.obj pt)).hom =
          (A.map.naturality (𝟙 V).op.toLoc).hom.toNatTrans.app
            (((schemeStack A.U).toSchPseudofunctor.map r.op.toLoc).toFunctor.obj pt) from rfl,
        show ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op V)))).app
            ((A.map.app (.mk (op V))).toFunctor.obj
              (((schemeStack A.U).toSchPseudofunctor.map r.op.toLoc).toFunctor.obj pt))).hom =
          (𝒳.X.toSchPseudofunctor.mapId (.mk (op V))).hom.toNatTrans.app
            ((A.map.app (.mk (op V))).toFunctor.obj
              (((schemeStack A.U).toSchPseudofunctor.map r.op.toLoc).toFunctor.obj pt)) from rfl,
        stepR]
    have ht1 : eqToIso (congrArg (fun r : pullback (ce x₁) (ce x₂) ⟶ T =>
          (𝒳.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj x₁) hW) ≪≫
        (𝒳.X.toSchPseudofunctor.map (π₂ ≫ ce x₂).op.toLoc).toFunctor.mapIso e =
      (𝒳.X.toSchPseudofunctor.map (π₁ ≫ ce x₁).op.toLoc).toFunctor.mapIso e ≪≫
        eqToIso (congrArg (fun r : pullback (ce x₁) (ce x₂) ⟶ T =>
          (𝒳.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj x₂) hW) := by
      refine Eq.rec (motive := fun (r : pullback (ce x₁) (ce x₂) ⟶ T) (h : π₁ ≫ ce x₁ = r) =>
        eqToIso (congrArg (fun s : pullback (ce x₁) (ce x₂) ⟶ T =>
          (𝒳.X.toSchPseudofunctor.map s.op.toLoc).toFunctor.obj x₁) h) ≪≫
        (𝒳.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.mapIso e =
      (𝒳.X.toSchPseudofunctor.map (π₁ ≫ ce x₁).op.toLoc).toFunctor.mapIso e ≪≫
        eqToIso (congrArg (fun s : pullback (ce x₁) (ce x₂) ⟶ T =>
          (𝒳.X.toSchPseudofunctor.map s.op.toLoc).toFunctor.obj x₂) h)) ?_ hW
      simp only [eqToIso_refl, Iso.refl_trans, Iso.trans_refl]
    have ht2 : eqToIso (congrArg (fun r : pullback (ce x₁) (ce x₂) ⟶ T =>
          (𝒳.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj x₂) hW) ≪≫
        ((Cat.Hom.toNatIso (A.map.naturality (π₂ ≫ ce x₂).op.toLoc)).app
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨sb⟩⟩)).symm ≪≫
        eqToIso (congrArg ((A.map.app (.mk (op (pullback (ce x₁) (ce x₂))))).toFunctor.obj)
          (congrArg (fun r : pullback (ce x₁) (ce x₂) ⟶ T =>
            ((schemeStack A.U).toSchPseudofunctor.map r.op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨sb⟩⟩)) hW.symm)) =
      ((Cat.Hom.toNatIso (A.map.naturality (π₁ ≫ ce x₁).op.toLoc)).app
        (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨sb⟩⟩)).symm := by
      refine Eq.rec (motive := fun (r : pullback (ce x₁) (ce x₂) ⟶ T) (h : π₁ ≫ ce x₁ = r) =>
        eqToIso (congrArg (fun s : pullback (ce x₁) (ce x₂) ⟶ T =>
          (𝒳.X.toSchPseudofunctor.map s.op.toLoc).toFunctor.obj x₂) h) ≪≫
        ((Cat.Hom.toNatIso (A.map.naturality r.op.toLoc)).app
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨sb⟩⟩)).symm ≪≫
        eqToIso (congrArg ((A.map.app (.mk (op (pullback (ce x₁) (ce x₂))))).toFunctor.obj)
          (congrArg (fun s : pullback (ce x₁) (ce x₂) ⟶ T =>
            ((schemeStack A.U).toSchPseudofunctor.map s.op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨sb⟩⟩)) h.symm)) =
      ((Cat.Hom.toNatIso (A.map.naturality (π₁ ≫ ce x₁).op.toLoc)).app
        (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨sb⟩⟩)).symm) ?_ hW
      simp only [eqToIso_refl, Iso.refl_trans, Iso.trans_refl]
    simp only [hx₁, hx₂] at hmid htail ht1 ht2
    have ht1hom := congrArg Iso.hom ht1
    have ht2hom := congrArg Iso.hom ht2
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom] at ht1hom ht2hom
    have hmapIdNat : ∀ {V : Scheme.{u}}
        {X Y : 𝒳.X.toSchPseudofunctor.obj (.mk (op V))} (φ : X ⟶ Y),
        (𝒳.X.toSchPseudofunctor.map (𝟙 V).op.toLoc).toFunctor.map φ ≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op V)))).app Y).hom =
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op V)))).app X).hom ≫ φ := by
      intro V X Y φ
      have h := (𝒳.X.toSchPseudofunctor.mapId (.mk (op V))).hom.toNatTrans.naturality φ
      simpa using h
    have hmidL : (((((((Cat.Hom.toNatIso (ψ.naturality π₂.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩)).hom ≫
          (𝒴.X.toSchPseudofunctor.map π₂.op.toLoc).toFunctor.map (cα x₂).inv) ≫
        (𝒴.X.toSchPseudofunctor.mapComp' (ce x₂).op.toLoc π₂.op.toLoc
          (π₂ ≫ ce x₂).op.toLoc rfl).inv.toNatTrans.app (pobj x₂)) ≫
        eqToHom (congrArg (fun r : pullback (ce x₁) (ce x₂) ⟶ T =>
          (𝒴.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj (pobj x₂)) hW.symm)) ≫
        eqToHom (congrArg (fun r : pullback (ce x₁) (ce x₂) ⟶ T =>
          (𝒴.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj (pobj x₂)) hW)) ≫
        atlasBetaHom A ψ (ce x₂) (cα x₂).hom π₂) = 𝟙 _ := by
      simp only [Category.assoc]
      exact hmid
    have hmid' : ∀ {Z : 𝒴.X.toSchPseudofunctor.obj
          (.mk (op (pullback (ce x₁) (ce x₂))))}
        (t : (ψ.app (.mk (op (pullback (ce x₁) (ce x₂))))).toFunctor.obj
            (((schemeStack A.U).toSchPseudofunctor.map π₂.op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩)) ⟶ Z),
        ((Cat.Hom.toNatIso (ψ.naturality π₂.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩)).hom ≫
          (𝒴.X.toSchPseudofunctor.map π₂.op.toLoc).toFunctor.map (cα x₂).inv ≫
          (𝒴.X.toSchPseudofunctor.mapComp' (ce x₂).op.toLoc π₂.op.toLoc
            (π₂ ≫ ce x₂).op.toLoc rfl).inv.toNatTrans.app (pobj x₂) ≫
          eqToHom (congrArg (fun r : pullback (ce x₁) (ce x₂) ⟶ T =>
            (𝒴.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj (pobj x₂)) hW.symm) ≫
          eqToHom (congrArg (fun r : pullback (ce x₁) (ce x₂) ⟶ T =>
            (𝒴.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj (pobj x₂)) hW) ≫
          atlasBetaHom A ψ (ce x₂) (cα x₂).hom π₂ ≫ t = t := by
      intro Z t
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      rw [hmidL, Category.id_comp]
    rw [hpmap e.hom π₁ π₂ hW, hα2, hαfam sb π₂, hαfam sa π₁]
    simp only [Category.assoc]
    rw [hθn, hmid']
    rw [htail]
    haveI : IsIso (atlasBetaHom A ψ (ce x₁) (cα x₁).hom π₁) := by
      rw [atlasBetaHom_eq]
      infer_instance
    refine (cancel_epi (atlasBetaHom A ψ (ce x₁) (cα x₁).hom π₁)).mpr ?_
    repeat rw [← Category.assoc]
    apply (cancel_mono _).mpr
    rw [← hθeq, ← hθeq, ← hθeq]
    simp only [← Iso.trans_hom, ← hθcoc]
    apply congrArg (fun i => (θ i).hom)
    simp only [atlasCompareIso_eq]
    rw [atlasCompareIso_eq A (cε x₂)
      ((Cat.Hom.toNatIso (A.map.naturality (π₂ ≫ ce x₂).op.toLoc)).app
        (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨sb⟩⟩))
      π₂ (𝟙 (pullback (ce x₁) (ce x₂)))
      ((((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' (ce x₂).op.toLoc π₂.op.toLoc
            (π₂ ≫ ce x₂).op.toLoc rfl)).app x₂).symm) ≪≫
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId
            (.mk (op (pullback (ce x₁) (ce x₂)))))).app
          ((𝒳.X.toSchPseudofunctor.map (π₂ ≫ ce x₂).op.toLoc).toFunctor.obj x₂)).symm)]
    rw [atlasCompareIso_eq A (cε x₁)
      ((Cat.Hom.toNatIso (A.map.naturality (π₁ ≫ ce x₁).op.toLoc)).app
        (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨sa⟩⟩))
      π₁ (𝟙 (pullback (ce x₁) (ce x₂)))
      ((((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' (ce x₁).op.toLoc π₁.op.toLoc
            (π₁ ≫ ce x₁).op.toLoc rfl)).app x₁).symm) ≪≫
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId
            (.mk (op (pullback (ce x₁) (ce x₂)))))).app
          ((𝒳.X.toSchPseudofunctor.map (π₁ ≫ ce x₁).op.toLoc).toFunctor.obj x₁)).symm)]
    have ha : ((schemeStack A.U).toSchPseudofunctor.map
          (𝟙 (pullback (ce x₁) (ce x₂))).op.toLoc).toFunctor.obj
          (((schemeStack A.U).toSchPseudofunctor.map (π₁ ≫ ce x₁).op.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨sa⟩⟩)) =
        ((schemeStack A.U).toSchPseudofunctor.map (π₁ ≫ ce x₁).op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨sa⟩⟩) :=
      HodgeAtoms.Stack.pt_injective (Category.id_comp ((π₁ ≫ ce x₁) ≫ sa))
    have hb : ((schemeStack A.U).toSchPseudofunctor.map
          (𝟙 (pullback (ce x₁) (ce x₂))).op.toLoc).toFunctor.obj
          (((schemeStack A.U).toSchPseudofunctor.map (π₂ ≫ ce x₂).op.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨sb⟩⟩)) =
        ((schemeStack A.U).toSchPseudofunctor.map (π₂ ≫ ce x₂).op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨sb⟩⟩) :=
      HodgeAtoms.Stack.pt_injective (Category.id_comp ((π₂ ≫ ce x₂) ≫ sb))
    have hJhom_a := congrArg Iso.hom (hJ (π₁ ≫ ce x₁)
      (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨sa⟩⟩) ha)
    have hJhom_b := congrArg Iso.hom (hJ (π₂ ≫ ce x₂)
      (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨sb⟩⟩) hb)
    simp only [Iso.trans_hom, Iso.symm_hom] at hJhom_a hJhom_b
    have hmapIdNat_a := hmapIdNat ((Cat.Hom.toNatIso
        (A.map.naturality (π₁ ≫ ce x₁).op.toLoc)).app
        (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨sa⟩⟩)).symm.hom
    have hmapIdNat_b := hmapIdNat ((Cat.Hom.toNatIso
        (A.map.naturality (π₂ ≫ ce x₂).op.toLoc)).app
        (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨sb⟩⟩)).symm.hom
    simp only [Iso.symm_hom] at hmapIdNat_a hmapIdNat_b
    have ht1hom_succ := fun {Z : 𝒳.X.toSchPseudofunctor.obj
        (.mk (op (pullback (ce x₁) (ce x₂))))}
      (f : (𝒳.X.toSchPseudofunctor.map (π₂ ≫ ce x₂).op.toLoc).toFunctor.obj x₂ ⟶ Z) =>
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) ht1hom).trans (Category.assoc _ _ _))
    have hJhom_b_succ := fun {Z : 𝒳.X.toSchPseudofunctor.obj
        (.mk (op (pullback (ce x₁) (ce x₂))))}
      (f : (A.map.app (.mk (op (pullback (ce x₁) (ce x₂))))).toFunctor.obj
          (((schemeStack A.U).toSchPseudofunctor.map (π₂ ≫ ce x₂).op.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨sb⟩⟩)) ⟶ Z) =>
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) hJhom_b)
    have hmapIdNat_b_succ := fun {Z : 𝒳.X.toSchPseudofunctor.obj
        (.mk (op (pullback (ce x₁) (ce x₂))))}
      (f : (A.map.app (.mk (op (pullback (ce x₁) (ce x₂))))).toFunctor.obj
          (((schemeStack A.U).toSchPseudofunctor.map (π₂ ≫ ce x₂).op.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨sb⟩⟩)) ⟶ Z) =>
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) hmapIdNat_b).trans (Category.assoc _ _ _))
    have hJhom_a_succ := fun {Z : 𝒳.X.toSchPseudofunctor.obj
        (.mk (op (pullback (ce x₁) (ce x₂))))}
      (f : (A.map.app (.mk (op (pullback (ce x₁) (ce x₂))))).toFunctor.obj
          (((schemeStack A.U).toSchPseudofunctor.map (π₁ ≫ ce x₁).op.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨sa⟩⟩)) ⟶ Z) =>
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) hJhom_a)
    have hmapIdNat_a_succ := fun {Z : 𝒳.X.toSchPseudofunctor.obj
        (.mk (op (pullback (ce x₁) (ce x₂))))}
      (f : (A.map.app (.mk (op (pullback (ce x₁) (ce x₂))))).toFunctor.obj
          (((schemeStack A.U).toSchPseudofunctor.map (π₁ ≫ ce x₁).op.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨sa⟩⟩)) ⟶ Z) =>
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) hmapIdNat_a).trans (Category.assoc _ _ _))
    simp only [x₁, x₂] at ht1hom ht2hom hJhom_a hJhom_b hmapIdNat_a hmapIdNat_b ht1hom_succ hJhom_b_succ hmapIdNat_b_succ hJhom_a_succ hmapIdNat_a_succ ⊢
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, asIso_hom,
      Category.assoc]
    rw [ht1hom_succ]
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
      ← Functor.map_comp, Iso.inv_hom_id, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.comp_id, Category.id_comp]
    erw [hJhom_b_succ, hmapIdNat_b_succ]
    repeat erw [Iso.trans_hom]
    repeat erw [Iso.symm_hom]
    simp only [Category.assoc]
    erw [Iso.inv_hom_id_assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id_assoc, ht2hom, hJhom_a_succ,
      hmapIdNat_a_succ, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc]
    try simp only [Category.assoc, ← Functor.map_comp_assoc, ← Functor.map_comp,
      Iso.inv_hom_id, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp,
      Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
    all_goals
      first
        | exact hb
        | exact ha
        | rfl
        | exact congrArg (fun r : pullback (ce x₁) (ce x₂) ⟶ T =>
            ((schemeStack A.U).toSchPseudofunctor.map r.op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨sb⟩⟩)) hW.symm
  have hpm := hpmapEq e.hom
  show (pLeft.app (.mk (op T))).toFunctor.map e.hom ≫
      (eqToHom (hobj _) ≫ αfam sb) =
    (eqToHom (hobj _) ≫ αfam sa) ≫ (θ e).hom
  rw [← Category.assoc, ← hpm, Category.assoc, Category.assoc, hred, ← Category.assoc]

end HodgeAtoms.Stack.StacksBridge
