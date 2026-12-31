module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic.api
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.lift_iso
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.compare_iso
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.beta_hom
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.beta_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.compare_iso.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.lift_iso.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.StacksBridge

universe u w

/-- Independence of the composite defining the naturality component in
`def.stack_layer.stacks_bridge.stack_morphism_descent.nat_component` from the choice of the
two cover maps, up to the transport isomorphisms. Step of
`def.stack_layer.stacks_bridge.stack_morphism_descent.nat_component`. -/
@[blueprint "def.stack_layer.stacks_bridge.stack_morphism_descent.nat_component_indep"]
theorem atlasDescentNatComponent_indep {S : Scheme.{u}} {𝒳 𝒴 : StackOver S}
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
    {T' T : Scheme.{u}} (a : T' ⟶ T)
        (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))) {W : Scheme.{u}}
        (π₁ π₁' : W ⟶ cov ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))
        (π₂ π₂' : W ⟶ cov x)
        (hW : (π₁ ≫ (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))) ≫ a = π₂ ≫ ce x)
        (hW' : (π₁' ≫ (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))) ≫ a = π₂' ≫ ce x)
        (h₁₁ : π₁ ≫ (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) = π₁' ≫ (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))) :
    (                    atlasBetaHom A ψ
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
                a).op.toLoc rfl).hom.toNatTrans.app (pobj x)) =
    eqToHom (congrArg (fun q : W ⟶ T' =>
        (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))) h₁₁) ≫
    (                    atlasBetaHom A ψ
              (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))
              (cα ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).hom π₁' ≫
            (θ (atlasCompareIso A
              (cε ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) (cε x) π₁' π₂'
              (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
                  π₁'.op.toLoc
                  (π₁' ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
                  rfl)).app
                    ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).symm ≪≫
                ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  a.op.toLoc
                  (π₁' ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
                  ((π₁' ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫
                    a).op.toLoc rfl)).app x).symm ≪≫
                eqToIso (congrArg (fun q : W ⟶ T =>
                  (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) hW') ≪≫
                ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (ce x).op.toLoc π₂'.op.toLoc (π₂' ≫ ce x).op.toLoc rfl)).app x)))).hom ≫
            (((Cat.Hom.toNatIso (ψ.naturality π₂'.op.toLoc)).app
                (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).hom ≫
              (𝒴.X.toSchPseudofunctor.map π₂'.op.toLoc).toFunctor.map (cα x).inv ≫
              (𝒴.X.toSchPseudofunctor.mapComp' (ce x).op.toLoc π₂'.op.toLoc
                (π₂' ≫ ce x).op.toLoc rfl).inv.toNatTrans.app (pobj x)) ≫
            eqToHom (congrArg (fun q : W ⟶ T =>
              (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x)) hW'.symm) ≫
            (𝒴.X.toSchPseudofunctor.mapComp'
              a.op.toLoc
              (π₁' ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
              ((π₁' ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫
                a).op.toLoc rfl).hom.toNatTrans.app (pobj x)) ≫
    eqToHom (congrArg (fun q : W ⟶ T' =>
        (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x))) h₁₁.symm) := by
  have h₂₂ : π₂ ≫ ce x = π₂' ≫ ce x :=
    hW.symm.trans ((congrArg (fun q : W ⟶ T' => q ≫ a) h₁₁).trans hW')
  have hθrefl : ∀ {T : Scheme.{u}}
      {a : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))},
      (θ (Iso.refl ((A.map.app (.mk (op T))).toFunctor.obj a))).hom =
        𝟙 ((ψ.app (.mk (op T))).toFunctor.obj a) := by
    intro T a
    have h := congrArg Iso.hom (hθcoc
      (Iso.refl ((A.map.app (.mk (op T))).toFunctor.obj a))
      (Iso.refl ((A.map.app (.mk (op T))).toFunctor.obj a)))
    simp only [Iso.refl_trans, Iso.trans_hom] at h
    have h2 := congrArg (fun m => m ≫
      (θ (Iso.refl ((A.map.app (.mk (op T))).toFunctor.obj a))).inv) h
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h2
    exact h2.symm
  have hθsymm_hom : ∀ {T : Scheme.{u}}
      {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))}
      (e : (A.map.app (.mk (op T))).toFunctor.obj a ≅
        (A.map.app (.mk (op T))).toFunctor.obj b),
      (θ e.symm).hom = (θ e).inv := by
    intro T a b e
    have h1 : (θ e).hom ≫ (θ e.symm).hom = 𝟙 _ := by
      have h := congrArg Iso.hom (hθcoc e e.symm)
      simp only [Iso.trans_hom, Iso.self_symm_id, Iso.refl_hom] at h
      rw [hθrefl] at h
      exact h.symm
    calc (θ e.symm).hom = 𝟙 _ ≫ (θ e.symm).hom := (Category.id_comp _).symm
      _ = ((θ e).inv ≫ (θ e).hom) ≫ (θ e.symm).hom := by rw [Iso.inv_hom_id]
      _ = (θ e).inv ≫ ((θ e).hom ≫ (θ e.symm).hom) := Category.assoc _ _ _
      _ = (θ e).inv := by rw [h1, Category.comp_id]
  have hBG : ∀ ⦃T : Scheme.{u}⦄ (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T)))
      {W : Scheme.{u}} (f : W ⟶ cov x),
      atlasBetaHom A ψ (ce x) (cα x).hom f ≫
        (((Cat.Hom.toNatIso (ψ.naturality f.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).hom ≫
          (𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (cα x).inv ≫
          (𝒴.X.toSchPseudofunctor.mapComp' (ce x).op.toLoc f.op.toLoc
            (f ≫ ce x).op.toLoc rfl).inv.toNatTrans.app (pobj x)) = 𝟙 _ := by
    intro T x W f
    rw [atlasBetaHom_eq]
    simp [Category.assoc]
  have hGB : ∀ ⦃T : Scheme.{u}⦄ (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T)))
      {W : Scheme.{u}} (f : W ⟶ cov x),
      (((Cat.Hom.toNatIso (ψ.naturality f.op.toLoc)).app
          (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).hom ≫
        (𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (cα x).inv ≫
        (𝒴.X.toSchPseudofunctor.mapComp' (ce x).op.toLoc f.op.toLoc
          (f ≫ ce x).op.toLoc rfl).inv.toNatTrans.app (pobj x)) ≫
        atlasBetaHom A ψ (ce x) (cα x).hom f = 𝟙 _ := by
    intro T x W f
    rw [atlasBetaHom_eq]
    simp [Category.assoc]
  have hK2homG : ∀ {g g' : W ⟶ T'} (h : g = g'),
      eqToHom (congrArg (fun q : W ⟶ T' =>
          (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
            ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) h) ≫
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            a.op.toLoc g'.op.toLoc (g' ≫ a).op.toLoc rfl)).app x).inv =
      ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            a.op.toLoc g.op.toLoc (g ≫ a).op.toLoc rfl)).app x).inv ≫
        eqToHom (congrArg (fun q : W ⟶ T =>
          (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x)
          (congrArg (fun q : W ⟶ T' => q ≫ a) h)) := by
    intro g g' h
    subst h
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  have hM : ∀ {g g' : W ⟶ T'} (h : g = g'),
      eqToHom (congrArg (fun q : W ⟶ T =>
          (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x))
        (congrArg (fun q : W ⟶ T' => q ≫ a) h)) ≫
        (𝒴.X.toSchPseudofunctor.mapComp' a.op.toLoc g'.op.toLoc (g' ≫ a).op.toLoc
          rfl).hom.toNatTrans.app (pobj x) =
      (𝒴.X.toSchPseudofunctor.mapComp' a.op.toLoc g.op.toLoc (g ≫ a).op.toLoc
          rfl).hom.toNatTrans.app (pobj x) ≫
        eqToHom (congrArg (fun q : W ⟶ T' =>
          (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
            ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x))) h) := by
    intro g g' h
    subst h
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  have hBhom : eqToHom (congrArg (fun q : W ⟶ T =>
          (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x)
        (congrArg (fun q : W ⟶ T' => q ≫ a) h₁₁)) ≫
      eqToHom (congrArg (fun q : W ⟶ T =>
          (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) hW') ≫
      eqToHom (congrArg (fun q : W ⟶ T =>
          (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) h₂₂.symm) =
    eqToHom (congrArg (fun q : W ⟶ T =>
      (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) hW) := by
    rw [eqToHom_trans, eqToHom_trans] <;> rfl
  have hκ : (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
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
          (ce x).op.toLoc π₂.op.toLoc (π₂ ≫ ce x).op.toLoc rfl)).app x)) =
    ((((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp
          (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
          π₁.op.toLoc)).app
            ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).symm ≪≫
        eqToIso (congrArg (fun q : W ⟶ T' =>
          (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
            ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) h₁₁) ≪≫
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp
          (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
          π₁'.op.toLoc)).app
            ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))) ≪≫
      (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
          (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
          π₁'.op.toLoc
          (π₁' ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
          rfl)).app
            ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).symm ≪≫
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
          a.op.toLoc
          (π₁' ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
          ((π₁' ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫
            a).op.toLoc rfl)).app x).symm ≪≫
        eqToIso (congrArg (fun q : W ⟶ T =>
          (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) hW') ≪≫
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
          (ce x).op.toLoc π₂'.op.toLoc (π₂' ≫ ce x).op.toLoc rfl)).app x)) ≪≫
      ((((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp
          (ce x).op.toLoc π₂.op.toLoc)).app x).symm ≪≫
        eqToIso (congrArg (fun q : W ⟶ T =>
          (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) h₂₂) ≪≫
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp
          (ce x).op.toLoc π₂'.op.toLoc)).app x)).symm)) := by
    have hmc : ∀ {T V W : Scheme.{u}} (e : V ⟶ T) (f : W ⟶ V),
        𝒳.X.toSchPseudofunctor.mapComp' e.op.toLoc f.op.toLoc (f ≫ e).op.toLoc rfl =
          𝒳.X.toSchPseudofunctor.mapComp e.op.toLoc f.op.toLoc := by
      intro T V W e f
      exact Pseudofunctor.mapComp'_eq_mapComp 𝒳.X.toSchPseudofunctor e.op.toLoc f.op.toLoc
    have hK2hom := hK2homG h₁₁
    simp only [hmc] at hK2hom
    simp only [hmc]
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv, Iso.trans_inv]
    have hh1 : ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp
            a.op.toLoc (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc)).app x).inv ≫
        eqToHom (congrArg (fun q : W ⟶ T =>
          (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) hW) =
      eqToHom (congrArg (fun q : W ⟶ T' =>
          (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
            ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) h₁₁) ≫
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp
            a.op.toLoc (π₁' ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc)).app x).inv ≫
        eqToHom (congrArg (fun q : W ⟶ T =>
          (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) hW') ≫
        eqToHom (congrArg (fun q : W ⟶ T =>
          (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) h₂₂.symm) := by
      calc ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp
              a.op.toLoc (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc)).app x).inv ≫
          eqToHom (congrArg (fun q : W ⟶ T =>
            (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) hW) =
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp
              a.op.toLoc (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc)).app x).inv ≫
          (eqToHom (congrArg (fun q : W ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x)
            (congrArg (fun q : W ⟶ T' => q ≫ a) h₁₁)) ≫
          eqToHom (congrArg (fun q : W ⟶ T =>
            (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) hW') ≫
          eqToHom (congrArg (fun q : W ⟶ T =>
            (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) h₂₂.symm)) :=
            congrArg (fun m => ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp
              a.op.toLoc (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc)).app x).inv ≫ m) hBhom.symm
        _ = (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp
              a.op.toLoc (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc)).app x).inv ≫
          eqToHom (congrArg (fun q : W ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x)
            (congrArg (fun q : W ⟶ T' => q ≫ a) h₁₁))) ≫
          eqToHom (congrArg (fun q : W ⟶ T =>
            (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) hW') ≫
          eqToHom (congrArg (fun q : W ⟶ T =>
            (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) h₂₂.symm) := by
            simp only [Category.assoc]
        _ = (eqToHom (congrArg (fun q : W ⟶ T' =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
                ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) h₁₁) ≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp
                a.op.toLoc (π₁' ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc)).app x).inv) ≫
          eqToHom (congrArg (fun q : W ⟶ T =>
            (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) hW') ≫
          eqToHom (congrArg (fun q : W ⟶ T =>
            (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) h₂₂.symm) :=
            congrArg (fun m => m ≫
              eqToHom (congrArg (fun q : W ⟶ T =>
                (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) hW') ≫
              eqToHom (congrArg (fun q : W ⟶ T =>
                (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) h₂₂.symm)) hK2hom.symm
        _ = eqToHom (congrArg (fun q : W ⟶ T' =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
                ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) h₁₁) ≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp
                a.op.toLoc (π₁' ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc)).app x).inv ≫
            eqToHom (congrArg (fun q : W ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) hW') ≫
            eqToHom (congrArg (fun q : W ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) h₂₂.symm) := by
            simp only [Category.assoc]
    calc ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp
            (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
            π₁.op.toLoc)).app
              ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).inv ≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp
              a.op.toLoc (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc)).app x).inv ≫
          eqToHom (congrArg (fun q : W ⟶ T =>
            (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) hW) ≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp
            (ce x).op.toLoc π₂.op.toLoc)).app x).hom =
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp
            (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
            π₁.op.toLoc)).app
              ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).inv ≫
          (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp
              a.op.toLoc (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc)).app x).inv ≫
            eqToHom (congrArg (fun q : W ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) hW)) ≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp
            (ce x).op.toLoc π₂.op.toLoc)).app x).hom :=
          congrArg (fun m =>
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp
                (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
                π₁.op.toLoc)).app
                  ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).inv ≫ m)
            (Category.assoc
              ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp
                  a.op.toLoc (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc)).app x).inv
              (eqToHom (congrArg (fun q : W ⟶ T =>
                (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) hW))
              ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp
                (ce x).op.toLoc π₂.op.toLoc)).app x).hom).symm
      _ = ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp
            (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
            π₁.op.toLoc)).app
              ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).inv ≫
          (eqToHom (congrArg (fun q : W ⟶ T' =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
                ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) h₁₁) ≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp
                a.op.toLoc (π₁' ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc)).app x).inv ≫
            eqToHom (congrArg (fun q : W ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) hW') ≫
            eqToHom (congrArg (fun q : W ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) h₂₂.symm)) ≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp
            (ce x).op.toLoc π₂.op.toLoc)).app x).hom :=
          congrArg (fun m =>
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp
                (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
                π₁.op.toLoc)).app
                  ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).inv ≫ m ≫
              ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp
                (ce x).op.toLoc π₂.op.toLoc)).app x).hom) hh1
      _ = ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp
            (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
            π₁.op.toLoc)).app
              ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).inv ≫
          eqToHom (congrArg (fun q : W ⟶ T' =>
            (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
              ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) h₁₁) ≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp
              (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
              π₁'.op.toLoc)).app
                ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).hom ≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp
              (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
              π₁'.op.toLoc)).app
                ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).inv ≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp
              a.op.toLoc (π₁' ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc)).app x).inv ≫
          eqToHom (congrArg (fun q : W ⟶ T =>
            (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) hW') ≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp
              (ce x).op.toLoc π₂'.op.toLoc)).app x).hom ≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp
              (ce x).op.toLoc π₂'.op.toLoc)).app x).inv ≫
          eqToHom ((congrArg (fun q : W ⟶ T =>
            (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) h₂₂).symm) ≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp
            (ce x).op.toLoc π₂.op.toLoc)).app x).hom := by
          simp [Category.assoc, eqToIso.hom, eqToIso.inv]
    simp [Category.assoc, eqToIso.hom, eqToIso.inv]
    rfl
  have hcompare : atlasCompareIso A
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
            (ce x).op.toLoc π₂.op.toLoc (π₂ ≫ ce x).op.toLoc rfl)).app x)) =
      atlasLiftIso A (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))
        (cε ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) π₁ π₁' h₁₁ ≪≫
        atlasCompareIso A
          (cε ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) (cε x) π₁' π₂'
          (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
              π₁'.op.toLoc
              (π₁' ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
              rfl)).app
                ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).symm ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              a.op.toLoc
              (π₁' ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
              ((π₁' ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫
                a).op.toLoc rfl)).app x).symm ≪≫
            eqToIso (congrArg (fun q : W ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) hW') ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce x).op.toLoc π₂'.op.toLoc (π₂' ≫ ce x).op.toLoc rfl)).app x)) ≪≫
        (atlasLiftIso A (ce x) (cε x) π₂ π₂' h₂₂).symm := by
    simp only [atlasCompareIso_eq, atlasLiftIso_eq]
    rw [hκ]
    apply Iso.ext
    simp [Category.assoc]
  have hd1 := (hdata ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).2.2.2 π₁ π₁' h₁₁
  have hd2 := (hdata x).2.2.2 π₂ π₂' h₂₂
  have heq22 : eqToHom (congrArg (fun q : W ⟶ T =>
        (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x)) h₂₂) ≫
      eqToHom (congrArg (fun q : W ⟶ T =>
        (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x)) h₂₂.symm) =
      𝟙 _ := by
    rw [eqToHom_trans] <;> exact eqToHom_refl _ _
  have heq2 : eqToHom (congrArg (fun q : W ⟶ T =>
        (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x)) h₂₂.symm) ≫
      eqToHom (congrArg (fun q : W ⟶ T =>
        (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x)) hW.symm) =
    eqToHom (congrArg (fun q : W ⟶ T =>
        (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x)) hW'.symm) ≫
      eqToHom (congrArg (fun q : W ⟶ T =>
        (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x))
        (congrArg (fun q : W ⟶ T' => q ≫ a) h₁₁.symm)) := by
    rw [eqToHom_trans, eqToHom_trans] <;> rfl
  have hmid : (θ (atlasLiftIso A (ce x) (cε x) π₂ π₂' h₂₂)).hom ≫
        (((Cat.Hom.toNatIso (ψ.naturality π₂'.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).hom ≫
          (𝒴.X.toSchPseudofunctor.map π₂'.op.toLoc).toFunctor.map (cα x).inv ≫
          (𝒴.X.toSchPseudofunctor.mapComp' (ce x).op.toLoc π₂'.op.toLoc
            (π₂' ≫ ce x).op.toLoc rfl).inv.toNatTrans.app (pobj x)) =
      (((Cat.Hom.toNatIso (ψ.naturality π₂.op.toLoc)).app
          (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).hom ≫
        (𝒴.X.toSchPseudofunctor.map π₂.op.toLoc).toFunctor.map (cα x).inv ≫
        (𝒴.X.toSchPseudofunctor.mapComp' (ce x).op.toLoc π₂.op.toLoc
          (π₂ ≫ ce x).op.toLoc rfl).inv.toNatTrans.app (pobj x)) ≫
        eqToHom (congrArg (fun q : W ⟶ T =>
          (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x)) h₂₂) := by
    calc (θ (atlasLiftIso A (ce x) (cε x) π₂ π₂' h₂₂)).hom ≫
          (((Cat.Hom.toNatIso (ψ.naturality π₂'.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).hom ≫
            (𝒴.X.toSchPseudofunctor.map π₂'.op.toLoc).toFunctor.map (cα x).inv ≫
            (𝒴.X.toSchPseudofunctor.mapComp' (ce x).op.toLoc π₂'.op.toLoc
              (π₂' ≫ ce x).op.toLoc rfl).inv.toNatTrans.app (pobj x)) =
        (((Cat.Hom.toNatIso (ψ.naturality π₂.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).hom ≫
          (𝒴.X.toSchPseudofunctor.map π₂.op.toLoc).toFunctor.map (cα x).inv ≫
          (𝒴.X.toSchPseudofunctor.mapComp' (ce x).op.toLoc π₂.op.toLoc
            (π₂ ≫ ce x).op.toLoc rfl).inv.toNatTrans.app (pobj x)) ≫
          (atlasBetaHom A ψ (ce x) (cα x).hom π₂ ≫
            (θ (atlasLiftIso A (ce x) (cε x) π₂ π₂' h₂₂)).hom) ≫
          (((Cat.Hom.toNatIso (ψ.naturality π₂'.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).hom ≫
            (𝒴.X.toSchPseudofunctor.map π₂'.op.toLoc).toFunctor.map (cα x).inv ≫
            (𝒴.X.toSchPseudofunctor.mapComp' (ce x).op.toLoc π₂'.op.toLoc
              (π₂' ≫ ce x).op.toLoc rfl).inv.toNatTrans.app (pobj x)) := by
            exact (Category.id_comp _).symm.trans
              ((congrArg (fun m => m ≫
                (θ (atlasLiftIso A (ce x) (cε x) π₂ π₂' h₂₂)).hom ≫
                (((Cat.Hom.toNatIso (ψ.naturality π₂'.op.toLoc)).app
                    (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).hom ≫
                  (𝒴.X.toSchPseudofunctor.map π₂'.op.toLoc).toFunctor.map (cα x).inv ≫
                  (𝒴.X.toSchPseudofunctor.mapComp' (ce x).op.toLoc π₂'.op.toLoc
                    (π₂' ≫ ce x).op.toLoc rfl).inv.toNatTrans.app (pobj x))) (hGB x π₂)).symm.trans
                ((Category.assoc _ _ _).trans
                  (congrArg (fun m => (((Cat.Hom.toNatIso (ψ.naturality π₂.op.toLoc)).app
                    (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).hom ≫
                  (𝒴.X.toSchPseudofunctor.map π₂.op.toLoc).toFunctor.map (cα x).inv ≫
                  (𝒴.X.toSchPseudofunctor.mapComp' (ce x).op.toLoc π₂.op.toLoc
                    (π₂ ≫ ce x).op.toLoc rfl).inv.toNatTrans.app (pobj x)) ≫ m)
                    (Category.assoc _ _ _).symm)))
         _ = (((Cat.Hom.toNatIso (ψ.naturality π₂.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).hom ≫
            (𝒴.X.toSchPseudofunctor.map π₂.op.toLoc).toFunctor.map (cα x).inv ≫
            (𝒴.X.toSchPseudofunctor.mapComp' (ce x).op.toLoc π₂.op.toLoc
              (π₂ ≫ ce x).op.toLoc rfl).inv.toNatTrans.app (pobj x)) ≫
          (eqToHom (congrArg (fun q : W ⟶ T =>
              (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x)) h₂₂) ≫
            atlasBetaHom A ψ (ce x) (cα x).hom π₂') ≫
          (((Cat.Hom.toNatIso (ψ.naturality π₂'.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).hom ≫
            (𝒴.X.toSchPseudofunctor.map π₂'.op.toLoc).toFunctor.map (cα x).inv ≫
            (𝒴.X.toSchPseudofunctor.mapComp' (ce x).op.toLoc π₂'.op.toLoc
              (π₂' ≫ ce x).op.toLoc rfl).inv.toNatTrans.app (pobj x)) := by
            rw [hd2]
         _ = (((Cat.Hom.toNatIso (ψ.naturality π₂.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).hom ≫
            (𝒴.X.toSchPseudofunctor.map π₂.op.toLoc).toFunctor.map (cα x).inv ≫
            (𝒴.X.toSchPseudofunctor.mapComp' (ce x).op.toLoc π₂.op.toLoc
              (π₂ ≫ ce x).op.toLoc rfl).inv.toNatTrans.app (pobj x)) ≫
          eqToHom (congrArg (fun q : W ⟶ T =>
              (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x)) h₂₂) ≫
          (atlasBetaHom A ψ (ce x) (cα x).hom π₂' ≫
            (((Cat.Hom.toNatIso (ψ.naturality π₂'.op.toLoc)).app
                (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).hom ≫
              (𝒴.X.toSchPseudofunctor.map π₂'.op.toLoc).toFunctor.map (cα x).inv ≫
              (𝒴.X.toSchPseudofunctor.mapComp' (ce x).op.toLoc π₂'.op.toLoc
                (π₂' ≫ ce x).op.toLoc rfl).inv.toNatTrans.app (pobj x))) := by
            simp only [Category.assoc]
         _ = (((Cat.Hom.toNatIso (ψ.naturality π₂.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).hom ≫
            (𝒴.X.toSchPseudofunctor.map π₂.op.toLoc).toFunctor.map (cα x).inv ≫
            (𝒴.X.toSchPseudofunctor.mapComp' (ce x).op.toLoc π₂.op.toLoc
              (π₂ ≫ ce x).op.toLoc rfl).inv.toNatTrans.app (pobj x)) ≫
          eqToHom (congrArg (fun q : W ⟶ T =>
            (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x)) h₂₂) := by
            have h := congrArg (fun m =>
              (((Cat.Hom.toNatIso (ψ.naturality π₂.op.toLoc)).app
                  (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).hom ≫
                (𝒴.X.toSchPseudofunctor.map π₂.op.toLoc).toFunctor.map (cα x).inv ≫
                (𝒴.X.toSchPseudofunctor.mapComp' (ce x).op.toLoc π₂.op.toLoc
                  (π₂ ≫ ce x).op.toLoc rfl).inv.toNatTrans.app (pobj x)) ≫
              eqToHom (congrArg (fun q : W ⟶ T =>
                (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x)) h₂₂) ≫ m)
              (hBG x π₂')
            simpa [Category.assoc] using h
  have hG2 : (θ (atlasLiftIso A (ce x) (cε x) π₂ π₂' h₂₂)).inv ≫
        (((Cat.Hom.toNatIso (ψ.naturality π₂.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).hom ≫
          (𝒴.X.toSchPseudofunctor.map π₂.op.toLoc).toFunctor.map (cα x).inv ≫
          (𝒴.X.toSchPseudofunctor.mapComp' (ce x).op.toLoc π₂.op.toLoc
            (π₂ ≫ ce x).op.toLoc rfl).inv.toNatTrans.app (pobj x)) =
      (((Cat.Hom.toNatIso (ψ.naturality π₂'.op.toLoc)).app
          (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).hom ≫
        (𝒴.X.toSchPseudofunctor.map π₂'.op.toLoc).toFunctor.map (cα x).inv ≫
        (𝒴.X.toSchPseudofunctor.mapComp' (ce x).op.toLoc π₂'.op.toLoc
          (π₂' ≫ ce x).op.toLoc rfl).inv.toNatTrans.app (pobj x)) ≫
        eqToHom (congrArg (fun q : W ⟶ T =>
          (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x)) h₂₂.symm) := by
    have h := congrArg (fun m =>
      (θ (atlasLiftIso A (ce x) (cε x) π₂ π₂' h₂₂)).inv ≫ m ≫
        eqToHom (congrArg (fun q : W ⟶ T =>
          (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x)) h₂₂.symm)) hmid
    simp only [← Category.assoc] at h
    rw [Iso.inv_hom_id, Category.id_comp] at h
    rw [Category.assoc _ (eqToHom (congrArg (fun q : W ⟶ T =>
            (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x)) h₂₂))
        (eqToHom (congrArg (fun q : W ⟶ T =>
            (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x)) h₂₂.symm)),
      heq22, Category.comp_id] at h
    simpa only [Category.assoc] using h.symm
  have hGrel : (θ (atlasLiftIso A (ce x) (cε x) π₂ π₂' h₂₂)).inv ≫
        (((Cat.Hom.toNatIso (ψ.naturality π₂.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).hom ≫
          (𝒴.X.toSchPseudofunctor.map π₂.op.toLoc).toFunctor.map (cα x).inv ≫
          (𝒴.X.toSchPseudofunctor.mapComp' (ce x).op.toLoc π₂.op.toLoc
            (π₂ ≫ ce x).op.toLoc rfl).inv.toNatTrans.app (pobj x)) ≫
        eqToHom (congrArg (fun q : W ⟶ T =>
          (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x)) hW.symm) ≫
        (𝒴.X.toSchPseudofunctor.mapComp' a.op.toLoc
          (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
          ((π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫
            a).op.toLoc rfl).hom.toNatTrans.app (pobj x) =
      (((Cat.Hom.toNatIso (ψ.naturality π₂'.op.toLoc)).app
          (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).hom ≫
        (𝒴.X.toSchPseudofunctor.map π₂'.op.toLoc).toFunctor.map (cα x).inv ≫
        (𝒴.X.toSchPseudofunctor.mapComp' (ce x).op.toLoc π₂'.op.toLoc
          (π₂' ≫ ce x).op.toLoc rfl).inv.toNatTrans.app (pobj x)) ≫
        eqToHom (congrArg (fun q : W ⟶ T =>
          (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x)) hW'.symm) ≫
        (𝒴.X.toSchPseudofunctor.mapComp' a.op.toLoc
          (π₁' ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
          ((π₁' ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫
            a).op.toLoc rfl).hom.toNatTrans.app (pobj x) ≫
        eqToHom (congrArg (fun q : W ⟶ T' =>
          (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
            ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x))) h₁₁.symm) := by
    calc (θ (atlasLiftIso A (ce x) (cε x) π₂ π₂' h₂₂)).inv ≫
          (((Cat.Hom.toNatIso (ψ.naturality π₂.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).hom ≫
            (𝒴.X.toSchPseudofunctor.map π₂.op.toLoc).toFunctor.map (cα x).inv ≫
            (𝒴.X.toSchPseudofunctor.mapComp' (ce x).op.toLoc π₂.op.toLoc
              (π₂ ≫ ce x).op.toLoc rfl).inv.toNatTrans.app (pobj x)) ≫
          eqToHom (congrArg (fun q : W ⟶ T =>
            (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x)) hW.symm) ≫
          (𝒴.X.toSchPseudofunctor.mapComp' a.op.toLoc
            (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
            ((π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫
              a).op.toLoc rfl).hom.toNatTrans.app (pobj x) =
        ((θ (atlasLiftIso A (ce x) (cε x) π₂ π₂' h₂₂)).inv ≫
          (((Cat.Hom.toNatIso (ψ.naturality π₂.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).hom ≫
            (𝒴.X.toSchPseudofunctor.map π₂.op.toLoc).toFunctor.map (cα x).inv ≫
            (𝒴.X.toSchPseudofunctor.mapComp' (ce x).op.toLoc π₂.op.toLoc
              (π₂ ≫ ce x).op.toLoc rfl).inv.toNatTrans.app (pobj x))) ≫
          eqToHom (congrArg (fun q : W ⟶ T =>
            (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x)) hW.symm) ≫
          (𝒴.X.toSchPseudofunctor.mapComp' a.op.toLoc
            (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
            ((π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫
              a).op.toLoc rfl).hom.toNatTrans.app (pobj x) := by
          simp only [Category.assoc]
      _ = ((((Cat.Hom.toNatIso (ψ.naturality π₂'.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).hom ≫
            (𝒴.X.toSchPseudofunctor.map π₂'.op.toLoc).toFunctor.map (cα x).inv ≫
            (𝒴.X.toSchPseudofunctor.mapComp' (ce x).op.toLoc π₂'.op.toLoc
              (π₂' ≫ ce x).op.toLoc rfl).inv.toNatTrans.app (pobj x)) ≫
          eqToHom (congrArg (fun q : W ⟶ T =>
            (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x)) h₂₂.symm)) ≫
          eqToHom (congrArg (fun q : W ⟶ T =>
            (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x)) hW.symm) ≫
          (𝒴.X.toSchPseudofunctor.mapComp' a.op.toLoc
            (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
            ((π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫
              a).op.toLoc rfl).hom.toNatTrans.app (pobj x) := by
          rw [hG2]
      _ = (((Cat.Hom.toNatIso (ψ.naturality π₂'.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).hom ≫
            (𝒴.X.toSchPseudofunctor.map π₂'.op.toLoc).toFunctor.map (cα x).inv ≫
            (𝒴.X.toSchPseudofunctor.mapComp' (ce x).op.toLoc π₂'.op.toLoc
              (π₂' ≫ ce x).op.toLoc rfl).inv.toNatTrans.app (pobj x)) ≫
          eqToHom (congrArg (fun q : W ⟶ T =>
            (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x)) hW'.symm) ≫
          eqToHom (congrArg (fun q : W ⟶ T =>
            (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x))
            (congrArg (fun q : W ⟶ T' => q ≫ a) h₁₁.symm)) ≫
          (𝒴.X.toSchPseudofunctor.mapComp' a.op.toLoc
            (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
            ((π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫
              a).op.toLoc rfl).hom.toNatTrans.app (pobj x) := by
          have hh := congrArg (fun m =>
            (((Cat.Hom.toNatIso (ψ.naturality π₂'.op.toLoc)).app
                (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).hom ≫
              (𝒴.X.toSchPseudofunctor.map π₂'.op.toLoc).toFunctor.map (cα x).inv ≫
              (𝒴.X.toSchPseudofunctor.mapComp' (ce x).op.toLoc π₂'.op.toLoc
                (π₂' ≫ ce x).op.toLoc rfl).inv.toNatTrans.app (pobj x)) ≫ m ≫
            (𝒴.X.toSchPseudofunctor.mapComp' a.op.toLoc
              (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
              ((π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫
                a).op.toLoc rfl).hom.toNatTrans.app (pobj x)) heq2
          simpa only [Category.assoc] using hh
      _ = (((Cat.Hom.toNatIso (ψ.naturality π₂'.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).hom ≫
            (𝒴.X.toSchPseudofunctor.map π₂'.op.toLoc).toFunctor.map (cα x).inv ≫
            (𝒴.X.toSchPseudofunctor.mapComp' (ce x).op.toLoc π₂'.op.toLoc
              (π₂' ≫ ce x).op.toLoc rfl).inv.toNatTrans.app (pobj x)) ≫
          eqToHom (congrArg (fun q : W ⟶ T =>
            (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x)) hW'.symm) ≫
          (𝒴.X.toSchPseudofunctor.mapComp' a.op.toLoc
            (π₁' ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
            ((π₁' ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫
              a).op.toLoc rfl).hom.toNatTrans.app (pobj x) ≫
          eqToHom (congrArg (fun q : W ⟶ T' =>
            (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
              ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x))) h₁₁.symm) := by
          have hh := congrArg (fun m =>
            (((Cat.Hom.toNatIso (ψ.naturality π₂'.op.toLoc)).app
                (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).hom ≫
              (𝒴.X.toSchPseudofunctor.map π₂'.op.toLoc).toFunctor.map (cα x).inv ≫
              (𝒴.X.toSchPseudofunctor.mapComp' (ce x).op.toLoc π₂'.op.toLoc
                (π₂' ≫ ce x).op.toLoc rfl).inv.toNatTrans.app (pobj x)) ≫
            eqToHom (congrArg (fun q : W ⟶ T =>
              (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x)) hW'.symm) ≫ m)
            (hM h₁₁.symm)
          simpa only [Category.assoc] using hh
  have hθC : (θ (atlasCompareIso A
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
            (ce x).op.toLoc π₂.op.toLoc (π₂ ≫ ce x).op.toLoc rfl)).app x)))).hom =
      (θ (atlasLiftIso A (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))
        (cε ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) π₁ π₁' h₁₁)).hom ≫
        (θ (atlasCompareIso A
          (cε ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) (cε x) π₁' π₂'
          (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
              π₁'.op.toLoc
              (π₁' ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
              rfl)).app
                ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).symm ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              a.op.toLoc
              (π₁' ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
              ((π₁' ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫
                a).op.toLoc rfl)).app x).symm ≪≫
            eqToIso (congrArg (fun q : W ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) hW') ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce x).op.toLoc π₂'.op.toLoc (π₂' ≫ ce x).op.toLoc rfl)).app x)))).hom ≫
        (θ (atlasLiftIso A (ce x) (cε x) π₂ π₂' h₂₂)).inv := by
    rw [hcompare, hθcoc, hθcoc]
    simp [Iso.trans_hom, hθsymm_hom]
  rw [hθC]
  simp only [Category.assoc]
  rw [← Category.assoc (atlasBetaHom A ψ
      (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))
      (cα ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).hom π₁)
    (θ (atlasLiftIso A (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))
      (cε ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) π₁ π₁' h₁₁)).hom]
  rw [hd1]
  simp only [Category.assoc]
  have h := congrArg (fun m => eqToHom (congrArg (fun q : W ⟶ T' =>
        (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
          (pobj ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))) h₁₁) ≫
      atlasBetaHom A ψ (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))
        (cα ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).hom π₁' ≫
      (θ (atlasCompareIso A
        (cε ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) (cε x) π₁' π₂'
        (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
            π₁'.op.toLoc
            (π₁' ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
            rfl)).app
              ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).symm ≪≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            a.op.toLoc
            (π₁' ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
            ((π₁' ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫
              a).op.toLoc rfl)).app x).symm ≪≫
          eqToIso (congrArg (fun q : W ⟶ T =>
            (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) hW') ≪≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            (ce x).op.toLoc π₂'.op.toLoc (π₂' ≫ ce x).op.toLoc rfl)).app x)))).hom ≫ m) hGrel
  simpa [Category.assoc] using h

end HodgeAtoms.Stack.StacksBridge
