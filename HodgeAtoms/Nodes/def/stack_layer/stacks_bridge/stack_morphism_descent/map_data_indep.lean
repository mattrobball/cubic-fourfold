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


/-- Independence of the composite defining the descended morphism in
`def.stack_layer.stacks_bridge.stack_morphism_descent.map_data` from the choice of the two
cover maps, up to the transport isomorphisms. Step of
`def.stack_layer.stacks_bridge.stack_morphism_descent.map_data`. -/
@[blueprint "def.stack_layer.stacks_bridge.stack_morphism_descent.map_data_indep"]
theorem atlasDescentMap_indep {S : Scheme.{u}} {𝒳 𝒴 : StackOver S}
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
    {T : Scheme.{u}} {x₁ x₂ : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))}
    (φ : x₁ ⟶ x₂) {W : Scheme.{u}}
    (π₁ π₁' : W ⟶ cov x₁) (π₂ π₂' : W ⟶ cov x₂)
    (hW : π₁ ≫ ce x₁ = π₂ ≫ ce x₂) (hW' : π₁' ≫ ce x₁ = π₂' ≫ ce x₂)
    (h₁₁ : π₁ ≫ ce x₁ = π₁' ≫ ce x₁) :
    (atlasBetaHom A ψ (ce x₁) (cα x₁).hom π₁ ≫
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
        (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂)) hW.symm)) =
    eqToHom (congrArg (fun q : W ⟶ T =>
        (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₁)) h₁₁) ≫
    (atlasBetaHom A ψ (ce x₁) (cα x₁).hom π₁' ≫
      (θ (atlasCompareIso A (cε x₁) (cε x₂) π₁' π₂'
        (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            (ce x₁).op.toLoc π₁'.op.toLoc (π₁' ≫ ce x₁).op.toLoc rfl)).app x₁).symm ≪≫
          eqToIso (congrArg (fun q : W ⟶ T =>
            (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₁) hW') ≪≫
          (𝒳.X.toSchPseudofunctor.map (π₂' ≫ ce x₂).op.toLoc).toFunctor.mapIso
            (asIso φ) ≪≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            (ce x₂).op.toLoc π₂'.op.toLoc (π₂' ≫ ce x₂).op.toLoc rfl)).app x₂)))).hom ≫
      (((Cat.Hom.toNatIso (ψ.naturality π₂'.op.toLoc)).app
          (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩)).hom ≫
        (𝒴.X.toSchPseudofunctor.map π₂'.op.toLoc).toFunctor.map (cα x₂).inv ≫
        (𝒴.X.toSchPseudofunctor.mapComp' (ce x₂).op.toLoc π₂'.op.toLoc
          (π₂' ≫ ce x₂).op.toLoc rfl).inv.toNatTrans.app (pobj x₂)) ≫
      eqToHom (congrArg (fun q : W ⟶ T =>
        (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂)) hW'.symm)) ≫
    eqToHom (congrArg (fun q : W ⟶ T =>
        (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂)) h₁₁.symm) := by
  have h22 : π₂ ≫ ce x₂ = π₂' ≫ ce x₂ := hW.symm.trans (h₁₁.trans hW')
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
  have hκ : ∀ {T : Scheme.{u}} {x₁ x₂ : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))}
      (φ : x₁ ⟶ x₂) {W : Scheme.{u}}
      (π₁ π₁' : W ⟶ cov x₁) (π₂ π₂' : W ⟶ cov x₂)
      (hW : π₁ ≫ ce x₁ = π₂ ≫ ce x₂) (hW' : π₁' ≫ ce x₁ = π₂' ≫ ce x₂)
      (h₁₁ : π₁ ≫ ce x₁ = π₁' ≫ ce x₁) (h₂₂ : π₂ ≫ ce x₂ = π₂' ≫ ce x₂),
      (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            (ce x₁).op.toLoc π₁.op.toLoc (π₁ ≫ ce x₁).op.toLoc rfl)).app x₁).symm ≪≫
          eqToIso (congrArg (fun q : W ⟶ T =>
            (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₁) hW) ≪≫
          (𝒳.X.toSchPseudofunctor.map (π₂ ≫ ce x₂).op.toLoc).toFunctor.mapIso
            (asIso φ) ≪≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            (ce x₂).op.toLoc π₂.op.toLoc (π₂ ≫ ce x₂).op.toLoc rfl)).app x₂)) =
      ((((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp
            (ce x₁).op.toLoc π₁.op.toLoc)).app x₁).symm ≪≫
          eqToIso (congrArg (fun q : W ⟶ T =>
            (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₁) h₁₁) ≪≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp
            (ce x₁).op.toLoc π₁'.op.toLoc)).app x₁)) ≪≫
        (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            (ce x₁).op.toLoc π₁'.op.toLoc (π₁' ≫ ce x₁).op.toLoc rfl)).app x₁).symm ≪≫
          eqToIso (congrArg (fun q : W ⟶ T =>
            (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₁) hW') ≪≫
          (𝒳.X.toSchPseudofunctor.map (π₂' ≫ ce x₂).op.toLoc).toFunctor.mapIso
            (asIso φ) ≪≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            (ce x₂).op.toLoc π₂'.op.toLoc (π₂' ≫ ce x₂).op.toLoc rfl)).app x₂)) ≪≫
        ((((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp
            (ce x₂).op.toLoc π₂.op.toLoc)).app x₂).symm ≪≫
          eqToIso (congrArg (fun q : W ⟶ T =>
            (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₂) h₂₂) ≪≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp
            (ce x₂).op.toLoc π₂'.op.toLoc)).app x₂)).symm)) := by
    intro T x₁ x₂ φ W π₁ π₁' π₂ π₂' hW hW' h₁₁ h₂₂
    have heqmap : ∀ {q q' : W ⟶ T} (h : q = q') (ψm : x₁ ⟶ x₂)
        {Z : 𝒳.X.toSchPseudofunctor.obj (.mk (op W))}
        (k : (𝒳.X.toSchPseudofunctor.map q'.op.toLoc).toFunctor.obj x₂ ⟶ Z),
        eqToHom (congrArg (fun r : W ⟶ T =>
            (𝒳.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj x₁) h) ≫
          (𝒳.X.toSchPseudofunctor.map q'.op.toLoc).toFunctor.map ψm ≫ k =
        (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.map ψm ≫
          eqToHom (congrArg (fun r : W ⟶ T =>
            (𝒳.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj x₂) h) ≫ k := by
      intro q q' h ψm Z k
      subst h
      simp [Category.assoc]
    have hmc : ∀ {T V W : Scheme.{u}} (e : V ⟶ T) (f : W ⟶ V),
        𝒳.X.toSchPseudofunctor.mapComp' e.op.toLoc f.op.toLoc (f ≫ e).op.toLoc rfl =
          𝒳.X.toSchPseudofunctor.mapComp e.op.toLoc f.op.toLoc := by
      intro T V W e f
      exact Pseudofunctor.mapComp'_eq_mapComp 𝒳.X.toSchPseudofunctor e.op.toLoc f.op.toLoc
    have hmidIso : ∀ {Z : 𝒳.X.toSchPseudofunctor.obj (.mk (op W))}
        (i : (𝒳.X.toSchPseudofunctor.map (π₂ ≫ ce x₂).op.toLoc).toFunctor.obj x₂ ≅ Z),
        eqToIso (congrArg (fun q : W ⟶ T =>
            (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₁) h₁₁) ≪≫
          eqToIso (congrArg (fun q : W ⟶ T =>
            (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₁) hW') ≪≫
          (𝒳.X.toSchPseudofunctor.map (π₂' ≫ ce x₂).op.toLoc).toFunctor.mapIso
            (asIso φ) ≪≫
          (eqToIso (congrArg (fun q : W ⟶ T =>
            (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₂) h₂₂)).symm ≪≫ i =
        eqToIso (congrArg (fun q : W ⟶ T =>
            (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₁) hW) ≪≫
          (𝒳.X.toSchPseudofunctor.map (π₂ ≫ ce x₂).op.toLoc).toFunctor.mapIso
            (asIso φ) ≪≫ i := by
      intro Z i
      apply Iso.ext
      simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv, Functor.mapIso_hom,
        asIso_hom, eqToHom_trans_assoc]
      calc eqToHom (congrArg (fun q : W ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₁) (h₁₁.trans hW')) ≫
            (𝒳.X.toSchPseudofunctor.map (π₂' ≫ ce x₂).op.toLoc).toFunctor.map φ ≫
            eqToHom (congrArg (fun q : W ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₂) h₂₂.symm) ≫ i.hom =
          (𝒳.X.toSchPseudofunctor.map (π₁ ≫ ce x₁).op.toLoc).toFunctor.map φ ≫
            eqToHom (congrArg (fun q : W ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₂) (h₁₁.trans hW')) ≫
            eqToHom (congrArg (fun q : W ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₂) h₂₂.symm) ≫ i.hom :=
             heqmap (h₁₁.trans hW') φ _
           _ = (𝒳.X.toSchPseudofunctor.map (π₁ ≫ ce x₁).op.toLoc).toFunctor.map φ ≫
            eqToHom (congrArg (fun q : W ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₂) hW) ≫ i.hom := by
             rw [eqToHom_trans_assoc] <;> rfl
           _ = eqToHom (congrArg (fun q : W ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₁) hW) ≫
            (𝒳.X.toSchPseudofunctor.map (π₂ ≫ ce x₂).op.toLoc).toFunctor.map φ ≫ i.hom :=
             (heqmap hW φ i.hom).symm
    have hKL2 : ((((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp
            (ce x₂).op.toLoc π₂.op.toLoc)).app x₂).symm ≪≫
          eqToIso (congrArg (fun q : W ⟶ T =>
            (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₂) h₂₂) ≪≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp
            (ce x₂).op.toLoc π₂'.op.toLoc)).app x₂)).symm) =
        (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp
            (ce x₂).op.toLoc π₂'.op.toLoc)).app x₂).symm ≪≫
          (eqToIso (congrArg (fun q : W ⟶ T =>
            (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₂) h₂₂)).symm ≪≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp
            (ce x₂).op.toLoc π₂.op.toLoc)).app x₂)) := by
      simp [Iso.trans_symm]
    simp only [hmc]
    set A := ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp
      (ce x₁).op.toLoc π₁.op.toLoc)).app x₁).symm with hA
    set J := ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp
      (ce x₂).op.toLoc π₂.op.toLoc)).app x₂) with hJ
    set C := ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp
      (ce x₁).op.toLoc π₁'.op.toLoc)).app x₁) with hC
    set G := ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp
      (ce x₂).op.toLoc π₂'.op.toLoc)).app x₂) with hG
    set D := C.symm with hD
    set H := G.symm with hH
    set B := eqToIso (congrArg (fun q : W ⟶ T =>
      (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₁) h₁₁) with hB
    set E := eqToIso (congrArg (fun q : W ⟶ T =>
      (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₁) hW') with hE
    set I := (eqToIso (congrArg (fun q : W ⟶ T =>
      (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₂) h₂₂)).symm with hI
    set Wq := eqToIso (congrArg (fun q : W ⟶ T =>
      (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₁) hW) with hWq
    set F0 := (𝒳.X.toSchPseudofunctor.map (π₂ ≫ ce x₂).op.toLoc).toFunctor.mapIso
      (asIso φ) with hF0
    set F := (𝒳.X.toSchPseudofunctor.map (π₂' ≫ ce x₂).op.toLoc).toFunctor.mapIso
      (asIso φ) with hF
    calc A ≪≫ Wq ≪≫ F0 ≪≫ J = A ≪≫ (B ≪≫ E ≪≫ F ≪≫ I ≪≫ J) :=
          congrArg (fun m => A ≪≫ m) (hmidIso J).symm
      _ = A ≪≫ (B ≪≫ (C ≪≫ (D ≪≫ (E ≪≫ (F ≪≫ (G ≪≫ (H ≪≫ (I ≪≫ J)))))))) :=
          congrArg (fun m => A ≪≫ B ≪≫ m)
            ((congrArg (fun m => E ≪≫ F ≪≫ m)
              (Iso.self_symm_id_assoc G (I ≪≫ J)).symm).trans
              (Iso.self_symm_id_assoc C (E ≪≫ F ≪≫ G ≪≫ H ≪≫ I ≪≫ J)).symm)
      _ = (A ≪≫ B ≪≫ C) ≪≫ ((D ≪≫ E ≪≫ F ≪≫ G) ≪≫ (H ≪≫ I ≪≫ J)) :=
          (congrArg (fun m => A ≪≫ B ≪≫ C ≪≫ D ≪≫ E ≪≫ m)
            (Iso.trans_assoc F G (H ≪≫ I ≪≫ J)).symm).trans
          ((congrArg (fun m => A ≪≫ B ≪≫ C ≪≫ D ≪≫ m)
            (Iso.trans_assoc E (F ≪≫ G) (H ≪≫ I ≪≫ J)).symm).trans
          ((congrArg (fun m => A ≪≫ B ≪≫ C ≪≫ m)
            (Iso.trans_assoc D (E ≪≫ F ≪≫ G) (H ≪≫ I ≪≫ J)).symm).trans
          ((congrArg (fun m => A ≪≫ m)
            (Iso.trans_assoc B C ((D ≪≫ E ≪≫ F ≪≫ G) ≪≫ (H ≪≫ I ≪≫ J))).symm).trans
            (Iso.trans_assoc A (B ≪≫ C) ((D ≪≫ E ≪≫ F ≪≫ G) ≪≫ (H ≪≫ I ≪≫ J))).symm)))
      _ = (A ≪≫ B ≪≫ C) ≪≫ ((D ≪≫ E ≪≫ F ≪≫ G) ≪≫ (J.symm ≪≫
          eqToIso (congrArg (fun q : W ⟶ T =>
            (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₂) h₂₂) ≪≫ G).symm) :=
        congrArg (fun m => (A ≪≫ B ≪≫ C) ≪≫ ((D ≪≫ E ≪≫ F ≪≫ G) ≪≫ m)) hKL2.symm
  have hcompare : ∀ {T : Scheme.{u}} {x₁ x₂ : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))}
      (φ : x₁ ⟶ x₂) {W : Scheme.{u}}
      (π₁ π₁' : W ⟶ cov x₁) (π₂ π₂' : W ⟶ cov x₂)
      (hW : π₁ ≫ ce x₁ = π₂ ≫ ce x₂) (hW' : π₁' ≫ ce x₁ = π₂' ≫ ce x₂)
      (h₁₁ : π₁ ≫ ce x₁ = π₁' ≫ ce x₁),
      atlasCompareIso A (cε x₁) (cε x₂) π₁ π₂
        (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            (ce x₁).op.toLoc π₁.op.toLoc (π₁ ≫ ce x₁).op.toLoc rfl)).app x₁).symm ≪≫
          eqToIso (congrArg (fun q : W ⟶ T =>
            (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₁) hW) ≪≫
          (𝒳.X.toSchPseudofunctor.map (π₂ ≫ ce x₂).op.toLoc).toFunctor.mapIso
            (asIso φ) ≪≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            (ce x₂).op.toLoc π₂.op.toLoc (π₂ ≫ ce x₂).op.toLoc rfl)).app x₂)) =
      atlasLiftIso A (ce x₁) (cε x₁) π₁ π₁' h₁₁ ≪≫
        atlasCompareIso A (cε x₁) (cε x₂) π₁' π₂'
          (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce x₁).op.toLoc π₁'.op.toLoc (π₁' ≫ ce x₁).op.toLoc rfl)).app x₁).symm ≪≫
            eqToIso (congrArg (fun q : W ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₁) hW') ≪≫
            (𝒳.X.toSchPseudofunctor.map (π₂' ≫ ce x₂).op.toLoc).toFunctor.mapIso
              (asIso φ) ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce x₂).op.toLoc π₂'.op.toLoc (π₂' ≫ ce x₂).op.toLoc rfl)).app x₂)) ≪≫
        (atlasLiftIso A (ce x₂) (cε x₂) π₂ π₂'
          (hW.symm.trans (h₁₁.trans hW'))).symm := by
    intro T x₁ x₂ φ W π₁ π₁' π₂ π₂' hW hW' h₁₁
    simp only [atlasCompareIso_eq, atlasLiftIso_eq]
    rw [hκ φ π₁ π₁' π₂ π₂' hW hW' h₁₁ (hW.symm.trans (h₁₁.trans hW'))]
    apply Iso.ext
    simp [Category.assoc]
  have hd1 := (hdata x₁).2.2.2 π₁ π₁' h₁₁
  have hd2 := (hdata x₂).2.2.2 π₂ π₂' h22
  have heq22 : eqToHom (congrArg (fun q : W ⟶ T =>
        (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂)) h22) ≫
      eqToHom (congrArg (fun q : W ⟶ T =>
        (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂)) h22.symm) =
      𝟙 _ := by
    rw [eqToHom_trans] <;> exact eqToHom_refl _ _
  have heq2 : eqToHom (congrArg (fun q : W ⟶ T =>
        (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂)) h22.symm) ≫
      eqToHom (congrArg (fun q : W ⟶ T =>
        (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂)) hW.symm) =
      eqToHom (congrArg (fun q : W ⟶ T =>
        (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂)) hW'.symm) ≫
      eqToHom (congrArg (fun q : W ⟶ T =>
        (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂)) h₁₁.symm) := by
    rw [eqToHom_trans, eqToHom_trans] <;> rfl
  have hmid : (θ (atlasLiftIso A (ce x₂) (cε x₂) π₂ π₂' h22)).hom ≫
        (((Cat.Hom.toNatIso (ψ.naturality π₂'.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩)).hom ≫
          (𝒴.X.toSchPseudofunctor.map π₂'.op.toLoc).toFunctor.map (cα x₂).inv ≫
          (𝒴.X.toSchPseudofunctor.mapComp' (ce x₂).op.toLoc π₂'.op.toLoc
            (π₂' ≫ ce x₂).op.toLoc rfl).inv.toNatTrans.app (pobj x₂)) =
      (((Cat.Hom.toNatIso (ψ.naturality π₂.op.toLoc)).app
          (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩)).hom ≫
        (𝒴.X.toSchPseudofunctor.map π₂.op.toLoc).toFunctor.map (cα x₂).inv ≫
        (𝒴.X.toSchPseudofunctor.mapComp' (ce x₂).op.toLoc π₂.op.toLoc
          (π₂ ≫ ce x₂).op.toLoc rfl).inv.toNatTrans.app (pobj x₂)) ≫
        eqToHom (congrArg (fun q : W ⟶ T =>
          (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂)) h22) := by
    calc (θ (atlasLiftIso A (ce x₂) (cε x₂) π₂ π₂' h22)).hom ≫
          (((Cat.Hom.toNatIso (ψ.naturality π₂'.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩)).hom ≫
            (𝒴.X.toSchPseudofunctor.map π₂'.op.toLoc).toFunctor.map (cα x₂).inv ≫
            (𝒴.X.toSchPseudofunctor.mapComp' (ce x₂).op.toLoc π₂'.op.toLoc
              (π₂' ≫ ce x₂).op.toLoc rfl).inv.toNatTrans.app (pobj x₂)) =
        (((Cat.Hom.toNatIso (ψ.naturality π₂.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩)).hom ≫
          (𝒴.X.toSchPseudofunctor.map π₂.op.toLoc).toFunctor.map (cα x₂).inv ≫
          (𝒴.X.toSchPseudofunctor.mapComp' (ce x₂).op.toLoc π₂.op.toLoc
            (π₂ ≫ ce x₂).op.toLoc rfl).inv.toNatTrans.app (pobj x₂)) ≫
          (atlasBetaHom A ψ (ce x₂) (cα x₂).hom π₂ ≫
            (θ (atlasLiftIso A (ce x₂) (cε x₂) π₂ π₂' h22)).hom) ≫
          (((Cat.Hom.toNatIso (ψ.naturality π₂'.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩)).hom ≫
            (𝒴.X.toSchPseudofunctor.map π₂'.op.toLoc).toFunctor.map (cα x₂).inv ≫
            (𝒴.X.toSchPseudofunctor.mapComp' (ce x₂).op.toLoc π₂'.op.toLoc
              (π₂' ≫ ce x₂).op.toLoc rfl).inv.toNatTrans.app (pobj x₂)) := by
            exact (Category.id_comp _).symm.trans
              ((congrArg (fun m => m ≫
                (θ (atlasLiftIso A (ce x₂) (cε x₂) π₂ π₂' h22)).hom ≫
                (((Cat.Hom.toNatIso (ψ.naturality π₂'.op.toLoc)).app
                    (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩)).hom ≫
                  (𝒴.X.toSchPseudofunctor.map π₂'.op.toLoc).toFunctor.map (cα x₂).inv ≫
                  (𝒴.X.toSchPseudofunctor.mapComp' (ce x₂).op.toLoc π₂'.op.toLoc
                    (π₂' ≫ ce x₂).op.toLoc rfl).inv.toNatTrans.app (pobj x₂))) (hGB x₂ π₂)).symm.trans
                ((Category.assoc _ _ _).trans
                  (congrArg (fun m => (((Cat.Hom.toNatIso (ψ.naturality π₂.op.toLoc)).app
                    (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩)).hom ≫
                  (𝒴.X.toSchPseudofunctor.map π₂.op.toLoc).toFunctor.map (cα x₂).inv ≫
                  (𝒴.X.toSchPseudofunctor.mapComp' (ce x₂).op.toLoc π₂.op.toLoc
                    (π₂ ≫ ce x₂).op.toLoc rfl).inv.toNatTrans.app (pobj x₂)) ≫ m)
                    (Category.assoc _ _ _).symm)))
         _ = (((Cat.Hom.toNatIso (ψ.naturality π₂.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩)).hom ≫
            (𝒴.X.toSchPseudofunctor.map π₂.op.toLoc).toFunctor.map (cα x₂).inv ≫
            (𝒴.X.toSchPseudofunctor.mapComp' (ce x₂).op.toLoc π₂.op.toLoc
              (π₂ ≫ ce x₂).op.toLoc rfl).inv.toNatTrans.app (pobj x₂)) ≫
          (eqToHom (congrArg (fun q : W ⟶ T =>
              (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂)) h22) ≫
            atlasBetaHom A ψ (ce x₂) (cα x₂).hom π₂') ≫
          (((Cat.Hom.toNatIso (ψ.naturality π₂'.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩)).hom ≫
            (𝒴.X.toSchPseudofunctor.map π₂'.op.toLoc).toFunctor.map (cα x₂).inv ≫
            (𝒴.X.toSchPseudofunctor.mapComp' (ce x₂).op.toLoc π₂'.op.toLoc
              (π₂' ≫ ce x₂).op.toLoc rfl).inv.toNatTrans.app (pobj x₂)) := by
            rw [hd2]
         _ = (((Cat.Hom.toNatIso (ψ.naturality π₂.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩)).hom ≫
            (𝒴.X.toSchPseudofunctor.map π₂.op.toLoc).toFunctor.map (cα x₂).inv ≫
            (𝒴.X.toSchPseudofunctor.mapComp' (ce x₂).op.toLoc π₂.op.toLoc
              (π₂ ≫ ce x₂).op.toLoc rfl).inv.toNatTrans.app (pobj x₂)) ≫
          eqToHom (congrArg (fun q : W ⟶ T =>
              (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂)) h22) ≫
          (atlasBetaHom A ψ (ce x₂) (cα x₂).hom π₂' ≫
            (((Cat.Hom.toNatIso (ψ.naturality π₂'.op.toLoc)).app
                (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩)).hom ≫
              (𝒴.X.toSchPseudofunctor.map π₂'.op.toLoc).toFunctor.map (cα x₂).inv ≫
              (𝒴.X.toSchPseudofunctor.mapComp' (ce x₂).op.toLoc π₂'.op.toLoc
                (π₂' ≫ ce x₂).op.toLoc rfl).inv.toNatTrans.app (pobj x₂))) := by
            simp only [Category.assoc]
         _ = (((Cat.Hom.toNatIso (ψ.naturality π₂.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩)).hom ≫
            (𝒴.X.toSchPseudofunctor.map π₂.op.toLoc).toFunctor.map (cα x₂).inv ≫
            (𝒴.X.toSchPseudofunctor.mapComp' (ce x₂).op.toLoc π₂.op.toLoc
              (π₂ ≫ ce x₂).op.toLoc rfl).inv.toNatTrans.app (pobj x₂)) ≫
          eqToHom (congrArg (fun q : W ⟶ T =>
            (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂)) h22) := by
            have h := congrArg (fun m =>
              (((Cat.Hom.toNatIso (ψ.naturality π₂.op.toLoc)).app
                  (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩)).hom ≫
                (𝒴.X.toSchPseudofunctor.map π₂.op.toLoc).toFunctor.map (cα x₂).inv ≫
                (𝒴.X.toSchPseudofunctor.mapComp' (ce x₂).op.toLoc π₂.op.toLoc
                  (π₂ ≫ ce x₂).op.toLoc rfl).inv.toNatTrans.app (pobj x₂)) ≫
              eqToHom (congrArg (fun q : W ⟶ T =>
                (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂)) h22) ≫ m)
              (hBG x₂ π₂')
            simpa [Category.assoc] using h
  have hG2 : (θ (atlasLiftIso A (ce x₂) (cε x₂) π₂ π₂' h22)).inv ≫
        (((Cat.Hom.toNatIso (ψ.naturality π₂.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩)).hom ≫
          (𝒴.X.toSchPseudofunctor.map π₂.op.toLoc).toFunctor.map (cα x₂).inv ≫
          (𝒴.X.toSchPseudofunctor.mapComp' (ce x₂).op.toLoc π₂.op.toLoc
            (π₂ ≫ ce x₂).op.toLoc rfl).inv.toNatTrans.app (pobj x₂)) =
      (((Cat.Hom.toNatIso (ψ.naturality π₂'.op.toLoc)).app
          (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩)).hom ≫
        (𝒴.X.toSchPseudofunctor.map π₂'.op.toLoc).toFunctor.map (cα x₂).inv ≫
        (𝒴.X.toSchPseudofunctor.mapComp' (ce x₂).op.toLoc π₂'.op.toLoc
          (π₂' ≫ ce x₂).op.toLoc rfl).inv.toNatTrans.app (pobj x₂)) ≫
        eqToHom (congrArg (fun q : W ⟶ T =>
          (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂)) h22.symm) := by
    have h := congrArg (fun m =>
      (θ (atlasLiftIso A (ce x₂) (cε x₂) π₂ π₂' h22)).inv ≫ m ≫
        eqToHom (congrArg (fun q : W ⟶ T =>
          (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂)) h22.symm)) hmid
    simp only [← Category.assoc] at h
    rw [Iso.inv_hom_id, Category.id_comp] at h
    rw [Category.assoc _ (eqToHom (congrArg (fun q : W ⟶ T =>
            (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂)) h22))
        (eqToHom (congrArg (fun q : W ⟶ T =>
            (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂)) h22.symm)),
      heq22, Category.comp_id] at h
    simpa only [Category.assoc] using h.symm
  have hGrel : (θ (atlasLiftIso A (ce x₂) (cε x₂) π₂ π₂' h22)).inv ≫
        (((Cat.Hom.toNatIso (ψ.naturality π₂.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩)).hom ≫
          (𝒴.X.toSchPseudofunctor.map π₂.op.toLoc).toFunctor.map (cα x₂).inv ≫
          (𝒴.X.toSchPseudofunctor.mapComp' (ce x₂).op.toLoc π₂.op.toLoc
            (π₂ ≫ ce x₂).op.toLoc rfl).inv.toNatTrans.app (pobj x₂)) ≫
        eqToHom (congrArg (fun q : W ⟶ T =>
          (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂)) hW.symm) =
      (((Cat.Hom.toNatIso (ψ.naturality π₂'.op.toLoc)).app
          (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩)).hom ≫
        (𝒴.X.toSchPseudofunctor.map π₂'.op.toLoc).toFunctor.map (cα x₂).inv ≫
        (𝒴.X.toSchPseudofunctor.mapComp' (ce x₂).op.toLoc π₂'.op.toLoc
          (π₂' ≫ ce x₂).op.toLoc rfl).inv.toNatTrans.app (pobj x₂)) ≫
        eqToHom (congrArg (fun q : W ⟶ T =>
          (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂)) hW'.symm) ≫
        eqToHom (congrArg (fun q : W ⟶ T =>
          (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂)) h₁₁.symm) := by
    calc (θ (atlasLiftIso A (ce x₂) (cε x₂) π₂ π₂' h22)).inv ≫
          (((Cat.Hom.toNatIso (ψ.naturality π₂.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩)).hom ≫
            (𝒴.X.toSchPseudofunctor.map π₂.op.toLoc).toFunctor.map (cα x₂).inv ≫
            (𝒴.X.toSchPseudofunctor.mapComp' (ce x₂).op.toLoc π₂.op.toLoc
              (π₂ ≫ ce x₂).op.toLoc rfl).inv.toNatTrans.app (pobj x₂)) ≫
          eqToHom (congrArg (fun q : W ⟶ T =>
            (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂)) hW.symm) =
        ((θ (atlasLiftIso A (ce x₂) (cε x₂) π₂ π₂' h22)).inv ≫
          (((Cat.Hom.toNatIso (ψ.naturality π₂.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩)).hom ≫
            (𝒴.X.toSchPseudofunctor.map π₂.op.toLoc).toFunctor.map (cα x₂).inv ≫
            (𝒴.X.toSchPseudofunctor.mapComp' (ce x₂).op.toLoc π₂.op.toLoc
              (π₂ ≫ ce x₂).op.toLoc rfl).inv.toNatTrans.app (pobj x₂))) ≫
          eqToHom (congrArg (fun q : W ⟶ T =>
            (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂)) hW.symm) :=
        (Category.assoc _ _ _).symm
      _ = ((((Cat.Hom.toNatIso (ψ.naturality π₂'.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩)).hom ≫
            (𝒴.X.toSchPseudofunctor.map π₂'.op.toLoc).toFunctor.map (cα x₂).inv ≫
            (𝒴.X.toSchPseudofunctor.mapComp' (ce x₂).op.toLoc π₂'.op.toLoc
              (π₂' ≫ ce x₂).op.toLoc rfl).inv.toNatTrans.app (pobj x₂)) ≫
            eqToHom (congrArg (fun q : W ⟶ T =>
              (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂)) h22.symm)) ≫
          eqToHom (congrArg (fun q : W ⟶ T =>
            (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂)) hW.symm) := by
        rw [hG2]
      _ = (((Cat.Hom.toNatIso (ψ.naturality π₂'.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩)).hom ≫
            (𝒴.X.toSchPseudofunctor.map π₂'.op.toLoc).toFunctor.map (cα x₂).inv ≫
            (𝒴.X.toSchPseudofunctor.mapComp' (ce x₂).op.toLoc π₂'.op.toLoc
              (π₂' ≫ ce x₂).op.toLoc rfl).inv.toNatTrans.app (pobj x₂)) ≫
          (eqToHom (congrArg (fun q : W ⟶ T =>
              (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂)) h22.symm) ≫
            eqToHom (congrArg (fun q : W ⟶ T =>
              (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂)) hW.symm)) :=
        Category.assoc _ _ _
      _ = (((Cat.Hom.toNatIso (ψ.naturality π₂'.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩)).hom ≫
            (𝒴.X.toSchPseudofunctor.map π₂'.op.toLoc).toFunctor.map (cα x₂).inv ≫
            (𝒴.X.toSchPseudofunctor.mapComp' (ce x₂).op.toLoc π₂'.op.toLoc
              (π₂' ≫ ce x₂).op.toLoc rfl).inv.toNatTrans.app (pobj x₂)) ≫
          (eqToHom (congrArg (fun q : W ⟶ T =>
              (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂)) hW'.symm) ≫
            eqToHom (congrArg (fun q : W ⟶ T =>
              (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂)) h₁₁.symm)) := by
        rw [heq2]
  have hθC : (θ (atlasCompareIso A (cε x₁) (cε x₂) π₁ π₂
        (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            (ce x₁).op.toLoc π₁.op.toLoc (π₁ ≫ ce x₁).op.toLoc rfl)).app x₁).symm ≪≫
          eqToIso (congrArg (fun q : W ⟶ T =>
            (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₁) hW) ≪≫
          (𝒳.X.toSchPseudofunctor.map (π₂ ≫ ce x₂).op.toLoc).toFunctor.mapIso
            (asIso φ) ≪≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            (ce x₂).op.toLoc π₂.op.toLoc (π₂ ≫ ce x₂).op.toLoc rfl)).app x₂)))).hom =
      (θ (atlasLiftIso A (ce x₁) (cε x₁) π₁ π₁' h₁₁)).hom ≫
        (θ (atlasCompareIso A (cε x₁) (cε x₂) π₁' π₂'
          (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce x₁).op.toLoc π₁'.op.toLoc (π₁' ≫ ce x₁).op.toLoc rfl)).app x₁).symm ≪≫
            eqToIso (congrArg (fun q : W ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₁) hW') ≪≫
            (𝒳.X.toSchPseudofunctor.map (π₂' ≫ ce x₂).op.toLoc).toFunctor.mapIso
              (asIso φ) ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce x₂).op.toLoc π₂'.op.toLoc (π₂' ≫ ce x₂).op.toLoc rfl)).app x₂)))).hom ≫
        (θ (atlasLiftIso A (ce x₂) (cε x₂) π₂ π₂' h22)).inv := by
    rw [hcompare φ π₁ π₁' π₂ π₂' hW hW' h₁₁, hθcoc, hθcoc]
    simp [Iso.trans_hom, hθsymm_hom]
  rw [hθC]
  simp only [Category.assoc]
  rw [← Category.assoc (atlasBetaHom A ψ (ce x₁) (cα x₁).hom π₁)
    (θ (atlasLiftIso A (ce x₁) (cε x₁) π₁ π₁' h₁₁)).hom]
  rw [hd1]
  simp only [Category.assoc]
  have h := congrArg (fun m => eqToHom (congrArg (fun q : W ⟶ T =>
        (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₁)) h₁₁) ≫
      atlasBetaHom A ψ (ce x₁) (cα x₁).hom π₁' ≫
      (θ (atlasCompareIso A (cε x₁) (cε x₂) π₁' π₂'
        (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            (ce x₁).op.toLoc π₁'.op.toLoc (π₁' ≫ ce x₁).op.toLoc rfl)).app x₁).symm ≪≫
          eqToIso (congrArg (fun q : W ⟶ T =>
            (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₁) hW') ≪≫
          (𝒳.X.toSchPseudofunctor.map (π₂' ≫ ce x₂).op.toLoc).toFunctor.mapIso
            (asIso φ) ≪≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            (ce x₂).op.toLoc π₂'.op.toLoc (π₂' ≫ ce x₂).op.toLoc rfl)).app x₂)))).hom ≫ m) hGrel
  simpa [Category.assoc] using h

end HodgeAtoms.Stack.StacksBridge
