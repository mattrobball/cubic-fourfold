module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic.api
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.lift_iso
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.compare_iso
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.beta_hom
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.map_data_pullback_beta
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.map_data_pullback_theta
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.map_data_pullback_inv
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.map_data_pullback_eq
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.beta_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.compare_iso.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.StacksBridge

universe u w


/-- Pullback stability of the composite defining the descended morphism in
`def.stack_layer.stacks_bridge.stack_morphism_descent.map_data`: pulling the composite back
along `v` (with the two cover maps composed with `v`) gives the same composite for the
composed cover maps, up to the transport along `gf`. Step of
`def.stack_layer.stacks_bridge.stack_morphism_descent.map_data`. -/
@[blueprint "def.stack_layer.stacks_bridge.stack_morphism_descent.map_data_pullback"]
theorem atlasDescentMap_pullback {S : Scheme.{u}} {𝒳 𝒴 : StackOver S}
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
    (φ : x₁ ⟶ x₂) {W₀ W : Scheme.{u}} (v : W ⟶ W₀)
    (π₁ : W₀ ⟶ cov x₁) (π₂ : W₀ ⟶ cov x₂) (hW₀ : π₁ ≫ ce x₁ = π₂ ≫ ce x₂)
    {gf : W ⟶ T} (hgf₁ : v ≫ (π₁ ≫ ce x₁) = gf) (hgf₂ : v ≫ (π₁ ≫ ce x₁) = gf) :
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom
        (atlasBetaHom A ψ (ce x₁) (cα x₁).hom π₁ ≫
          (θ (atlasCompareIso A (cε x₁) (cε x₂) π₁ π₂
            (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                (ce x₁).op.toLoc π₁.op.toLoc (π₁ ≫ ce x₁).op.toLoc rfl)).app x₁).symm ≪≫
              eqToIso (congrArg (fun q : W₀ ⟶ T =>
                (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₁) hW₀) ≪≫
              (𝒳.X.toSchPseudofunctor.map (π₂ ≫ ce x₂).op.toLoc).toFunctor.mapIso
                (asIso φ) ≪≫
              ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                (ce x₂).op.toLoc π₂.op.toLoc (π₂ ≫ ce x₂).op.toLoc rfl)).app x₂)))).hom ≫
          (((Cat.Hom.toNatIso (ψ.naturality π₂.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩)).hom ≫
            (𝒴.X.toSchPseudofunctor.map π₂.op.toLoc).toFunctor.map (cα x₂).inv ≫
            (𝒴.X.toSchPseudofunctor.mapComp' (ce x₂).op.toLoc π₂.op.toLoc
              (π₂ ≫ ce x₂).op.toLoc rfl).inv.toNatTrans.app (pobj x₂)) ≫
          eqToHom (congrArg (fun q : W₀ ⟶ T =>
            (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂)) hW₀.symm))
        v gf gf hgf₁ hgf₂ =
      eqToHom (congrArg (fun q : W ⟶ T =>
          (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₁))
        (hgf₁.symm.trans (Category.assoc v π₁ (ce x₁)).symm)) ≫
      (atlasBetaHom A ψ (ce x₁) (cα x₁).hom (v ≫ π₁) ≫
        (θ (atlasCompareIso A (cε x₁) (cε x₂) (v ≫ π₁) (v ≫ π₂)
          (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce x₁).op.toLoc (v ≫ π₁).op.toLoc ((v ≫ π₁) ≫ ce x₁).op.toLoc rfl)).app x₁).symm ≪≫
            eqToIso (congrArg (fun q : W ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₁)
              (by rw [Category.assoc, Category.assoc, hW₀])) ≪≫
            (𝒳.X.toSchPseudofunctor.map ((v ≫ π₂) ≫ ce x₂).op.toLoc).toFunctor.mapIso
              (asIso φ) ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce x₂).op.toLoc (v ≫ π₂).op.toLoc ((v ≫ π₂) ≫ ce x₂).op.toLoc rfl)).app x₂)))).hom ≫
        (((Cat.Hom.toNatIso (ψ.naturality (v ≫ π₂).op.toLoc)).app
            (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩)).hom ≫
          (𝒴.X.toSchPseudofunctor.map (v ≫ π₂).op.toLoc).toFunctor.map (cα x₂).inv ≫
          (𝒴.X.toSchPseudofunctor.mapComp' (ce x₂).op.toLoc (v ≫ π₂).op.toLoc
            ((v ≫ π₂) ≫ ce x₂).op.toLoc rfl).inv.toNatTrans.app (pobj x₂)) ≫
        eqToHom (congrArg (fun q : W ⟶ T =>
          (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂))
          (by rw [Category.assoc, Category.assoc, hW₀] : (v ≫ π₁) ≫ ce x₁ = (v ≫ π₂) ≫ ce x₂).symm)) ≫
      eqToHom (congrArg (fun q : W ⟶ T =>
          (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂))
        ((Category.assoc v π₁ (ce x₁)).trans hgf₂)) := by
  have eqToHom_self : ∀ {W : Scheme.{u}}
      {Y : 𝒴.X.toSchPseudofunctor.obj (.mk (op W))} (h : Y = Y), eqToHom h = 𝟙 Y := by
    intro W Y h
    cases h
    rfl
  have ptEq₁ : ((schemeStack A.U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
        (((schemeStack A.U).toSchPseudofunctor.map π₁.op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (cov x₁ ⟶ A.U)) from ⟨⟨cs x₁⟩⟩)) =
      ((schemeStack A.U).toSchPseudofunctor.map (v ≫ π₁).op.toLoc).toFunctor.obj
        (show ULift.{u + 1} (Discrete (cov x₁ ⟶ A.U)) from ⟨⟨cs x₁⟩⟩) := by
    exact ULift.ext (Discrete.ext (Category.assoc v π₁ (cs x₁)).symm)
  have ptEq₂ : ((schemeStack A.U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
        (((schemeStack A.U).toSchPseudofunctor.map π₂.op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩)) =
      ((schemeStack A.U).toSchPseudofunctor.map (v ≫ π₂).op.toLoc).toFunctor.obj
        (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩) := by
    exact ULift.ext (Discrete.ext (Category.assoc v π₂ (cs x₂)).symm)
  have hB := atlasDescentBeta_pullback A ψ pobj cov ce cs cα v π₁ hgf₁ ptEq₁
  have hΘ := atlasDescentTheta_pullback A ψ θ hθnat hθcoc cov ce cs cε φ v π₁ π₂ hW₀ ptEq₁ ptEq₂
  have hI := atlasDescentInv_pullback A ψ pobj cov ce cs cα v π₂ ptEq₂
  have hE := atlasDescentEq_pullback pobj cov ce v π₁ π₂ hW₀ hgf₁ hgf₂
  calc Pseudofunctor.LocallyDiscreteOpToCat.pullHom
          (atlasBetaHom A ψ (ce x₁) (cα x₁).hom π₁ ≫
            (θ (atlasCompareIso A (cε x₁) (cε x₂) π₁ π₂
              (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (ce x₁).op.toLoc π₁.op.toLoc (π₁ ≫ ce x₁).op.toLoc rfl)).app x₁).symm ≪≫
                eqToIso (congrArg (fun q : W₀ ⟶ T =>
                  (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₁) hW₀) ≪≫
                (𝒳.X.toSchPseudofunctor.map (π₂ ≫ ce x₂).op.toLoc).toFunctor.mapIso
                  (asIso φ) ≪≫
                ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (ce x₂).op.toLoc π₂.op.toLoc (π₂ ≫ ce x₂).op.toLoc rfl)).app x₂)))).hom ≫
            (((Cat.Hom.toNatIso (ψ.naturality π₂.op.toLoc)).app
                (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩)).hom ≫
              (𝒴.X.toSchPseudofunctor.map π₂.op.toLoc).toFunctor.map (cα x₂).inv ≫
              (𝒴.X.toSchPseudofunctor.mapComp' (ce x₂).op.toLoc π₂.op.toLoc
                (π₂ ≫ ce x₂).op.toLoc rfl).inv.toNatTrans.app (pobj x₂)) ≫
            eqToHom (congrArg (fun q : W₀ ⟶ T =>
              (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂)) hW₀.symm))
          v gf gf hgf₁ hgf₂ =
        ((𝒴.X.toSchPseudofunctor.mapComp' (π₁ ≫ ce x₁).op.toLoc v.op.toLoc
            gf.op.toLoc (congrArg Quiver.Hom.toLoc (congrArg Opposite.op hgf₁))).hom.toNatTrans.app (pobj x₁) ≫
          (𝒴.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
            (atlasBetaHom A ψ (ce x₁) (cα x₁).hom π₁) ≫
          ((Cat.Hom.toNatIso (ψ.naturality v.op.toLoc)).app
            (((schemeStack A.U).toSchPseudofunctor.map π₁.op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (cov x₁ ⟶ A.U)) from ⟨⟨cs x₁⟩⟩))).inv ≫
          eqToHom (congrArg (fun a => (ψ.app (.mk (op W))).toFunctor.obj a) ptEq₁)) ≫
        (eqToHom (congrArg (fun a => (ψ.app (.mk (op W))).toFunctor.obj a) ptEq₁).symm ≫
          ((Cat.Hom.toNatIso (ψ.naturality v.op.toLoc)).app
            (((schemeStack A.U).toSchPseudofunctor.map π₁.op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (cov x₁ ⟶ A.U)) from ⟨⟨cs x₁⟩⟩))).hom ≫
          (𝒴.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
            ((θ (atlasCompareIso A (cε x₁) (cε x₂) π₁ π₂
              (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (ce x₁).op.toLoc π₁.op.toLoc (π₁ ≫ ce x₁).op.toLoc rfl)).app x₁).symm ≪≫
                eqToIso (congrArg (fun q : W₀ ⟶ T =>
                  (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₁) hW₀) ≪≫
                (𝒳.X.toSchPseudofunctor.map (π₂ ≫ ce x₂).op.toLoc).toFunctor.mapIso
                  (asIso φ) ≪≫
                ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (ce x₂).op.toLoc π₂.op.toLoc (π₂ ≫ ce x₂).op.toLoc rfl)).app x₂)))).hom) ≫
          ((Cat.Hom.toNatIso (ψ.naturality v.op.toLoc)).app
            (((schemeStack A.U).toSchPseudofunctor.map π₂.op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩))).inv ≫
          eqToHom (congrArg (fun a => (ψ.app (.mk (op W))).toFunctor.obj a) ptEq₂)) ≫
        (eqToHom (congrArg (fun a => (ψ.app (.mk (op W))).toFunctor.obj a) ptEq₂).symm ≫
          ((Cat.Hom.toNatIso (ψ.naturality v.op.toLoc)).app
            (((schemeStack A.U).toSchPseudofunctor.map π₂.op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩))).hom ≫
          (𝒴.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
            (((Cat.Hom.toNatIso (ψ.naturality π₂.op.toLoc)).app
                (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩)).hom ≫
              (𝒴.X.toSchPseudofunctor.map π₂.op.toLoc).toFunctor.map (cα x₂).inv ≫
              (𝒴.X.toSchPseudofunctor.mapComp' (ce x₂).op.toLoc π₂.op.toLoc
                (π₂ ≫ ce x₂).op.toLoc rfl).inv.toNatTrans.app (pobj x₂)) ≫
          (𝒴.X.toSchPseudofunctor.mapComp' (π₂ ≫ ce x₂).op.toLoc v.op.toLoc
            (v ≫ (π₂ ≫ ce x₂)).op.toLoc rfl).inv.toNatTrans.app (pobj x₂) ≫
          eqToHom (congrArg (fun q : W ⟶ T =>
            (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂))
            (Category.assoc v π₂ (ce x₂)).symm)) ≫
        (eqToHom (congrArg (fun q : W ⟶ T =>
            (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂))
            (Category.assoc v π₂ (ce x₂))) ≫
          (𝒴.X.toSchPseudofunctor.mapComp' (π₂ ≫ ce x₂).op.toLoc v.op.toLoc
            (v ≫ (π₂ ≫ ce x₂)).op.toLoc rfl).hom.toNatTrans.app (pobj x₂) ≫
          (𝒴.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
            (eqToHom (congrArg (fun q : W₀ ⟶ T =>
              (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂)) hW₀.symm)) ≫
          (𝒴.X.toSchPseudofunctor.mapComp' (π₁ ≫ ce x₁).op.toLoc v.op.toLoc
            gf.op.toLoc (congrArg Quiver.Hom.toLoc (congrArg Opposite.op hgf₁))).inv.toNatTrans.app (pobj x₂)) := by
        simp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom, Functor.map_comp, Category.assoc,
          eqToHom_trans_assoc, eqToHom_self, Iso.inv_hom_id_assoc,
          Cat.Hom.inv_hom_id_toNatTrans_app_assoc, Category.id_comp]
    _ = eqToHom (congrArg (fun q : W ⟶ T =>
            (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₁))
          (hgf₁.symm.trans (Category.assoc v π₁ (ce x₁)).symm)) ≫
        (atlasBetaHom A ψ (ce x₁) (cα x₁).hom (v ≫ π₁) ≫
          (θ (atlasCompareIso A (cε x₁) (cε x₂) (v ≫ π₁) (v ≫ π₂)
            (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                (ce x₁).op.toLoc (v ≫ π₁).op.toLoc ((v ≫ π₁) ≫ ce x₁).op.toLoc rfl)).app x₁).symm ≪≫
              eqToIso (congrArg (fun q : W ⟶ T =>
                (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₁)
                (by rw [Category.assoc, Category.assoc, hW₀])) ≪≫
              (𝒳.X.toSchPseudofunctor.map ((v ≫ π₂) ≫ ce x₂).op.toLoc).toFunctor.mapIso
                (asIso φ) ≪≫
              ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                (ce x₂).op.toLoc (v ≫ π₂).op.toLoc ((v ≫ π₂) ≫ ce x₂).op.toLoc rfl)).app x₂)))).hom ≫
          (((Cat.Hom.toNatIso (ψ.naturality (v ≫ π₂).op.toLoc)).app
              (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩)).hom ≫
            (𝒴.X.toSchPseudofunctor.map (v ≫ π₂).op.toLoc).toFunctor.map (cα x₂).inv ≫
            (𝒴.X.toSchPseudofunctor.mapComp' (ce x₂).op.toLoc (v ≫ π₂).op.toLoc
              ((v ≫ π₂) ≫ ce x₂).op.toLoc rfl).inv.toNatTrans.app (pobj x₂)) ≫
          eqToHom (congrArg (fun q : W ⟶ T =>
            (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂))
            (by rw [Category.assoc, Category.assoc, hW₀] : (v ≫ π₁) ≫ ce x₁ = (v ≫ π₂) ≫ ce x₂).symm)) ≫
        eqToHom (congrArg (fun q : W ⟶ T =>
          (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂))
          ((Category.assoc v π₁ (ce x₁)).trans hgf₂)) := by
        rw [hB, hΘ, hI, hE]
        simp only [Category.assoc]

end HodgeAtoms.Stack.StacksBridge
