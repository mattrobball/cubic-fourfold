module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic.api
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.compare_iso
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.compare_iso.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.StacksBridge

universe u w


/-- Pullback of the middle factor in
`def.stack_layer.stacks_bridge.stack_morphism_descent.map_data_pullback` along `v`:
conjugating the pullback along `v` of `θ` of the comparison isomorphism for `π₁, π₂` by the
`ψ`-naturality components along `v` (and the transports identifying the atlas points over `W`)
gives `θ` of the comparison isomorphism for `v ≫ π₁, v ≫ π₂`. Step of
`def.stack_layer.stacks_bridge.stack_morphism_descent.map_data_pullback`. -/
@[blueprint "def.stack_layer.stacks_bridge.stack_morphism_descent.map_data_pullback_theta"]
theorem atlasDescentTheta_pullback {S : Scheme.{u}} {𝒳 𝒴 : StackOver S}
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
    {T : Scheme.{u}} {x₁ x₂ : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))}
    (φ : x₁ ⟶ x₂) {W₀ W : Scheme.{u}} (v : W ⟶ W₀)
    (π₁ : W₀ ⟶ cov x₁) (π₂ : W₀ ⟶ cov x₂) (hW₀ : π₁ ≫ ce x₁ = π₂ ≫ ce x₂)
    (ptEq₁ : ((schemeStack A.U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
        (((schemeStack A.U).toSchPseudofunctor.map π₁.op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (cov x₁ ⟶ A.U)) from ⟨⟨cs x₁⟩⟩)) =
      ((schemeStack A.U).toSchPseudofunctor.map (v ≫ π₁).op.toLoc).toFunctor.obj
        (show ULift.{u + 1} (Discrete (cov x₁ ⟶ A.U)) from ⟨⟨cs x₁⟩⟩))
    (ptEq₂ : ((schemeStack A.U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
        (((schemeStack A.U).toSchPseudofunctor.map π₂.op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩)) =
      ((schemeStack A.U).toSchPseudofunctor.map (v ≫ π₂).op.toLoc).toFunctor.obj
        (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩)) :
    eqToHom (congrArg (fun a => (ψ.app (.mk (op W))).toFunctor.obj a) ptEq₁).symm ≫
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
        eqToHom (congrArg (fun a => (ψ.app (.mk (op W))).toFunctor.obj a) ptEq₂) =
      (θ (atlasCompareIso A (cε x₁) (cε x₂) (v ≫ π₁) (v ≫ π₂)
          (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce x₁).op.toLoc (v ≫ π₁).op.toLoc ((v ≫ π₁) ≫ ce x₁).op.toLoc rfl)).app x₁).symm ≪≫
            eqToIso (congrArg (fun q : W ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₁)
              (by rw [Category.assoc, Category.assoc, hW₀])) ≪≫
            (𝒳.X.toSchPseudofunctor.map ((v ≫ π₂) ≫ ce x₂).op.toLoc).toFunctor.mapIso
              (asIso φ) ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce x₂).op.toLoc (v ≫ π₂).op.toLoc ((v ≫ π₂) ≫ ce x₂).op.toLoc rfl)).app x₂)))).hom := by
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
  have hθeq : ∀ {T : Scheme.{u}}
      {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))} (h : a = b),
      θ (eqToIso (congrArg (A.map.app (.mk (op T))).toFunctor.obj h)) =
        eqToIso (congrArg (ψ.app (.mk (op T))).toFunctor.obj h) := by
    intro T a b h
    subst h
    apply Iso.ext
    simp only [eqToIso_refl, Iso.refl_hom]
    exact hθrefl
  have hcompare : atlasCompareIso A (cε x₁) (cε x₂) (v ≫ π₁) (v ≫ π₂)
        (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            (ce x₁).op.toLoc (v ≫ π₁).op.toLoc ((v ≫ π₁) ≫ ce x₁).op.toLoc rfl)).app x₁).symm ≪≫
          eqToIso (congrArg (fun q : W ⟶ T =>
            (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₁)
            (by rw [Category.assoc, Category.assoc, hW₀])) ≪≫
          (𝒳.X.toSchPseudofunctor.map ((v ≫ π₂) ≫ ce x₂).op.toLoc).toFunctor.mapIso
            (asIso φ) ≪≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            (ce x₂).op.toLoc (v ≫ π₂).op.toLoc ((v ≫ π₂) ≫ ce x₂).op.toLoc rfl)).app x₂)) =
      (eqToIso (congrArg (A.map.app (.mk (op W))).toFunctor.obj ptEq₁)).symm ≪≫
        (((Cat.Hom.toNatIso (A.map.naturality v.op.toLoc)).app
            (((schemeStack A.U).toSchPseudofunctor.map π₁.op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (cov x₁ ⟶ A.U)) from ⟨⟨cs x₁⟩⟩))) ≪≫
          (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.mapIso
            (atlasCompareIso A (cε x₁) (cε x₂) π₁ π₂
              (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (ce x₁).op.toLoc π₁.op.toLoc (π₁ ≫ ce x₁).op.toLoc rfl)).app x₁).symm ≪≫
                eqToIso (congrArg (fun q : W₀ ⟶ T =>
                  (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₁) hW₀) ≪≫
                (𝒳.X.toSchPseudofunctor.map (π₂ ≫ ce x₂).op.toLoc).toFunctor.mapIso
                  (asIso φ) ≪≫
                ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (ce x₂).op.toLoc π₂.op.toLoc (π₂ ≫ ce x₂).op.toLoc rfl)).app x₂))) ≪≫
          ((Cat.Hom.toNatIso (A.map.naturality v.op.toLoc)).app
            (((schemeStack A.U).toSchPseudofunctor.map π₂.op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩))).symm) ≪≫
        eqToIso (congrArg (A.map.app (.mk (op W))).toFunctor.obj ptEq₂) := by
    have hS1 : ((schemeStack A.U).toSchPseudofunctor.mapComp' π₁.op.toLoc v.op.toLoc
          (v ≫ π₁).op.toLoc rfl).hom.toNatTrans.app
        (show ULift.{u + 1} (Discrete (cov x₁ ⟶ A.U)) from ⟨⟨cs x₁⟩⟩) =
      eqToHom ptEq₁.symm := Discrete.hom_eq
    have hS2 : ((schemeStack A.U).toSchPseudofunctor.mapComp' π₂.op.toLoc v.op.toLoc
          (v ≫ π₂).op.toLoc rfl).hom.toNatTrans.app
        (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩) =
      eqToHom ptEq₂.symm := Discrete.hom_eq
    have hA1 : ((Cat.Hom.toNatIso (A.map.naturality (v ≫ π₁).op.toLoc)).app
          (show ULift.{u + 1} (Discrete (cov x₁ ⟶ A.U)) from ⟨⟨cs x₁⟩⟩)).hom =
        eqToHom (congrArg (A.map.app (.mk (op W))).toFunctor.obj ptEq₁.symm) ≫
          ((Cat.Hom.toNatIso (A.map.naturality v.op.toLoc)).app
            (((schemeStack A.U).toSchPseudofunctor.map π₁.op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (cov x₁ ⟶ A.U)) from ⟨⟨cs x₁⟩⟩))).hom ≫
          (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
            (((Cat.Hom.toNatIso (A.map.naturality π₁.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (cov x₁ ⟶ A.U)) from ⟨⟨cs x₁⟩⟩)).hom) ≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₁.op.toLoc v.op.toLoc
            (v ≫ π₁).op.toLoc rfl)).app
            ((A.map.app (.mk (op (cov x₁)))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (cov x₁ ⟶ A.U)) from ⟨⟨cs x₁⟩⟩))).inv := by
      have h := Pseudofunctor.StrongTrans.naturality_comp'_hom_app A.map π₁.op.toLoc
        v.op.toLoc (v ≫ π₁).op.toLoc rfl
        (show ULift.{u + 1} (Discrete (cov x₁ ⟶ A.U)) from ⟨⟨cs x₁⟩⟩)
      rw [hS1, eqToHom_map] at h
      exact h
    have hA2 : ((Cat.Hom.toNatIso (A.map.naturality (v ≫ π₂).op.toLoc)).app
          (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩)).hom =
        eqToHom (congrArg (A.map.app (.mk (op W))).toFunctor.obj ptEq₂.symm) ≫
          ((Cat.Hom.toNatIso (A.map.naturality v.op.toLoc)).app
            (((schemeStack A.U).toSchPseudofunctor.map π₂.op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩))).hom ≫
          (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
            (((Cat.Hom.toNatIso (A.map.naturality π₂.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩)).hom) ≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₂.op.toLoc v.op.toLoc
            (v ≫ π₂).op.toLoc rfl)).app
            ((A.map.app (.mk (op (cov x₂)))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩))).inv := by
      have h := Pseudofunctor.StrongTrans.naturality_comp'_hom_app A.map π₂.op.toLoc
        v.op.toLoc (v ≫ π₂).op.toLoc rfl
        (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩)
      rw [hS2, eqToHom_map] at h
      exact h
    have hA2inv : ((Cat.Hom.toNatIso (A.map.naturality (v ≫ π₂).op.toLoc)).app
          (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩)).inv =
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₂.op.toLoc v.op.toLoc
            (v ≫ π₂).op.toLoc rfl)).app
            ((A.map.app (.mk (op (cov x₂)))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩))).hom ≫
          (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
            (((Cat.Hom.toNatIso (A.map.naturality π₂.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩)).inv) ≫
          ((Cat.Hom.toNatIso (A.map.naturality v.op.toLoc)).app
            (((schemeStack A.U).toSchPseudofunctor.map π₂.op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩))).inv ≫
          eqToHom (congrArg (A.map.app (.mk (op W))).toFunctor.obj ptEq₂) := by
      have hA2iso : (Cat.Hom.toNatIso (A.map.naturality (v ≫ π₂).op.toLoc)).app
            (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩) =
          eqToIso (congrArg (A.map.app (.mk (op W))).toFunctor.obj ptEq₂.symm) ≪≫
            ((Cat.Hom.toNatIso (A.map.naturality v.op.toLoc)).app
              (((schemeStack A.U).toSchPseudofunctor.map π₂.op.toLoc).toFunctor.obj
                (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩))) ≪≫
            (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.mapIso
              ((Cat.Hom.toNatIso (A.map.naturality π₂.op.toLoc)).app
                (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩)) ≪≫
            (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₂.op.toLoc v.op.toLoc
              (v ≫ π₂).op.toLoc rfl)).app
              ((A.map.app (.mk (op (cov x₂)))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩))).symm) := by
        apply Iso.ext
        simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, CategoryTheory.Functor.mapIso_hom]
        exact hA2
      have h := congrArg Iso.inv hA2iso
      simp only [Iso.trans_inv, Iso.symm_inv, CategoryTheory.Functor.mapIso_inv, eqToIso.inv] at h
      simpa only [Category.assoc] using h
    have hXε1 : ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₁.op.toLoc v.op.toLoc
            (v ≫ π₁).op.toLoc rfl)).app
            ((A.map.app (.mk (op (cov x₁)))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (cov x₁ ⟶ A.U)) from ⟨⟨cs x₁⟩⟩))).inv ≫
          (𝒳.X.toSchPseudofunctor.map (v ≫ π₁).op.toLoc).toFunctor.map (cε x₁).hom =
        (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
            ((𝒳.X.toSchPseudofunctor.map π₁.op.toLoc).toFunctor.map (cε x₁).hom) ≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₁.op.toLoc v.op.toLoc
            (v ≫ π₁).op.toLoc rfl)).app
            ((𝒳.X.toSchPseudofunctor.map (ce x₁).op.toLoc).toFunctor.obj x₁)).inv := by
      have hn : (𝒳.X.toSchPseudofunctor.map (v ≫ π₁).op.toLoc).toFunctor.map (cε x₁).hom ≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₁.op.toLoc v.op.toLoc
              (v ≫ π₁).op.toLoc rfl)).app
              ((𝒳.X.toSchPseudofunctor.map (ce x₁).op.toLoc).toFunctor.obj x₁)).hom =
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₁.op.toLoc v.op.toLoc
              (v ≫ π₁).op.toLoc rfl)).app
              ((A.map.app (.mk (op (cov x₁)))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (cov x₁ ⟶ A.U)) from ⟨⟨cs x₁⟩⟩))).hom ≫
            (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
              ((𝒳.X.toSchPseudofunctor.map π₁.op.toLoc).toFunctor.map (cε x₁).hom) := by
        simp
      calc ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₁.op.toLoc v.op.toLoc
              (v ≫ π₁).op.toLoc rfl)).app
              ((A.map.app (.mk (op (cov x₁)))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (cov x₁ ⟶ A.U)) from ⟨⟨cs x₁⟩⟩))).inv ≫
            (𝒳.X.toSchPseudofunctor.map (v ≫ π₁).op.toLoc).toFunctor.map (cε x₁).hom
          = (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₁.op.toLoc v.op.toLoc
                (v ≫ π₁).op.toLoc rfl)).app
                ((A.map.app (.mk (op (cov x₁)))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (cov x₁ ⟶ A.U)) from ⟨⟨cs x₁⟩⟩))).inv ≫
              ((𝒳.X.toSchPseudofunctor.map (v ≫ π₁).op.toLoc).toFunctor.map (cε x₁).hom ≫
                ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₁.op.toLoc v.op.toLoc
                  (v ≫ π₁).op.toLoc rfl)).app
                  ((𝒳.X.toSchPseudofunctor.map (ce x₁).op.toLoc).toFunctor.obj x₁)).hom)) ≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₁.op.toLoc v.op.toLoc
              (v ≫ π₁).op.toLoc rfl)).app
              ((𝒳.X.toSchPseudofunctor.map (ce x₁).op.toLoc).toFunctor.obj x₁)).inv := by
            simp
        _ = (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₁.op.toLoc v.op.toLoc
                (v ≫ π₁).op.toLoc rfl)).app
                ((A.map.app (.mk (op (cov x₁)))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (cov x₁ ⟶ A.U)) from ⟨⟨cs x₁⟩⟩))).inv ≫
              (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₁.op.toLoc v.op.toLoc
                  (v ≫ π₁).op.toLoc rfl)).app
                  ((A.map.app (.mk (op (cov x₁)))).toFunctor.obj
                    (show ULift.{u + 1} (Discrete (cov x₁ ⟶ A.U)) from ⟨⟨cs x₁⟩⟩))).hom ≫
                (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
                  ((𝒳.X.toSchPseudofunctor.map π₁.op.toLoc).toFunctor.map (cε x₁).hom))) ≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₁.op.toLoc v.op.toLoc
              (v ≫ π₁).op.toLoc rfl)).app
              ((𝒳.X.toSchPseudofunctor.map (ce x₁).op.toLoc).toFunctor.obj x₁)).inv := by
            rw [hn]
        _ = (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
              ((𝒳.X.toSchPseudofunctor.map π₁.op.toLoc).toFunctor.map (cε x₁).hom) ≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₁.op.toLoc v.op.toLoc
              (v ≫ π₁).op.toLoc rfl)).app
              ((𝒳.X.toSchPseudofunctor.map (ce x₁).op.toLoc).toFunctor.obj x₁)).inv := by
            simp
    have hXε2 : (𝒳.X.toSchPseudofunctor.map (v ≫ π₂).op.toLoc).toFunctor.map (cε x₂).inv ≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₂.op.toLoc v.op.toLoc
            (v ≫ π₂).op.toLoc rfl)).app
            ((A.map.app (.mk (op (cov x₂)))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩))).hom =
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₂.op.toLoc v.op.toLoc
            (v ≫ π₂).op.toLoc rfl)).app
            ((𝒳.X.toSchPseudofunctor.map (ce x₂).op.toLoc).toFunctor.obj x₂)).hom ≫
          (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
            ((𝒳.X.toSchPseudofunctor.map π₂.op.toLoc).toFunctor.map (cε x₂).inv) := by
      simp
    have htriple1 : ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
          (ce x₁).op.toLoc (v ≫ π₁).op.toLoc ((v ≫ π₁) ≫ ce x₁).op.toLoc rfl)).app x₁).hom =
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            (π₁ ≫ ce x₁).op.toLoc v.op.toLoc ((v ≫ π₁) ≫ ce x₁).op.toLoc
            (by exact congrArg Quiver.Hom.toLoc (congrArg Opposite.op (Category.assoc v π₁ (ce x₁)).symm)))).app x₁).hom ≫
          (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
            (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce x₁).op.toLoc π₁.op.toLoc (π₁ ≫ ce x₁).op.toLoc rfl)).app x₁).hom) ≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₁.op.toLoc v.op.toLoc
            (v ≫ π₁).op.toLoc rfl)).app
            ((𝒳.X.toSchPseudofunctor.map (ce x₁).op.toLoc).toFunctor.obj x₁)).inv := by
      have h := Pseudofunctor.mapComp'₀₁₃_hom_app 𝒳.X.toSchPseudofunctor
        (ce x₁).op.toLoc π₁.op.toLoc v.op.toLoc (π₁ ≫ ce x₁).op.toLoc (v ≫ π₁).op.toLoc
        ((v ≫ π₁) ≫ ce x₁).op.toLoc rfl rfl rfl x₁
      exact h
    have htriple2 : ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
          (ce x₂).op.toLoc (v ≫ π₂).op.toLoc ((v ≫ π₂) ≫ ce x₂).op.toLoc rfl)).app x₂).hom =
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            (π₂ ≫ ce x₂).op.toLoc v.op.toLoc ((v ≫ π₂) ≫ ce x₂).op.toLoc
            (by exact congrArg Quiver.Hom.toLoc (congrArg Opposite.op (Category.assoc v π₂ (ce x₂)).symm)))).app x₂).hom ≫
          (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
            (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce x₂).op.toLoc π₂.op.toLoc (π₂ ≫ ce x₂).op.toLoc rfl)).app x₂).hom) ≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₂.op.toLoc v.op.toLoc
            (v ≫ π₂).op.toLoc rfl)).app
            ((𝒳.X.toSchPseudofunctor.map (ce x₂).op.toLoc).toFunctor.obj x₂)).inv := by
      have h := Pseudofunctor.mapComp'₀₁₃_hom_app 𝒳.X.toSchPseudofunctor
        (ce x₂).op.toLoc π₂.op.toLoc v.op.toLoc (π₂ ≫ ce x₂).op.toLoc (v ≫ π₂).op.toLoc
        ((v ≫ π₂) ≫ ce x₂).op.toLoc rfl rfl rfl x₂
      exact h
    have h1c : ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₁.op.toLoc v.op.toLoc
            (v ≫ π₁).op.toLoc rfl)).app
            ((𝒳.X.toSchPseudofunctor.map (ce x₁).op.toLoc).toFunctor.obj x₁)).inv ≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            (ce x₁).op.toLoc (v ≫ π₁).op.toLoc ((v ≫ π₁) ≫ ce x₁).op.toLoc rfl)).app x₁).inv =
        (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
            (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce x₁).op.toLoc π₁.op.toLoc (π₁ ≫ ce x₁).op.toLoc rfl)).app x₁).inv) ≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (π₁ ≫ ce x₁).op.toLoc v.op.toLoc ((v ≫ π₁) ≫ ce x₁).op.toLoc
              (by exact congrArg Quiver.Hom.toLoc (congrArg Opposite.op (Category.assoc v π₁ (ce x₁)).symm)))).app x₁).inv := by
      have htriple1iso : (Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            (ce x₁).op.toLoc (v ≫ π₁).op.toLoc ((v ≫ π₁) ≫ ce x₁).op.toLoc rfl)).app x₁ =
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (π₁ ≫ ce x₁).op.toLoc v.op.toLoc ((v ≫ π₁) ≫ ce x₁).op.toLoc
              (by exact congrArg Quiver.Hom.toLoc (congrArg Opposite.op (Category.assoc v π₁ (ce x₁)).symm)))).app x₁) ≪≫
            (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.mapIso
              ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                (ce x₁).op.toLoc π₁.op.toLoc (π₁ ≫ ce x₁).op.toLoc rfl)).app x₁) ≪≫
            (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₁.op.toLoc v.op.toLoc
              (v ≫ π₁).op.toLoc rfl)).app
              ((𝒳.X.toSchPseudofunctor.map (ce x₁).op.toLoc).toFunctor.obj x₁)).symm) := by
        apply Iso.ext
        simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom]
        exact htriple1
      have h : ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₁.op.toLoc v.op.toLoc
              (v ≫ π₁).op.toLoc rfl)).app
              ((𝒳.X.toSchPseudofunctor.map (ce x₁).op.toLoc).toFunctor.obj x₁)).symm ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce x₁).op.toLoc (v ≫ π₁).op.toLoc ((v ≫ π₁) ≫ ce x₁).op.toLoc rfl)).app x₁).symm =
          (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.mapIso
              (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                (ce x₁).op.toLoc π₁.op.toLoc (π₁ ≫ ce x₁).op.toLoc rfl)).app x₁).symm) ≪≫
            (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                (π₁ ≫ ce x₁).op.toLoc v.op.toLoc ((v ≫ π₁) ≫ ce x₁).op.toLoc
                (by exact congrArg Quiver.Hom.toLoc (congrArg Opposite.op (Category.assoc v π₁ (ce x₁)).symm)))).app x₁).symm) := by
        rw [htriple1iso]
        simp [Iso.trans_symm, Iso.trans_assoc]
      have h2 := congrArg Iso.hom h
      simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom] at h2
      exact h2
    have h2c : ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            (ce x₂).op.toLoc (v ≫ π₂).op.toLoc ((v ≫ π₂) ≫ ce x₂).op.toLoc rfl)).app x₂).hom ≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₂.op.toLoc v.op.toLoc
            (v ≫ π₂).op.toLoc rfl)).app
            ((𝒳.X.toSchPseudofunctor.map (ce x₂).op.toLoc).toFunctor.obj x₂)).hom =
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            (π₂ ≫ ce x₂).op.toLoc v.op.toLoc ((v ≫ π₂) ≫ ce x₂).op.toLoc
            (by exact congrArg Quiver.Hom.toLoc (congrArg Opposite.op (Category.assoc v π₂ (ce x₂)).symm)))).app x₂).hom ≫
          (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
            (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce x₂).op.toLoc π₂.op.toLoc (π₂ ≫ ce x₂).op.toLoc rfl)).app x₂).hom) := by
      have htriple2iso : (Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            (ce x₂).op.toLoc (v ≫ π₂).op.toLoc ((v ≫ π₂) ≫ ce x₂).op.toLoc rfl)).app x₂ =
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (π₂ ≫ ce x₂).op.toLoc v.op.toLoc ((v ≫ π₂) ≫ ce x₂).op.toLoc
              (by exact congrArg Quiver.Hom.toLoc (congrArg Opposite.op (Category.assoc v π₂ (ce x₂)).symm)))).app x₂) ≪≫
            (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.mapIso
              ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                (ce x₂).op.toLoc π₂.op.toLoc (π₂ ≫ ce x₂).op.toLoc rfl)).app x₂) ≪≫
            (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₂.op.toLoc v.op.toLoc
              (v ≫ π₂).op.toLoc rfl)).app
              ((𝒳.X.toSchPseudofunctor.map (ce x₂).op.toLoc).toFunctor.obj x₂)).symm) := by
        apply Iso.ext
        simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom]
        exact htriple2
      have h : ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce x₂).op.toLoc (v ≫ π₂).op.toLoc ((v ≫ π₂) ≫ ce x₂).op.toLoc rfl)).app x₂) ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₂.op.toLoc v.op.toLoc
              (v ≫ π₂).op.toLoc rfl)).app
              ((𝒳.X.toSchPseudofunctor.map (ce x₂).op.toLoc).toFunctor.obj x₂)) =
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (π₂ ≫ ce x₂).op.toLoc v.op.toLoc ((v ≫ π₂) ≫ ce x₂).op.toLoc
              (by exact congrArg Quiver.Hom.toLoc (congrArg Opposite.op (Category.assoc v π₂ (ce x₂)).symm)))).app x₂) ≪≫
            (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.mapIso
              ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                (ce x₂).op.toLoc π₂.op.toLoc (π₂ ≫ ce x₂).op.toLoc rfl)).app x₂) := by
        rw [htriple2iso]
        simp [Iso.trans_assoc]
      have h2 := congrArg Iso.hom h
      simp only [Iso.trans_hom, CategoryTheory.Functor.mapIso_hom] at h2
      exact h2
    have hT1 : ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            (π₁ ≫ ce x₁).op.toLoc v.op.toLoc ((v ≫ π₁) ≫ ce x₁).op.toLoc
            (by exact congrArg Quiver.Hom.toLoc (congrArg Opposite.op (Category.assoc v π₁ (ce x₁)).symm)))).app x₁).inv ≫
          eqToHom (congrArg (fun q : W ⟶ T =>
            (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₁)
            (by rw [Category.assoc, Category.assoc, hW₀])) =
        (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
            (eqToHom (congrArg (fun q : W₀ ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₁) hW₀)) ≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (π₂ ≫ ce x₂).op.toLoc v.op.toLoc ((v ≫ π₂) ≫ ce x₂).op.toLoc
              (by exact congrArg Quiver.Hom.toLoc (congrArg Opposite.op (Category.assoc v π₂ (ce x₂)).symm)))).app x₁).inv := by
      have hgen : ∀ {g₁ g₂ : W₀ ⟶ T} {q₁ q₂ : W ⟶ T} (hv₁ : v ≫ g₁ = q₁)
          (hv₂ : v ≫ g₂ = q₂) (h : g₁ = g₂),
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              g₁.op.toLoc v.op.toLoc q₁.op.toLoc (by exact congrArg Quiver.Hom.toLoc (congrArg Opposite.op hv₁)))).app x₁).inv ≫
            eqToHom (congrArg (fun q : W ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₁)
              (hv₁.symm.trans ((congrArg (fun q : W₀ ⟶ T => v ≫ q) h).trans hv₂))) =
          (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
              (eqToHom (congrArg (fun q : W₀ ⟶ T =>
                (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₁) h)) ≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                g₂.op.toLoc v.op.toLoc q₂.op.toLoc (by exact congrArg Quiver.Hom.toLoc (congrArg Opposite.op hv₂)))).app x₁).inv := by
        intro g₁ g₂ q₁ q₂ hv₁ hv₂ h
        subst h
        subst hv₁
        subst hv₂
        simp
      exact hgen (Category.assoc v π₁ (ce x₁)).symm (Category.assoc v π₂ (ce x₂)).symm hW₀
    have hT2 : ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (π₂ ≫ ce x₂).op.toLoc v.op.toLoc ((v ≫ π₂) ≫ ce x₂).op.toLoc
              (by exact congrArg Quiver.Hom.toLoc (congrArg Opposite.op (Category.assoc v π₂ (ce x₂)).symm)))).app x₁).inv ≫
          (𝒳.X.toSchPseudofunctor.map ((v ≫ π₂) ≫ ce x₂).op.toLoc).toFunctor.map φ =
        (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
            ((𝒳.X.toSchPseudofunctor.map (π₂ ≫ ce x₂).op.toLoc).toFunctor.map φ) ≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (π₂ ≫ ce x₂).op.toLoc v.op.toLoc ((v ≫ π₂) ≫ ce x₂).op.toLoc
              (by exact congrArg Quiver.Hom.toLoc (congrArg Opposite.op (Category.assoc v π₂ (ce x₂)).symm)))).app x₂).inv := by
      have hn : (𝒳.X.toSchPseudofunctor.map ((v ≫ π₂) ≫ ce x₂).op.toLoc).toFunctor.map φ ≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (π₂ ≫ ce x₂).op.toLoc v.op.toLoc ((v ≫ π₂) ≫ ce x₂).op.toLoc
              (by exact congrArg Quiver.Hom.toLoc (congrArg Opposite.op (Category.assoc v π₂ (ce x₂)).symm)))).app x₂).hom =
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (π₂ ≫ ce x₂).op.toLoc v.op.toLoc ((v ≫ π₂) ≫ ce x₂).op.toLoc
              (by exact congrArg Quiver.Hom.toLoc (congrArg Opposite.op (Category.assoc v π₂ (ce x₂)).symm)))).app x₁).hom ≫
            (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
              ((𝒳.X.toSchPseudofunctor.map (π₂ ≫ ce x₂).op.toLoc).toFunctor.map φ) := by
        exact ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
          (π₂ ≫ ce x₂).op.toLoc v.op.toLoc ((v ≫ π₂) ≫ ce x₂).op.toLoc
          (by exact congrArg Quiver.Hom.toLoc (congrArg Opposite.op (Category.assoc v π₂ (ce x₂)).symm)))).hom).naturality φ
      calc ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                (π₂ ≫ ce x₂).op.toLoc v.op.toLoc ((v ≫ π₂) ≫ ce x₂).op.toLoc
                (by exact congrArg Quiver.Hom.toLoc (congrArg Opposite.op (Category.assoc v π₂ (ce x₂)).symm)))).app x₁).inv ≫
            (𝒳.X.toSchPseudofunctor.map ((v ≫ π₂) ≫ ce x₂).op.toLoc).toFunctor.map φ
          = ((((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                (π₂ ≫ ce x₂).op.toLoc v.op.toLoc ((v ≫ π₂) ≫ ce x₂).op.toLoc
                (by exact congrArg Quiver.Hom.toLoc (congrArg Opposite.op (Category.assoc v π₂ (ce x₂)).symm)))).app x₁).inv ≫
              ((𝒳.X.toSchPseudofunctor.map ((v ≫ π₂) ≫ ce x₂).op.toLoc).toFunctor.map φ ≫
                ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (π₂ ≫ ce x₂).op.toLoc v.op.toLoc ((v ≫ π₂) ≫ ce x₂).op.toLoc
                  (by exact congrArg Quiver.Hom.toLoc (congrArg Opposite.op (Category.assoc v π₂ (ce x₂)).symm)))).app x₂).hom)) ≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                (π₂ ≫ ce x₂).op.toLoc v.op.toLoc ((v ≫ π₂) ≫ ce x₂).op.toLoc
                (by exact congrArg Quiver.Hom.toLoc (congrArg Opposite.op (Category.assoc v π₂ (ce x₂)).symm)))).app x₂).inv) := by
            simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
        _ = ((((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                (π₂ ≫ ce x₂).op.toLoc v.op.toLoc ((v ≫ π₂) ≫ ce x₂).op.toLoc
                (by exact congrArg Quiver.Hom.toLoc (congrArg Opposite.op (Category.assoc v π₂ (ce x₂)).symm)))).app x₁).inv ≫
              (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (π₂ ≫ ce x₂).op.toLoc v.op.toLoc ((v ≫ π₂) ≫ ce x₂).op.toLoc
                  (by exact congrArg Quiver.Hom.toLoc (congrArg Opposite.op (Category.assoc v π₂ (ce x₂)).symm)))).app x₁).hom ≫
                (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
                  ((𝒳.X.toSchPseudofunctor.map (π₂ ≫ ce x₂).op.toLoc).toFunctor.map φ))) ≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                (π₂ ≫ ce x₂).op.toLoc v.op.toLoc ((v ≫ π₂) ≫ ce x₂).op.toLoc
                (by exact congrArg Quiver.Hom.toLoc (congrArg Opposite.op (Category.assoc v π₂ (ce x₂)).symm)))).app x₂).inv) := by
            rw [hn]
        _ = (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
              ((𝒳.X.toSchPseudofunctor.map (π₂ ≫ ce x₂).op.toLoc).toFunctor.map φ) ≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                (π₂ ≫ ce x₂).op.toLoc v.op.toLoc ((v ≫ π₂) ≫ ce x₂).op.toLoc
                (by exact congrArg Quiver.Hom.toLoc (congrArg Opposite.op (Category.assoc v π₂ (ce x₂)).symm)))).app x₂).inv := by
            simp
    have hκpull : ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₁.op.toLoc v.op.toLoc
              (v ≫ π₁).op.toLoc rfl)).app
              ((𝒳.X.toSchPseudofunctor.map (ce x₁).op.toLoc).toFunctor.obj x₁)).inv ≫
          (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce x₁).op.toLoc (v ≫ π₁).op.toLoc ((v ≫ π₁) ≫ ce x₁).op.toLoc rfl)).app x₁).inv ≫
            eqToHom (congrArg (fun q : W ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₁)
              (by rw [Category.assoc, Category.assoc, hW₀])) ≫
            (𝒳.X.toSchPseudofunctor.map ((v ≫ π₂) ≫ ce x₂).op.toLoc).toFunctor.map φ ≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce x₂).op.toLoc (v ≫ π₂).op.toLoc ((v ≫ π₂) ≫ ce x₂).op.toLoc rfl)).app x₂).hom) ≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₂.op.toLoc v.op.toLoc
            (v ≫ π₂).op.toLoc rfl)).app
            ((𝒳.X.toSchPseudofunctor.map (ce x₂).op.toLoc).toFunctor.obj x₂)).hom =
        (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
          (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce x₁).op.toLoc π₁.op.toLoc (π₁ ≫ ce x₁).op.toLoc rfl)).app x₁).inv ≫
            eqToHom (congrArg (fun q : W₀ ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₁) hW₀) ≫
            (𝒳.X.toSchPseudofunctor.map (π₂ ≫ ce x₂).op.toLoc).toFunctor.map φ ≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce x₂).op.toLoc π₂.op.toLoc (π₂ ≫ ce x₂).op.toLoc rfl)).app x₂).hom) := by
      calc ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₁.op.toLoc v.op.toLoc
                (v ≫ π₁).op.toLoc rfl)).app
                ((𝒳.X.toSchPseudofunctor.map (ce x₁).op.toLoc).toFunctor.obj x₁)).inv ≫
            (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                (ce x₁).op.toLoc (v ≫ π₁).op.toLoc ((v ≫ π₁) ≫ ce x₁).op.toLoc rfl)).app x₁).inv ≫
              eqToHom (congrArg (fun q : W ⟶ T =>
                (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₁)
                (by rw [Category.assoc, Category.assoc, hW₀])) ≫
              (𝒳.X.toSchPseudofunctor.map ((v ≫ π₂) ≫ ce x₂).op.toLoc).toFunctor.map φ ≫
              ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                (ce x₂).op.toLoc (v ≫ π₂).op.toLoc ((v ≫ π₂) ≫ ce x₂).op.toLoc
                rfl)).app x₂).hom) ≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₂.op.toLoc v.op.toLoc
              (v ≫ π₂).op.toLoc rfl)).app
              ((𝒳.X.toSchPseudofunctor.map (ce x₂).op.toLoc).toFunctor.obj x₂)).hom
          = (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₁.op.toLoc v.op.toLoc
                (v ≫ π₁).op.toLoc rfl)).app
                ((𝒳.X.toSchPseudofunctor.map (ce x₁).op.toLoc).toFunctor.obj x₁)).inv ≫
              ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                (ce x₁).op.toLoc (v ≫ π₁).op.toLoc ((v ≫ π₁) ≫ ce x₁).op.toLoc
                rfl)).app x₁).inv) ≫
              eqToHom (congrArg (fun q : W ⟶ T =>
                (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₁)
                (by rw [Category.assoc, Category.assoc, hW₀])) ≫
              (𝒳.X.toSchPseudofunctor.map ((v ≫ π₂) ≫ ce x₂).op.toLoc).toFunctor.map φ ≫
              (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (ce x₂).op.toLoc (v ≫ π₂).op.toLoc ((v ≫ π₂) ≫ ce x₂).op.toLoc
                  rfl)).app x₂).hom ≫
                ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₂.op.toLoc
                  v.op.toLoc (v ≫ π₂).op.toLoc rfl)).app
                  ((𝒳.X.toSchPseudofunctor.map (ce x₂).op.toLoc).toFunctor.obj
                    x₂)).hom) := by
            simp only [Category.assoc]
        _ = ((𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
                (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (ce x₁).op.toLoc π₁.op.toLoc (π₁ ≫ ce x₁).op.toLoc rfl)).app x₁).inv) ≫
              ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (π₁ ≫ ce x₁).op.toLoc v.op.toLoc ((v ≫ π₁) ≫ ce x₁).op.toLoc
                  (by exact congrArg Quiver.Hom.toLoc (congrArg Opposite.op (Category.assoc v π₁ (ce x₁)).symm)))).app x₁).inv) ≫
              eqToHom (congrArg (fun q : W ⟶ T =>
                (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₁)
                (by rw [Category.assoc, Category.assoc, hW₀])) ≫
              (𝒳.X.toSchPseudofunctor.map ((v ≫ π₂) ≫ ce x₂).op.toLoc).toFunctor.map φ ≫
              (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                    (π₂ ≫ ce x₂).op.toLoc v.op.toLoc ((v ≫ π₂) ≫ ce x₂).op.toLoc
                    (by exact congrArg Quiver.Hom.toLoc (congrArg Opposite.op (Category.assoc v π₂ (ce x₂)).symm)))).app x₂).hom ≫
                (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
                  (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                    (ce x₂).op.toLoc π₂.op.toLoc (π₂ ≫ ce x₂).op.toLoc
                    rfl)).app x₂).hom)) := by
            rw [h1c, h2c]
        _ = (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
                (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (ce x₁).op.toLoc π₁.op.toLoc (π₁ ≫ ce x₁).op.toLoc rfl)).app x₁).inv) ≫
              (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
                (eqToHom (congrArg (fun q : W₀ ⟶ T =>
                  (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₁) hW₀)) ≫
              (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
                ((𝒳.X.toSchPseudofunctor.map (π₂ ≫ ce x₂).op.toLoc).toFunctor.map φ) ≫
              (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
                (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (ce x₂).op.toLoc π₂.op.toLoc (π₂ ≫ ce x₂).op.toLoc rfl)).app x₂).hom) := by
            simp only [Category.assoc]
            rw [reassoc_of% hT1, reassoc_of% hT2]
            simp
        _ = (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
              (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (ce x₁).op.toLoc π₁.op.toLoc (π₁ ≫ ce x₁).op.toLoc rfl)).app x₁).inv ≫
                eqToHom (congrArg (fun q : W₀ ⟶ T =>
                  (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₁) hW₀) ≫
                (𝒳.X.toSchPseudofunctor.map (π₂ ≫ ce x₂).op.toLoc).toFunctor.map φ ≫
                ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (ce x₂).op.toLoc π₂.op.toLoc (π₂ ≫ ce x₂).op.toLoc rfl)).app x₂).hom) := by
            simp only [← Functor.map_comp]
    apply Iso.ext
    simp only [atlasCompareIso_eq, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv,
      CategoryTheory.Functor.mapIso_hom, Functor.map_comp, asIso_hom, Category.assoc]
    rw [hA1, hA2inv]
    simp only [Category.assoc]
    rw [reassoc_of% hXε1, reassoc_of% hXε2, reassoc_of% hκpull]
    simp only [Functor.map_comp, Category.assoc]
  have hθEiso : θ (atlasCompareIso A (cε x₁) (cε x₂) (v ≫ π₁) (v ≫ π₂)
        (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            (ce x₁).op.toLoc (v ≫ π₁).op.toLoc ((v ≫ π₁) ≫ ce x₁).op.toLoc rfl)).app x₁).symm ≪≫
          eqToIso (congrArg (fun q : W ⟶ T =>
            (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₁)
            (by rw [Category.assoc, Category.assoc, hW₀])) ≪≫
          (𝒳.X.toSchPseudofunctor.map ((v ≫ π₂) ≫ ce x₂).op.toLoc).toFunctor.mapIso
            (asIso φ) ≪≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            (ce x₂).op.toLoc (v ≫ π₂).op.toLoc ((v ≫ π₂) ≫ ce x₂).op.toLoc rfl)).app x₂))) =
      (eqToIso (congrArg (ψ.app (.mk (op W))).toFunctor.obj ptEq₁)).symm ≪≫
        θ (((Cat.Hom.toNatIso (A.map.naturality v.op.toLoc)).app
            (((schemeStack A.U).toSchPseudofunctor.map π₁.op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (cov x₁ ⟶ A.U)) from ⟨⟨cs x₁⟩⟩))) ≪≫
          (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.mapIso
            (atlasCompareIso A (cε x₁) (cε x₂) π₁ π₂
              (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (ce x₁).op.toLoc π₁.op.toLoc (π₁ ≫ ce x₁).op.toLoc rfl)).app x₁).symm ≪≫
                eqToIso (congrArg (fun q : W₀ ⟶ T =>
                  (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₁) hW₀) ≪≫
                (𝒳.X.toSchPseudofunctor.map (π₂ ≫ ce x₂).op.toLoc).toFunctor.mapIso
                  (asIso φ) ≪≫
                ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (ce x₂).op.toLoc π₂.op.toLoc (π₂ ≫ ce x₂).op.toLoc rfl)).app x₂))) ≪≫
          ((Cat.Hom.toNatIso (A.map.naturality v.op.toLoc)).app
            (((schemeStack A.U).toSchPseudofunctor.map π₂.op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩))).symm) ≪≫
        eqToIso (congrArg (ψ.app (.mk (op W))).toFunctor.obj ptEq₂) := by
    have e1 : θ ((eqToIso (congrArg (A.map.app (.mk (op W))).toFunctor.obj ptEq₁)).symm) =
        (eqToIso (congrArg (ψ.app (.mk (op W))).toFunctor.obj ptEq₁)).symm := by
      exact hθeq ptEq₁.symm
    have e2 := hθeq ptEq₂
    rw [hcompare, hθcoc, hθcoc, e1, e2]
  have hnat := hθnat v (atlasCompareIso A (cε x₁) (cε x₂) π₁ π₂
    (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
        (ce x₁).op.toLoc π₁.op.toLoc (π₁ ≫ ce x₁).op.toLoc rfl)).app x₁).symm ≪≫
      eqToIso (congrArg (fun q : W₀ ⟶ T =>
        (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₁) hW₀) ≪≫
      (𝒳.X.toSchPseudofunctor.map (π₂ ≫ ce x₂).op.toLoc).toFunctor.mapIso
        (asIso φ) ≪≫
      ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
        (ce x₂).op.toLoc π₂.op.toLoc (π₂ ≫ ce x₂).op.toLoc rfl)).app x₂)))
  calc eqToHom (congrArg (fun a => (ψ.app (.mk (op W))).toFunctor.obj a) ptEq₁).symm ≫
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
          eqToHom (congrArg (fun a => (ψ.app (.mk (op W))).toFunctor.obj a) ptEq₂)
      = eqToHom (congrArg (fun a => (ψ.app (.mk (op W))).toFunctor.obj a) ptEq₁).symm ≫
          (θ (((Cat.Hom.toNatIso (A.map.naturality v.op.toLoc)).app
              (((schemeStack A.U).toSchPseudofunctor.map π₁.op.toLoc).toFunctor.obj
                (show ULift.{u + 1} (Discrete (cov x₁ ⟶ A.U)) from ⟨⟨cs x₁⟩⟩))) ≪≫
            (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.mapIso
              (atlasCompareIso A (cε x₁) (cε x₂) π₁ π₂
                (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                    (ce x₁).op.toLoc π₁.op.toLoc (π₁ ≫ ce x₁).op.toLoc rfl)).app x₁).symm ≪≫
                  eqToIso (congrArg (fun q : W₀ ⟶ T =>
                    (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₁) hW₀) ≪≫
                  (𝒳.X.toSchPseudofunctor.map (π₂ ≫ ce x₂).op.toLoc).toFunctor.mapIso
                    (asIso φ) ≪≫
                  ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                    (ce x₂).op.toLoc π₂.op.toLoc (π₂ ≫ ce x₂).op.toLoc rfl)).app x₂))) ≪≫
            ((Cat.Hom.toNatIso (A.map.naturality v.op.toLoc)).app
              (((schemeStack A.U).toSchPseudofunctor.map π₂.op.toLoc).toFunctor.obj
                (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩))).symm)).hom ≫
          eqToHom (congrArg (fun a => (ψ.app (.mk (op W))).toFunctor.obj a) ptEq₂) := by
        rw [reassoc_of% hnat]
        simp only [Iso.hom_inv_id_assoc]
    _ = (θ (atlasCompareIso A (cε x₁) (cε x₂) (v ≫ π₁) (v ≫ π₂)
          (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce x₁).op.toLoc (v ≫ π₁).op.toLoc ((v ≫ π₁) ≫ ce x₁).op.toLoc rfl)).app x₁).symm ≪≫
            eqToIso (congrArg (fun q : W ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₁)
              (by rw [Category.assoc, Category.assoc, hW₀])) ≪≫
            (𝒳.X.toSchPseudofunctor.map ((v ≫ π₂) ≫ ce x₂).op.toLoc).toFunctor.mapIso
              (asIso φ) ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce x₂).op.toLoc (v ≫ π₂).op.toLoc ((v ≫ π₂) ≫ ce x₂).op.toLoc rfl)).app x₂)))).hom := by
        rw [hθEiso]
        simp only [Iso.trans_hom, eqToIso.hom, eqToIso.inv, Iso.symm_hom]

end HodgeAtoms.Stack.StacksBridge
