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
`def.stack_layer.stacks_bridge.stack_morphism_descent.nat_component_pullback` along `v`:
conjugating the pullback along `v` of `θ` of the comparison isomorphism for `π₁, π₂` (built
from the two composition comparisons mentioning `a`) by the `ψ`-naturality components along `v`
(and the transports identifying the atlas points over `W`) gives `θ` of the comparison
isomorphism for `v ≫ π₁, v ≫ π₂`. Step of
`def.stack_layer.stacks_bridge.stack_morphism_descent.nat_component_pullback`. -/
@[blueprint "def.stack_layer.stacks_bridge.stack_morphism_descent.nat_component_pullback_theta"]
theorem atlasDescentNatTheta_pullback {S : Scheme.{u}} {𝒳 𝒴 : StackOver S}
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
    {T' T : Scheme.{u}} (a : T' ⟶ T)
    (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T)))
    {W₀ W : Scheme.{u}} (v : W ⟶ W₀)
    (π₁ : W₀ ⟶ cov ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))
    (π₂ : W₀ ⟶ cov x)
    (hW₀ : (π₁ ≫ (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))) ≫ a =
      π₂ ≫ ce x)
    (ptEq₁ : ((schemeStack A.U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
        (((schemeStack A.U).toSchPseudofunctor.map π₁.op.toLoc).toFunctor.obj
          (show ULift.{u + 1}
            (Discrete (cov ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) ⟶ A.U))
            from ⟨⟨cs ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)⟩⟩)) =
      ((schemeStack A.U).toSchPseudofunctor.map (v ≫ π₁).op.toLoc).toFunctor.obj
        (show ULift.{u + 1}
          (Discrete (cov ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) ⟶ A.U))
          from ⟨⟨cs ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)⟩⟩))
    (ptEq₂ : ((schemeStack A.U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
        (((schemeStack A.U).toSchPseudofunctor.map π₂.op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)) =
      ((schemeStack A.U).toSchPseudofunctor.map (v ≫ π₂).op.toLoc).toFunctor.obj
        (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)) :
    eqToHom (congrArg (fun a_ => (ψ.app (.mk (op W))).toFunctor.obj a_) ptEq₁).symm ≫
        ((Cat.Hom.toNatIso (ψ.naturality v.op.toLoc)).app
          (((schemeStack A.U).toSchPseudofunctor.map π₁.op.toLoc).toFunctor.obj
            (show ULift.{u + 1}
              (Discrete (cov ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) ⟶ A.U))
              from ⟨⟨cs ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)⟩⟩))).hom ≫
        (𝒴.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
          ((θ (atlasCompareIso A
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
              eqToIso (congrArg (fun q : W₀ ⟶ T =>
                (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) hW₀) ≪≫
              ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                (ce x).op.toLoc π₂.op.toLoc (π₂ ≫ ce x).op.toLoc rfl)).app x)))).hom) ≫
        ((Cat.Hom.toNatIso (ψ.naturality v.op.toLoc)).app
          (((schemeStack A.U).toSchPseudofunctor.map π₂.op.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩))).inv ≫
        eqToHom (congrArg (fun a_ => (ψ.app (.mk (op W))).toFunctor.obj a_) ptEq₂) =
      (θ (atlasCompareIso A
        (cε ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) (cε x) (v ≫ π₁) (v ≫ π₂)
        (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
            (v ≫ π₁).op.toLoc
            ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
            rfl)).app
              ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).symm ≪≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            a.op.toLoc
            ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
            (((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫
              a).op.toLoc rfl)).app x).symm ≪≫
          eqToIso (congrArg (fun q : W ⟶ T =>
            (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x)
            (show ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a =
                (v ≫ π₂) ≫ ce x from by
              simp only [Category.assoc]
              rw [← Category.assoc π₁
                (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) a, hW₀])) ≪≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            (ce x).op.toLoc (v ≫ π₂).op.toLoc ((v ≫ π₂) ≫ ce x).op.toLoc rfl)).app x)))).hom := by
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
  have hcompare : atlasCompareIso A (cε ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) (cε x) (v ≫ π₁) (v ≫ π₂)
        (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc (v ≫ π₁).op.toLoc ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc rfl)).app ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).symm ≪≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' a.op.toLoc ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc (((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a).op.toLoc rfl)).app x).symm ≪≫ eqToIso (congrArg (fun q : W ⟶ T =>
            (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x)
            (show ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a = (v ≫ π₂) ≫ ce x from by simp only [Category.assoc]; rw [← Category.assoc π₁ (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) a, hW₀])) ≪≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            (ce x).op.toLoc (v ≫ π₂).op.toLoc ((v ≫ π₂) ≫ ce x).op.toLoc rfl)).app x)) =
      (eqToIso (congrArg (A.map.app (.mk (op W))).toFunctor.obj ptEq₁)).symm ≪≫
        (((Cat.Hom.toNatIso (A.map.naturality v.op.toLoc)).app
            (((schemeStack A.U).toSchPseudofunctor.map π₁.op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (cov ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) ⟶ A.U)) from ⟨⟨cs ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)⟩⟩))) ≪≫
          (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.mapIso
            (atlasCompareIso A (cε ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) (cε x) π₁ π₂
              (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc π₁.op.toLoc (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc rfl)).app ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).symm ≪≫
                ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' a.op.toLoc (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc ((π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a).op.toLoc rfl)).app x).symm ≪≫ eqToIso (congrArg (fun q : W₀ ⟶ T =>
                  (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) hW₀) ≪≫
                ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (ce x).op.toLoc π₂.op.toLoc (π₂ ≫ ce x).op.toLoc rfl)).app x))) ≪≫
          ((Cat.Hom.toNatIso (A.map.naturality v.op.toLoc)).app
            (((schemeStack A.U).toSchPseudofunctor.map π₂.op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩))).symm) ≪≫
        eqToIso (congrArg (A.map.app (.mk (op W))).toFunctor.obj ptEq₂) := by
    have hS1 : ((schemeStack A.U).toSchPseudofunctor.mapComp' π₁.op.toLoc v.op.toLoc
          (v ≫ π₁).op.toLoc rfl).hom.toNatTrans.app
        (show ULift.{u + 1} (Discrete (cov ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) ⟶ A.U)) from ⟨⟨cs ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)⟩⟩) =
      eqToHom ptEq₁.symm := Discrete.hom_eq
    have hS2 : ((schemeStack A.U).toSchPseudofunctor.mapComp' π₂.op.toLoc v.op.toLoc
          (v ≫ π₂).op.toLoc rfl).hom.toNatTrans.app
        (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩) =
      eqToHom ptEq₂.symm := Discrete.hom_eq
    have hA1 : ((Cat.Hom.toNatIso (A.map.naturality (v ≫ π₁).op.toLoc)).app
          (show ULift.{u + 1} (Discrete (cov ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) ⟶ A.U)) from ⟨⟨cs ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)⟩⟩)).hom =
        eqToHom (congrArg (A.map.app (.mk (op W))).toFunctor.obj ptEq₁.symm) ≫
          ((Cat.Hom.toNatIso (A.map.naturality v.op.toLoc)).app
            (((schemeStack A.U).toSchPseudofunctor.map π₁.op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (cov ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) ⟶ A.U)) from ⟨⟨cs ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)⟩⟩))).hom ≫
          (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
            (((Cat.Hom.toNatIso (A.map.naturality π₁.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (cov ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) ⟶ A.U)) from ⟨⟨cs ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)⟩⟩)).hom) ≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₁.op.toLoc v.op.toLoc
            (v ≫ π₁).op.toLoc rfl)).app
            ((A.map.app (.mk (op (cov ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (cov ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) ⟶ A.U)) from ⟨⟨cs ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)⟩⟩))).inv := by
      have h := Pseudofunctor.StrongTrans.naturality_comp'_hom_app A.map π₁.op.toLoc
        v.op.toLoc (v ≫ π₁).op.toLoc rfl
        (show ULift.{u + 1} (Discrete (cov ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) ⟶ A.U)) from ⟨⟨cs ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)⟩⟩)
      rw [hS1, eqToHom_map] at h
      exact h
    have hA2 : ((Cat.Hom.toNatIso (A.map.naturality (v ≫ π₂).op.toLoc)).app
          (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).hom =
        eqToHom (congrArg (A.map.app (.mk (op W))).toFunctor.obj ptEq₂.symm) ≫
          ((Cat.Hom.toNatIso (A.map.naturality v.op.toLoc)).app
            (((schemeStack A.U).toSchPseudofunctor.map π₂.op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩))).hom ≫
          (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
            (((Cat.Hom.toNatIso (A.map.naturality π₂.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).hom) ≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₂.op.toLoc v.op.toLoc
            (v ≫ π₂).op.toLoc rfl)).app
            ((A.map.app (.mk (op (cov x)))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩))).inv := by
      have h := Pseudofunctor.StrongTrans.naturality_comp'_hom_app A.map π₂.op.toLoc
        v.op.toLoc (v ≫ π₂).op.toLoc rfl
        (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)
      rw [hS2, eqToHom_map] at h
      exact h
    have hA2inv : ((Cat.Hom.toNatIso (A.map.naturality (v ≫ π₂).op.toLoc)).app
          (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).inv =
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₂.op.toLoc v.op.toLoc
            (v ≫ π₂).op.toLoc rfl)).app
            ((A.map.app (.mk (op (cov x)))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩))).hom ≫
          (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
            (((Cat.Hom.toNatIso (A.map.naturality π₂.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).inv) ≫
          ((Cat.Hom.toNatIso (A.map.naturality v.op.toLoc)).app
            (((schemeStack A.U).toSchPseudofunctor.map π₂.op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩))).inv ≫
          eqToHom (congrArg (A.map.app (.mk (op W))).toFunctor.obj ptEq₂) := by
      have hA2iso : (Cat.Hom.toNatIso (A.map.naturality (v ≫ π₂).op.toLoc)).app
            (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩) =
          eqToIso (congrArg (A.map.app (.mk (op W))).toFunctor.obj ptEq₂.symm) ≪≫
            ((Cat.Hom.toNatIso (A.map.naturality v.op.toLoc)).app
              (((schemeStack A.U).toSchPseudofunctor.map π₂.op.toLoc).toFunctor.obj
                (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩))) ≪≫
            (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.mapIso
              ((Cat.Hom.toNatIso (A.map.naturality π₂.op.toLoc)).app
                (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)) ≪≫
            (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₂.op.toLoc v.op.toLoc
              (v ≫ π₂).op.toLoc rfl)).app
              ((A.map.app (.mk (op (cov x)))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩))).symm) := by
        apply Iso.ext
        simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, CategoryTheory.Functor.mapIso_hom]
        exact hA2
      have h := congrArg Iso.inv hA2iso
      simp only [Iso.trans_inv, Iso.symm_inv, CategoryTheory.Functor.mapIso_inv, eqToIso.inv] at h
      simpa only [Category.assoc] using h
    have hXε1 : ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₁.op.toLoc v.op.toLoc
            (v ≫ π₁).op.toLoc rfl)).app
            ((A.map.app (.mk (op (cov ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (cov ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) ⟶ A.U)) from ⟨⟨cs ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)⟩⟩))).inv ≫
          (𝒳.X.toSchPseudofunctor.map (v ≫ π₁).op.toLoc).toFunctor.map (cε ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).hom =
        (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
            ((𝒳.X.toSchPseudofunctor.map π₁.op.toLoc).toFunctor.map (cε ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).hom) ≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₁.op.toLoc v.op.toLoc
            (v ≫ π₁).op.toLoc rfl)).app
            ((𝒳.X.toSchPseudofunctor.map (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.obj ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))).inv := by
      have hn : (𝒳.X.toSchPseudofunctor.map (v ≫ π₁).op.toLoc).toFunctor.map (cε ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).hom ≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₁.op.toLoc v.op.toLoc
              (v ≫ π₁).op.toLoc rfl)).app
              ((𝒳.X.toSchPseudofunctor.map (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.obj ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))).hom =
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₁.op.toLoc v.op.toLoc
              (v ≫ π₁).op.toLoc rfl)).app
              ((A.map.app (.mk (op (cov ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (cov ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) ⟶ A.U)) from ⟨⟨cs ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)⟩⟩))).hom ≫
            (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
              ((𝒳.X.toSchPseudofunctor.map π₁.op.toLoc).toFunctor.map (cε ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).hom) := by
        simp
      calc ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₁.op.toLoc v.op.toLoc
              (v ≫ π₁).op.toLoc rfl)).app
              ((A.map.app (.mk (op (cov ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (cov ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) ⟶ A.U)) from ⟨⟨cs ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)⟩⟩))).inv ≫
            (𝒳.X.toSchPseudofunctor.map (v ≫ π₁).op.toLoc).toFunctor.map (cε ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).hom
          = (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₁.op.toLoc v.op.toLoc
                (v ≫ π₁).op.toLoc rfl)).app
                ((A.map.app (.mk (op (cov ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (cov ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) ⟶ A.U)) from ⟨⟨cs ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)⟩⟩))).inv ≫
              ((𝒳.X.toSchPseudofunctor.map (v ≫ π₁).op.toLoc).toFunctor.map (cε ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).hom ≫
                ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₁.op.toLoc v.op.toLoc
                  (v ≫ π₁).op.toLoc rfl)).app
                  ((𝒳.X.toSchPseudofunctor.map (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.obj ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))).hom)) ≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₁.op.toLoc v.op.toLoc
              (v ≫ π₁).op.toLoc rfl)).app
              ((𝒳.X.toSchPseudofunctor.map (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.obj ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))).inv := by
            simp
        _ = (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₁.op.toLoc v.op.toLoc
                (v ≫ π₁).op.toLoc rfl)).app
                ((A.map.app (.mk (op (cov ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (cov ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) ⟶ A.U)) from ⟨⟨cs ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)⟩⟩))).inv ≫
              (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₁.op.toLoc v.op.toLoc
                  (v ≫ π₁).op.toLoc rfl)).app
                  ((A.map.app (.mk (op (cov ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))))).toFunctor.obj
                    (show ULift.{u + 1} (Discrete (cov ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) ⟶ A.U)) from ⟨⟨cs ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)⟩⟩))).hom ≫
                (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
                  ((𝒳.X.toSchPseudofunctor.map π₁.op.toLoc).toFunctor.map (cε ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).hom))) ≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₁.op.toLoc v.op.toLoc
              (v ≫ π₁).op.toLoc rfl)).app
              ((𝒳.X.toSchPseudofunctor.map (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.obj ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))).inv := by
            rw [hn]
        _ = (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
              ((𝒳.X.toSchPseudofunctor.map π₁.op.toLoc).toFunctor.map (cε ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).hom) ≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₁.op.toLoc v.op.toLoc
              (v ≫ π₁).op.toLoc rfl)).app
              ((𝒳.X.toSchPseudofunctor.map (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.obj ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))).inv := by
            simp
    have hXε2 : (𝒳.X.toSchPseudofunctor.map (v ≫ π₂).op.toLoc).toFunctor.map (cε x).inv ≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₂.op.toLoc v.op.toLoc
            (v ≫ π₂).op.toLoc rfl)).app
            ((A.map.app (.mk (op (cov x)))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩))).hom =
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₂.op.toLoc v.op.toLoc
            (v ≫ π₂).op.toLoc rfl)).app
            ((𝒳.X.toSchPseudofunctor.map (ce x).op.toLoc).toFunctor.obj x)).hom ≫
          (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
            ((𝒳.X.toSchPseudofunctor.map π₂.op.toLoc).toFunctor.map (cε x).inv) := by
      simp
    have htriple1 : ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
          (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc (v ≫ π₁).op.toLoc ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc rfl)).app ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).hom =
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc v.op.toLoc ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
            (by exact congrArg Quiver.Hom.toLoc (congrArg Opposite.op (Category.assoc v π₁ (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))).symm)))).app ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).hom ≫
          (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
            (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc π₁.op.toLoc (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc rfl)).app ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).hom) ≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₁.op.toLoc v.op.toLoc
            (v ≫ π₁).op.toLoc rfl)).app
            ((𝒳.X.toSchPseudofunctor.map (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.obj ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))).inv := by
      have h := Pseudofunctor.mapComp'₀₁₃_hom_app 𝒳.X.toSchPseudofunctor
        (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc π₁.op.toLoc v.op.toLoc (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc (v ≫ π₁).op.toLoc
        ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc rfl rfl rfl ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)
      exact h
    have htriple2 : ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
          (ce x).op.toLoc (v ≫ π₂).op.toLoc ((v ≫ π₂) ≫ ce x).op.toLoc rfl)).app x).hom =
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            (π₂ ≫ ce x).op.toLoc v.op.toLoc ((v ≫ π₂) ≫ ce x).op.toLoc
            (by exact congrArg Quiver.Hom.toLoc (congrArg Opposite.op (Category.assoc v π₂ (ce x)).symm)))).app x).hom ≫
          (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
            (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce x).op.toLoc π₂.op.toLoc (π₂ ≫ ce x).op.toLoc rfl)).app x).hom) ≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₂.op.toLoc v.op.toLoc
            (v ≫ π₂).op.toLoc rfl)).app
            ((𝒳.X.toSchPseudofunctor.map (ce x).op.toLoc).toFunctor.obj x)).inv := by
      have h := Pseudofunctor.mapComp'₀₁₃_hom_app 𝒳.X.toSchPseudofunctor
        (ce x).op.toLoc π₂.op.toLoc v.op.toLoc (π₂ ≫ ce x).op.toLoc (v ≫ π₂).op.toLoc
        ((v ≫ π₂) ≫ ce x).op.toLoc rfl rfl rfl x
      exact h
    have h1c : ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₁.op.toLoc v.op.toLoc
            (v ≫ π₁).op.toLoc rfl)).app
            ((𝒳.X.toSchPseudofunctor.map (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.obj ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))).inv ≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc (v ≫ π₁).op.toLoc ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc rfl)).app ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).inv =
        (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
            (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc π₁.op.toLoc (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc rfl)).app ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).inv) ≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc v.op.toLoc ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
              (by exact congrArg Quiver.Hom.toLoc (congrArg Opposite.op (Category.assoc v π₁ (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))).symm)))).app ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).inv := by
      have htriple1iso : (Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc (v ≫ π₁).op.toLoc ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc rfl)).app ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) =
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc v.op.toLoc ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
              (by exact congrArg Quiver.Hom.toLoc (congrArg Opposite.op (Category.assoc v π₁ (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))).symm)))).app ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≪≫
            (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.mapIso
              ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc π₁.op.toLoc (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc rfl)).app ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≪≫
            (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₁.op.toLoc v.op.toLoc
              (v ≫ π₁).op.toLoc rfl)).app
              ((𝒳.X.toSchPseudofunctor.map (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.obj ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))).symm) := by
        apply Iso.ext
        simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom]
        exact htriple1
      have h : ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₁.op.toLoc v.op.toLoc
              (v ≫ π₁).op.toLoc rfl)).app
              ((𝒳.X.toSchPseudofunctor.map (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.obj ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))).symm ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc (v ≫ π₁).op.toLoc ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc rfl)).app ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).symm =
          (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.mapIso
              (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc π₁.op.toLoc (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc rfl)).app ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).symm) ≪≫
            (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc v.op.toLoc ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
                (by exact congrArg Quiver.Hom.toLoc (congrArg Opposite.op (Category.assoc v π₁ (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))).symm)))).app ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).symm) := by
        rw [htriple1iso]
        simp [Iso.trans_symm, Iso.trans_assoc]
      have h2 := congrArg Iso.hom h
      simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom] at h2
      exact h2
    have h2c : ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            (ce x).op.toLoc (v ≫ π₂).op.toLoc ((v ≫ π₂) ≫ ce x).op.toLoc rfl)).app x).hom ≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₂.op.toLoc v.op.toLoc
            (v ≫ π₂).op.toLoc rfl)).app
            ((𝒳.X.toSchPseudofunctor.map (ce x).op.toLoc).toFunctor.obj x)).hom =
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            (π₂ ≫ ce x).op.toLoc v.op.toLoc ((v ≫ π₂) ≫ ce x).op.toLoc
            (by exact congrArg Quiver.Hom.toLoc (congrArg Opposite.op (Category.assoc v π₂ (ce x)).symm)))).app x).hom ≫
          (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
            (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce x).op.toLoc π₂.op.toLoc (π₂ ≫ ce x).op.toLoc rfl)).app x).hom) := by
      have htriple2iso : (Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            (ce x).op.toLoc (v ≫ π₂).op.toLoc ((v ≫ π₂) ≫ ce x).op.toLoc rfl)).app x =
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (π₂ ≫ ce x).op.toLoc v.op.toLoc ((v ≫ π₂) ≫ ce x).op.toLoc
              (by exact congrArg Quiver.Hom.toLoc (congrArg Opposite.op (Category.assoc v π₂ (ce x)).symm)))).app x) ≪≫
            (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.mapIso
              ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                (ce x).op.toLoc π₂.op.toLoc (π₂ ≫ ce x).op.toLoc rfl)).app x) ≪≫
            (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₂.op.toLoc v.op.toLoc
              (v ≫ π₂).op.toLoc rfl)).app
              ((𝒳.X.toSchPseudofunctor.map (ce x).op.toLoc).toFunctor.obj x)).symm) := by
        apply Iso.ext
        simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom]
        exact htriple2
      have h : ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce x).op.toLoc (v ≫ π₂).op.toLoc ((v ≫ π₂) ≫ ce x).op.toLoc rfl)).app x) ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₂.op.toLoc v.op.toLoc
              (v ≫ π₂).op.toLoc rfl)).app
              ((𝒳.X.toSchPseudofunctor.map (ce x).op.toLoc).toFunctor.obj x)) =
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (π₂ ≫ ce x).op.toLoc v.op.toLoc ((v ≫ π₂) ≫ ce x).op.toLoc
              (by exact congrArg Quiver.Hom.toLoc (congrArg Opposite.op (Category.assoc v π₂ (ce x)).symm)))).app x) ≪≫
            (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.mapIso
              ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                (ce x).op.toLoc π₂.op.toLoc (π₂ ≫ ce x).op.toLoc rfl)).app x) := by
        rw [htriple2iso]
        simp [Iso.trans_assoc]
      have h2 := congrArg Iso.hom h
      simp only [Iso.trans_hom, CategoryTheory.Functor.mapIso_hom] at h2
      exact h2
    have htripleA : ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
          a.op.toLoc ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
          (((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a).op.toLoc rfl)).app x).hom =
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            ((π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a).op.toLoc v.op.toLoc
            (((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a).op.toLoc
            (by exact congrArg Quiver.Hom.toLoc (congrArg Opposite.op (show v ≫ ((π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a) = ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a from by simp only [Category.assoc]))))).app x).hom ≫
          (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
            (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              a.op.toLoc (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
              ((π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a).op.toLoc rfl)).app x).hom) ≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc v.op.toLoc
            ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
            (by exact congrArg Quiver.Hom.toLoc (congrArg Opposite.op (Category.assoc v π₁ (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))).symm)))).app
            ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).inv := by
      have h := Pseudofunctor.mapComp'₀₁₃_hom_app 𝒳.X.toSchPseudofunctor
        a.op.toLoc (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc v.op.toLoc
        ((π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a).op.toLoc ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
        (((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a).op.toLoc rfl
        (by exact congrArg Quiver.Hom.toLoc (congrArg Opposite.op (Category.assoc v π₁ (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))).symm))
        rfl x
      exact h
    have hAc : ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc v.op.toLoc
            ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
            (by exact congrArg Quiver.Hom.toLoc (congrArg Opposite.op (Category.assoc v π₁ (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))).symm)))).app
            ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).inv ≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            a.op.toLoc ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
            (((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a).op.toLoc rfl)).app x).inv =
        (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
            (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              a.op.toLoc (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
              ((π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a).op.toLoc rfl)).app x).inv) ≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            ((π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a).op.toLoc v.op.toLoc
            (((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a).op.toLoc
            (by exact congrArg Quiver.Hom.toLoc (congrArg Opposite.op (show v ≫ ((π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a) = ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a from by simp only [Category.assoc]))))).app x).inv := by
      have htripleAiso : (Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            a.op.toLoc ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
            (((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a).op.toLoc rfl)).app x =
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              ((π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a).op.toLoc v.op.toLoc
              (((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a).op.toLoc
              (by exact congrArg Quiver.Hom.toLoc (congrArg Opposite.op (show v ≫ ((π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a) = ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a from by simp only [Category.assoc]))))).app x) ≪≫
            (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.mapIso
              ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                a.op.toLoc (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
                ((π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a).op.toLoc rfl)).app x) ≪≫
            (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc v.op.toLoc
              ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
              (by exact congrArg Quiver.Hom.toLoc (congrArg Opposite.op (Category.assoc v π₁ (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))).symm)))).app
              ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).symm) := by
        apply Iso.ext
        simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom]
        exact htripleA
      have hinv := congrArg Iso.inv htripleAiso
      simp only [Iso.trans_inv, Iso.symm_inv, CategoryTheory.Functor.mapIso_inv] at hinv
      have h2 := hinv
      have h2' : ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            a.op.toLoc ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
            (((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a).op.toLoc rfl)).app x).inv =
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc v.op.toLoc
              ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
              (by exact congrArg Quiver.Hom.toLoc (congrArg Opposite.op (Category.assoc v π₁ (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))).symm)))).app
              ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).hom ≫
            (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
              (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                a.op.toLoc (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
                ((π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a).op.toLoc rfl)).app x).inv) ≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              ((π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a).op.toLoc v.op.toLoc
              (((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a).op.toLoc
              (by exact congrArg Quiver.Hom.toLoc (congrArg Opposite.op (show v ≫ ((π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a) = ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a from by simp only [Category.assoc]))))).app x).inv := by
        simpa only [Category.assoc] using h2
      rw [h2']
      simp
    have hT : ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              ((π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a).op.toLoc v.op.toLoc
              (((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a).op.toLoc
              (by exact congrArg Quiver.Hom.toLoc (congrArg Opposite.op (show v ≫ ((π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a) = ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a from by simp only [Category.assoc]))))).app x).inv ≫
          eqToHom (congrArg (fun q : W ⟶ T =>
            (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x)
            (show ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a = (v ≫ π₂) ≫ ce x from by
              simp only [Category.assoc]
              rw [← Category.assoc π₁ (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) a, hW₀])) =
        (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
            (eqToHom (congrArg (fun q : W₀ ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) hW₀)) ≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (π₂ ≫ ce x).op.toLoc v.op.toLoc ((v ≫ π₂) ≫ ce x).op.toLoc
              (by exact congrArg Quiver.Hom.toLoc (congrArg Opposite.op (Category.assoc v π₂ (ce x)).symm)))).app x).inv := by
      have hgen : ∀ {g₁ g₂ : W₀ ⟶ T} {q₁ q₂ : W ⟶ T} (hv₁ : v ≫ g₁ = q₁)
          (hv₂ : v ≫ g₂ = q₂) (h : g₁ = g₂),
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              g₁.op.toLoc v.op.toLoc q₁.op.toLoc (by exact congrArg Quiver.Hom.toLoc (congrArg Opposite.op hv₁)))).app x).inv ≫
            eqToHom (congrArg (fun q : W ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x)
              (hv₁.symm.trans ((congrArg (fun q : W₀ ⟶ T => v ≫ q) h).trans hv₂))) =
          (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
              (eqToHom (congrArg (fun q : W₀ ⟶ T =>
                (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) h)) ≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                g₂.op.toLoc v.op.toLoc q₂.op.toLoc (by exact congrArg Quiver.Hom.toLoc (congrArg Opposite.op hv₂)))).app x).inv := by
        intro g₁ g₂ q₁ q₂ hv₁ hv₂ h
        subst h
        subst hv₁
        subst hv₂
        simp
      exact hgen (show v ≫ ((π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a) = ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a from by simp only [Category.assoc]) (Category.assoc v π₂ (ce x)).symm hW₀
    have hκpull : ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₁.op.toLoc v.op.toLoc
              (v ≫ π₁).op.toLoc rfl)).app
              ((𝒳.X.toSchPseudofunctor.map (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.obj ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))).inv ≫
          (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc (v ≫ π₁).op.toLoc ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
              rfl)).app ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).inv ≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              a.op.toLoc ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
              (((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a).op.toLoc rfl)).app x).inv ≫
            eqToHom (congrArg (fun q : W ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x)
              (show ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a = (v ≫ π₂) ≫ ce x from by
                simp only [Category.assoc]
                rw [← Category.assoc π₁ (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) a, hW₀])) ≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce x).op.toLoc (v ≫ π₂).op.toLoc ((v ≫ π₂) ≫ ce x).op.toLoc
              rfl)).app x).hom) ≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₂.op.toLoc v.op.toLoc
            (v ≫ π₂).op.toLoc rfl)).app
            ((𝒳.X.toSchPseudofunctor.map (ce x).op.toLoc).toFunctor.obj x)).hom =
        (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
          (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc π₁.op.toLoc (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
              rfl)).app ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).inv ≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              a.op.toLoc (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
              ((π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a).op.toLoc rfl)).app x).inv ≫
            eqToHom (congrArg (fun q : W₀ ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) hW₀) ≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce x).op.toLoc π₂.op.toLoc (π₂ ≫ ce x).op.toLoc
              rfl)).app x).hom) := by
      calc ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₁.op.toLoc v.op.toLoc
                (v ≫ π₁).op.toLoc rfl)).app
                ((𝒳.X.toSchPseudofunctor.map (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.obj ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))).inv ≫
            (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc (v ≫ π₁).op.toLoc ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
                rfl)).app ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).inv ≫
              ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                a.op.toLoc ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
                (((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a).op.toLoc rfl)).app x).inv ≫
              eqToHom (congrArg (fun q : W ⟶ T =>
                (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x)
                (show ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a = (v ≫ π₂) ≫ ce x from by
                  simp only [Category.assoc]
                  rw [← Category.assoc π₁ (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) a, hW₀])) ≫
              ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                (ce x).op.toLoc (v ≫ π₂).op.toLoc ((v ≫ π₂) ≫ ce x).op.toLoc
                rfl)).app x).hom) ≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₂.op.toLoc v.op.toLoc
              (v ≫ π₂).op.toLoc rfl)).app
              ((𝒳.X.toSchPseudofunctor.map (ce x).op.toLoc).toFunctor.obj x)).hom
          = (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₁.op.toLoc v.op.toLoc
                (v ≫ π₁).op.toLoc rfl)).app
                ((𝒳.X.toSchPseudofunctor.map (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.obj ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))).inv ≫
              ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc (v ≫ π₁).op.toLoc ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
                rfl)).app ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).inv) ≫
              ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                a.op.toLoc ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
                (((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a).op.toLoc rfl)).app x).inv ≫
              eqToHom (congrArg (fun q : W ⟶ T =>
                (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x)
                (show ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a = (v ≫ π₂) ≫ ce x from by
                  simp only [Category.assoc]
                  rw [← Category.assoc π₁ (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) a, hW₀])) ≫
              (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                (ce x).op.toLoc (v ≫ π₂).op.toLoc ((v ≫ π₂) ≫ ce x).op.toLoc
                rfl)).app x).hom ≫
                ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' π₂.op.toLoc v.op.toLoc
                  (v ≫ π₂).op.toLoc rfl)).app
                  ((𝒳.X.toSchPseudofunctor.map (ce x).op.toLoc).toFunctor.obj x)).hom) := by
            simp only [Category.assoc]
        _ = ((𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
                (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc π₁.op.toLoc (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
                  rfl)).app ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).inv) ≫
              ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc v.op.toLoc ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
                  (by exact congrArg Quiver.Hom.toLoc (congrArg Opposite.op (Category.assoc v π₁ (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))).symm)))).app ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).inv) ≫
              ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                a.op.toLoc ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
                (((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a).op.toLoc rfl)).app x).inv ≫
              eqToHom (congrArg (fun q : W ⟶ T =>
                (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x)
                (show ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a = (v ≫ π₂) ≫ ce x from by
                  simp only [Category.assoc]
                  rw [← Category.assoc π₁ (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) a, hW₀])) ≫
              (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (π₂ ≫ ce x).op.toLoc v.op.toLoc ((v ≫ π₂) ≫ ce x).op.toLoc
                  (by exact congrArg Quiver.Hom.toLoc (congrArg Opposite.op (Category.assoc v π₂ (ce x)).symm)))).app x).hom ≫
                (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
                  (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                    (ce x).op.toLoc π₂.op.toLoc (π₂ ≫ ce x).op.toLoc
                    rfl)).app x).hom)) := by
            rw [h1c, h2c]
        _ = (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
                (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc π₁.op.toLoc (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
                  rfl)).app ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).inv) ≫
              (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
                (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  a.op.toLoc (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
                  ((π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a).op.toLoc rfl)).app x).inv) ≫
              (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
                (eqToHom (congrArg (fun q : W₀ ⟶ T =>
                  (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) hW₀)) ≫
              (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
                (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (ce x).op.toLoc π₂.op.toLoc (π₂ ≫ ce x).op.toLoc
                  rfl)).app x).hom) := by
            simp only [Category.assoc]
            rw [reassoc_of% hAc, reassoc_of% hT]
            simp
        _ = (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
                (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc π₁.op.toLoc (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
                  rfl)).app ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).inv ≫
                ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  a.op.toLoc (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
                  ((π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a).op.toLoc rfl)).app x).inv ≫
                eqToHom (congrArg (fun q : W₀ ⟶ T =>
                  (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) hW₀) ≫
                ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (ce x).op.toLoc π₂.op.toLoc (π₂ ≫ ce x).op.toLoc
                  rfl)).app x).hom) := by
            simp only [← Functor.map_comp]
    apply Iso.ext
    simp only [atlasCompareIso_eq, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv,
      CategoryTheory.Functor.mapIso_hom, Functor.map_comp, Category.assoc]
    rw [hA1, hA2inv]
    simp only [Category.assoc]
    rw [reassoc_of% hXε1, reassoc_of% hXε2, reassoc_of% hκpull]
    simp only [Functor.map_comp, Category.assoc]
  have hθEiso : θ (atlasCompareIso A (cε ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) (cε x) (v ≫ π₁) (v ≫ π₂)
        (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc (v ≫ π₁).op.toLoc ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc rfl)).app ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).symm ≪≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' a.op.toLoc ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc (((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a).op.toLoc rfl)).app x).symm ≪≫ eqToIso (congrArg (fun q : W ⟶ T =>
            (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x)
            (show ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a = (v ≫ π₂) ≫ ce x from by simp only [Category.assoc]; rw [← Category.assoc π₁ (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) a, hW₀])) ≪≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            (ce x).op.toLoc (v ≫ π₂).op.toLoc ((v ≫ π₂) ≫ ce x).op.toLoc rfl)).app x))) =
      (eqToIso (congrArg (ψ.app (.mk (op W))).toFunctor.obj ptEq₁)).symm ≪≫
        θ (((Cat.Hom.toNatIso (A.map.naturality v.op.toLoc)).app
            (((schemeStack A.U).toSchPseudofunctor.map π₁.op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (cov ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) ⟶ A.U)) from ⟨⟨cs ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)⟩⟩))) ≪≫
          (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.mapIso
            (atlasCompareIso A (cε ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) (cε x) π₁ π₂
              (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc π₁.op.toLoc (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc rfl)).app ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).symm ≪≫
                ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' a.op.toLoc (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc ((π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a).op.toLoc rfl)).app x).symm ≪≫ eqToIso (congrArg (fun q : W₀ ⟶ T =>
                  (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) hW₀) ≪≫
                ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (ce x).op.toLoc π₂.op.toLoc (π₂ ≫ ce x).op.toLoc rfl)).app x))) ≪≫
          ((Cat.Hom.toNatIso (A.map.naturality v.op.toLoc)).app
            (((schemeStack A.U).toSchPseudofunctor.map π₂.op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩))).symm) ≪≫
        eqToIso (congrArg (ψ.app (.mk (op W))).toFunctor.obj ptEq₂) := by
    have e1 : θ ((eqToIso (congrArg (A.map.app (.mk (op W))).toFunctor.obj ptEq₁)).symm) =
        (eqToIso (congrArg (ψ.app (.mk (op W))).toFunctor.obj ptEq₁)).symm := by
      exact hθeq ptEq₁.symm
    have e2 := hθeq ptEq₂
    rw [hcompare, hθcoc, hθcoc, e1, e2]
  have hnat := hθnat v (atlasCompareIso A (cε ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) (cε x) π₁ π₂
    (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
        (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc π₁.op.toLoc (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc rfl)).app ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).symm ≪≫
      ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' a.op.toLoc (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc ((π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a).op.toLoc rfl)).app x).symm ≪≫ eqToIso (congrArg (fun q : W₀ ⟶ T =>
        (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) hW₀) ≪≫
      ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
        (ce x).op.toLoc π₂.op.toLoc (π₂ ≫ ce x).op.toLoc rfl)).app x)))
  calc eqToHom (congrArg (fun a => (ψ.app (.mk (op W))).toFunctor.obj a) ptEq₁).symm ≫
          ((Cat.Hom.toNatIso (ψ.naturality v.op.toLoc)).app
            (((schemeStack A.U).toSchPseudofunctor.map π₁.op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (cov ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) ⟶ A.U)) from ⟨⟨cs ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)⟩⟩))).hom ≫
          (𝒴.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
            ((θ (atlasCompareIso A (cε ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) (cε x) π₁ π₂
              (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc π₁.op.toLoc (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc rfl)).app ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).symm ≪≫
                ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' a.op.toLoc (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc ((π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a).op.toLoc rfl)).app x).symm ≪≫ eqToIso (congrArg (fun q : W₀ ⟶ T =>
                  (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) hW₀) ≪≫
                ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (ce x).op.toLoc π₂.op.toLoc (π₂ ≫ ce x).op.toLoc rfl)).app x)))).hom) ≫
          ((Cat.Hom.toNatIso (ψ.naturality v.op.toLoc)).app
            (((schemeStack A.U).toSchPseudofunctor.map π₂.op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩))).inv ≫
          eqToHom (congrArg (fun a => (ψ.app (.mk (op W))).toFunctor.obj a) ptEq₂)
      = eqToHom (congrArg (fun a => (ψ.app (.mk (op W))).toFunctor.obj a) ptEq₁).symm ≫
          (θ (((Cat.Hom.toNatIso (A.map.naturality v.op.toLoc)).app
              (((schemeStack A.U).toSchPseudofunctor.map π₁.op.toLoc).toFunctor.obj
                (show ULift.{u + 1} (Discrete (cov ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) ⟶ A.U)) from ⟨⟨cs ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)⟩⟩))) ≪≫
            (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.mapIso
              (atlasCompareIso A (cε ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) (cε x) π₁ π₂
                (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                    (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc π₁.op.toLoc (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc rfl)).app ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).symm ≪≫
                  ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' a.op.toLoc (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc ((π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a).op.toLoc rfl)).app x).symm ≪≫ eqToIso (congrArg (fun q : W₀ ⟶ T =>
                    (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) hW₀) ≪≫
                  ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                    (ce x).op.toLoc π₂.op.toLoc (π₂ ≫ ce x).op.toLoc rfl)).app x))) ≪≫
            ((Cat.Hom.toNatIso (A.map.naturality v.op.toLoc)).app
              (((schemeStack A.U).toSchPseudofunctor.map π₂.op.toLoc).toFunctor.obj
                (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩))).symm)).hom ≫
          eqToHom (congrArg (fun a => (ψ.app (.mk (op W))).toFunctor.obj a) ptEq₂) := by
        rw [reassoc_of% hnat]
        simp only [Iso.hom_inv_id_assoc]
    _ = (θ (atlasCompareIso A (cε ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) (cε x) (v ≫ π₁) (v ≫ π₂)
          (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc (v ≫ π₁).op.toLoc ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc rfl)).app ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).symm ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' a.op.toLoc ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc (((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a).op.toLoc rfl)).app x).symm ≪≫ eqToIso (congrArg (fun q : W ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x)
              (show ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a = (v ≫ π₂) ≫ ce x from by simp only [Category.assoc]; rw [← Category.assoc π₁ (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) a, hW₀])) ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce x).op.toLoc (v ≫ π₂).op.toLoc ((v ≫ π₂) ≫ ce x).op.toLoc rfl)).app x)))).hom := by
        rw [hθEiso]
        simp only [Iso.trans_hom, eqToIso.hom, eqToIso.inv, Iso.symm_hom]

end HodgeAtoms.Stack.StacksBridge
