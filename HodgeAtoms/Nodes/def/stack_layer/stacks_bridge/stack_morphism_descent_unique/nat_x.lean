module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic.api
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent_unique.candidate
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent_unique.theta
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent_unique.component
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.obj_data.atlas_lift
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.modification_faithful
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.compare_iso
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.compare_iso.api
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.StacksBridge

universe u w

set_option backward.isDefEq.respectTransparency false in
/-- Naturality in the object of the glued component: the components are natural in
morphisms of `𝒳`, checked after pullback to a common atlas cover using
`θ`-compatibility and the characterisation of the components. Step of
`def.stack_layer.stacks_bridge.stack_morphism_descent_unique`. -/
@[blueprint "def.stack_layer.stacks_bridge.stack_morphism_descent_unique.nat_x"]
theorem atlasCandidateComponent_nat_x {S : Scheme.{u}} {𝒳 𝒴 : StackOver S}
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor)
    (p q : StackOver.Hom 𝒳 𝒴)
    (ψ : (schemeStack A.U).toSchPseudofunctor.StrongTrans 𝒴.X.toSchPseudofunctor)
    (ηp : Pseudofunctor.StrongTrans.Modification
      (A.map.vcomp (p.left : 𝒳.X.toSchPseudofunctor.StrongTrans
        𝒴.X.toSchPseudofunctor)) ψ)
    (ηq : Pseudofunctor.StrongTrans.Modification
      (A.map.vcomp (q.left : 𝒳.X.toSchPseudofunctor.StrongTrans
        𝒴.X.toSchPseudofunctor)) ψ)
    (hηp : ∀ (T : Scheme.{u})
      (a : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))),
      IsIso ((ηp.app (.mk (op T))).toNatTrans.app a))
    (hηq : ∀ (T : Scheme.{u})
      (a : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))),
      IsIso ((ηq.app (.mk (op T))).toNatTrans.app a))
    (θ : ∀ {T : Scheme.{u}}
      {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))},
      ((A.map.app (.mk (op T))).toFunctor.obj a ≅
        (A.map.app (.mk (op T))).toFunctor.obj b) →
      ((ψ.app (.mk (op T))).toFunctor.obj a ≅
        (ψ.app (.mk (op T))).toFunctor.obj b))
    (hηpθ : ∀ {T : Scheme.{u}}
      {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))}
      (e : (A.map.app (.mk (op T))).toFunctor.obj a ≅
        (A.map.app (.mk (op T))).toFunctor.obj b),
      ((p.left.app (.mk (op T))).toFunctor.mapIso e).hom ≫
        (ηp.app (.mk (op T))).toNatTrans.app b =
      (ηp.app (.mk (op T))).toNatTrans.app a ≫ (θ e).hom)
    (hηqθ : ∀ {T : Scheme.{u}}
      {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))}
      (e : (A.map.app (.mk (op T))).toFunctor.obj a ≅
        (A.map.app (.mk (op T))).toFunctor.obj b),
      ((q.left.app (.mk (op T))).toFunctor.mapIso e).hom ≫
        (ηq.app (.mk (op T))).toNatTrans.app b =
      (ηq.app (.mk (op T))).toNatTrans.app a ≫ (θ e).hom)
    (Φ : ∀ ⦃T : Scheme.{u}⦄ (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))),
      (p.left.app (.mk (op T))).toFunctor.obj x ⟶
        (q.left.app (.mk (op T))).toFunctor.obj x)
    (hΦchar : ∀ ⦃T V : Scheme.{u}⦄ (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T)))
      (e : V ⟶ T) {a : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op V))}
      (ε : (A.map.app (.mk (op V))).toFunctor.obj a ≅
        (𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x),
      (𝒴.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.map (Φ x) =
        (atlasCandidateIso A ψ p.left q.left ηp ηq hηp hηq e ε).hom) :
    ∀ ⦃T : Scheme.{u}⦄ {x₁ x₂ : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))}
      (φ : x₁ ⟶ x₂),
      (p.left.app (.mk (op T))).toFunctor.map φ ≫ Φ x₂ =
        Φ x₁ ≫ (q.left.app (.mk (op T))).toFunctor.map φ := by
  intro T x₁ x₂ φ
  obtain ⟨cov₁, e₁, s₁, ε₁, he₁E, he₁S⟩ := atlasLift_exists A x₁
  obtain ⟨cov₂, e₂, s₂, ε₂, he₂E, he₂S⟩ := atlasLift_exists A x₂
  haveI : Etale e₁ := he₁E
  haveI : Surjective e₁ := he₁S
  haveI : Etale e₂ := he₂E
  haveI : Surjective e₂ := he₂S
  set π₁ := Limits.pullback.fst e₁ e₂ with hπ₁def
  set π₂ := Limits.pullback.snd e₁ e₂ with hπ₂def
  have hg : π₁ ≫ e₁ = π₂ ≫ e₂ := Limits.pullback.condition
  set g : Limits.pullback e₁ e₂ ⟶ T := π₁ ≫ e₁ with hgdef
  set ε₁' := ((Cat.Hom.toNatIso (A.map.naturality π₁.op.toLoc)).app
      (show ULift.{u + 1} (Discrete (cov₁ ⟶ A.U)) from ⟨⟨s₁⟩⟩)) ≪≫
    (𝒳.X.toSchPseudofunctor.map π₁.op.toLoc).toFunctor.mapIso ε₁ ≪≫
    ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' e₁.op.toLoc π₁.op.toLoc
      g.op.toLoc (by rfl))).app x₁).symm with hε₁'def
  set ε₂' := ((Cat.Hom.toNatIso (A.map.naturality π₂.op.toLoc)).app
      (show ULift.{u + 1} (Discrete (cov₂ ⟶ A.U)) from ⟨⟨s₂⟩⟩)) ≪≫
    (𝒳.X.toSchPseudofunctor.map π₂.op.toLoc).toFunctor.mapIso ε₂ ≪≫
    ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' e₂.op.toLoc π₂.op.toLoc
      g.op.toLoc (congrArg (fun h : Limits.pullback e₁ e₂ ⟶ T => h.op.toLoc) hg.symm))).app x₂).symm
    with hε₂'def
  set ε₁φ := ε₁' ≪≫ (𝒳.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.mapIso (asIso φ)
    with hε₁φdef
  set κ := atlasCompareIso A ε₁ ε₂ π₁ π₂
    (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' e₁.op.toLoc π₁.op.toLoc
        g.op.toLoc (by rfl))).app x₁).symm ≪≫
      (𝒳.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.mapIso (asIso φ) ≪≫
      ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' e₂.op.toLoc π₂.op.toLoc
        g.op.toLoc (congrArg (fun h : Limits.pullback e₁ e₂ ⟶ T => h.op.toLoc) hg.symm))).app x₂))
    with hκdef
  have hε : ε₁φ = κ ≪≫ ε₂' := by
    simp only [hε₁φdef, hε₁'def, hε₂'def, hκdef]
    rw [atlasCompareIso_eq]
    simp [Iso.trans_assoc]
  have hbeta1φP : atlasBetaIso A ψ p.left ηp hηp g ε₁φ =
      ((𝒴.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.mapIso
        ((p.left.app (.mk (op T))).toFunctor.mapIso (asIso φ))).symm ≪≫
        atlasBetaIso A ψ p.left ηp hηp g ε₁' := by
    have hnat' : ∀ {Z : 𝒴.X.toSchPseudofunctor.obj (.mk (op (Limits.pullback e₁ e₂)))}
        (t : (p.left.app (.mk (op (Limits.pullback e₁ e₂)))).toFunctor.obj
          ((𝒳.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x₁) ⟶ Z),
        ((Cat.Hom.toNatIso (p.left.naturality g.op.toLoc)).app x₂).inv ≫
          (p.left.app (.mk (op (Limits.pullback e₁ e₂)))).toFunctor.map
            ((𝒳.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map (asIso φ).inv) ≫ t =
        (𝒴.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
            ((p.left.app (.mk (op T))).toFunctor.map (asIso φ).inv) ≫
          ((Cat.Hom.toNatIso (p.left.naturality g.op.toLoc)).app x₁).inv ≫ t := by
      intro Z t
      have h : ((Cat.Hom.toNatIso (p.left.naturality g.op.toLoc)).app x₂).inv ≫
            (p.left.app (.mk (op (Limits.pullback e₁ e₂)))).toFunctor.map
              ((𝒳.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map (asIso φ).inv) =
          (𝒴.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
              ((p.left.app (.mk (op T))).toFunctor.map (asIso φ).inv) ≫
            ((Cat.Hom.toNatIso (p.left.naturality g.op.toLoc)).app x₁).inv :=
        ((Cat.Hom.toNatIso (p.left.naturality g.op.toLoc)).inv.naturality (asIso φ).inv).symm
      simp only [← Category.assoc]
      rw [h]
    apply Iso.ext
    simp only [atlasBetaIso_hom, Iso.trans_hom, Iso.symm_hom,
      Functor.mapIso_inv, Iso.trans_inv, Functor.map_comp, Category.assoc, hε₁φdef,
      hε₁'def, hnat']
  have hbeta1φQ : atlasBetaIso A ψ q.left ηq hηq g ε₁φ =
      ((𝒴.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.mapIso
        ((q.left.app (.mk (op T))).toFunctor.mapIso (asIso φ))).symm ≪≫
        atlasBetaIso A ψ q.left ηq hηq g ε₁' := by
    have hnat' : ∀ {Z : 𝒴.X.toSchPseudofunctor.obj (.mk (op (Limits.pullback e₁ e₂)))}
        (t : (q.left.app (.mk (op (Limits.pullback e₁ e₂)))).toFunctor.obj
          ((𝒳.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x₁) ⟶ Z),
        ((Cat.Hom.toNatIso (q.left.naturality g.op.toLoc)).app x₂).inv ≫
          (q.left.app (.mk (op (Limits.pullback e₁ e₂)))).toFunctor.map
            ((𝒳.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map (asIso φ).inv) ≫ t =
        (𝒴.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
            ((q.left.app (.mk (op T))).toFunctor.map (asIso φ).inv) ≫
          ((Cat.Hom.toNatIso (q.left.naturality g.op.toLoc)).app x₁).inv ≫ t := by
      intro Z t
      have h : ((Cat.Hom.toNatIso (q.left.naturality g.op.toLoc)).app x₂).inv ≫
            (q.left.app (.mk (op (Limits.pullback e₁ e₂)))).toFunctor.map
              ((𝒳.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map (asIso φ).inv) =
          (𝒴.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
              ((q.left.app (.mk (op T))).toFunctor.map (asIso φ).inv) ≫
            ((Cat.Hom.toNatIso (q.left.naturality g.op.toLoc)).app x₁).inv :=
        ((Cat.Hom.toNatIso (q.left.naturality g.op.toLoc)).inv.naturality (asIso φ).inv).symm
      simp only [← Category.assoc]
      rw [h]
    apply Iso.ext
    simp only [atlasBetaIso_hom, Iso.trans_hom, Iso.symm_hom,
      Functor.mapIso_inv, Iso.trans_inv, Functor.map_comp, Category.assoc, hε₁φdef,
      hε₁'def, hnat']
  have hbetaP : atlasBetaIso A ψ p.left ηp hηp g ε₂' =
      ((𝒴.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.mapIso
        ((p.left.app (.mk (op T))).toFunctor.mapIso (asIso φ))).symm ≪≫
        atlasBetaIso A ψ p.left ηp hηp g ε₁' ≪≫ θ κ := by
    rw [atlasBetaIso_theta A ψ p.left ηp hηp θ hηpθ g κ ε₁φ ε₂' hε, hbeta1φP,
      Iso.trans_assoc]
  have hbetaQ : atlasBetaIso A ψ q.left ηq hηq g ε₂' =
      ((𝒴.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.mapIso
        ((q.left.app (.mk (op T))).toFunctor.mapIso (asIso φ))).symm ≪≫
        atlasBetaIso A ψ q.left ηq hηq g ε₁' ≪≫ θ κ := by
    rw [atlasBetaIso_theta A ψ q.left ηq hηq θ hηqθ g κ ε₁φ ε₂' hε, hbeta1φQ,
      Iso.trans_assoc]
  have hbetaP_hom : (atlasBetaIso A ψ p.left ηp hηp g ε₂').hom =
      (𝒴.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
          ((p.left.app (.mk (op T))).toFunctor.map (asIso φ).inv) ≫
        (atlasBetaIso A ψ p.left ηp hηp g ε₁').hom ≫ (θ κ).hom := by
    rw [hbetaP]
    simp [Iso.trans_hom, Iso.symm_hom]
  have hbetaQ_inv : (atlasBetaIso A ψ q.left ηq hηq g ε₂').inv =
      (θ κ).inv ≫ (atlasBetaIso A ψ q.left ηq hηq g ε₁').inv ≫
        (𝒴.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
          ((q.left.app (.mk (op T))).toFunctor.map φ) := by
    have h := congrArg Iso.inv hbetaQ
    simpa [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Functor.mapIso_hom] using h
  have hcand : (atlasCandidateIso A ψ p.left q.left ηp ηq hηp hηq g ε₂').hom =
      (𝒴.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
          ((p.left.app (.mk (op T))).toFunctor.map (asIso φ).inv) ≫
        (atlasCandidateIso A ψ p.left q.left ηp ηq hηp hηq g ε₁').hom ≫
        (𝒴.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
          ((q.left.app (.mk (op T))).toFunctor.map φ) := by
    rw [atlasCandidateIso_hom, atlasCandidateIso_hom, hbetaP_hom, hbetaQ_inv]
    simp [Category.assoc]
  have hcancel : ∀ {Z : 𝒴.X.toSchPseudofunctor.obj (.mk (op (Limits.pullback e₁ e₂)))}
      (t : (𝒴.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
        ((p.left.app (.mk (op T))).toFunctor.obj x₁) ⟶ Z),
      (𝒴.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
          ((p.left.app (.mk (op T))).toFunctor.map φ) ≫
        (𝒴.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
          ((p.left.app (.mk (op T))).toFunctor.map (asIso φ).inv) ≫ t = t := by
    intro Z t
    rw [← Category.assoc, ← Functor.map_comp, ← CategoryTheory.Functor.map_comp,
      show φ ≫ (asIso φ).inv = 𝟙 _ from Iso.hom_inv_id (asIso φ)]
    simp
  apply eq_of_pullback_map_eq_of_etale_surjective g inferInstance inferInstance
  simp only [Functor.map_comp, hΦchar x₂ g ε₂', hΦchar x₁ g ε₁', hcand, hcancel]

end HodgeAtoms.Stack.StacksBridge
