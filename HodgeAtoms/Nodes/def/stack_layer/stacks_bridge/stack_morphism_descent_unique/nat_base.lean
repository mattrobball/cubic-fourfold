module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic.api
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent_unique.candidate
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent_unique.component
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.obj_data.atlas_lift
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.modification_faithful
import StacksFrontier.CategoryTheory.Sites.Descent.StrongTransDescentData
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.StacksBridge

universe u w

set_option backward.isDefEq.respectTransparency false in
/-- Base-change naturality of the glued component: the component at a pullback object
is the pullback of the component, conjugated by the naturality isomorphisms of `p` and
`q`, checked after pullback to an atlas cover of the pullback object. Step of
`def.stack_layer.stacks_bridge.stack_morphism_descent_unique`. -/
@[blueprint "def.stack_layer.stacks_bridge.stack_morphism_descent_unique.nat_base"]
theorem atlasCandidateComponent_nat_base {S : Scheme.{u}} {𝒳 𝒴 : StackOver S}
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
    (Φ : ∀ ⦃T : Scheme.{u}⦄ (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))),
      (p.left.app (.mk (op T))).toFunctor.obj x ⟶
        (q.left.app (.mk (op T))).toFunctor.obj x)
    (hΦchar : ∀ ⦃T V : Scheme.{u}⦄ (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T)))
      (e : V ⟶ T) {a : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op V))}
      (ε : (A.map.app (.mk (op V))).toFunctor.obj a ≅
        (𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x),
      (𝒴.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.map (Φ x) =
        (atlasCandidateIso A ψ p.left q.left ηp ηq hηp hηq e ε).hom) :
    ∀ ⦃T' T : Scheme.{u}⦄ (f : T' ⟶ T)
      (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))),
      Φ ((𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x) ≫
          (q.left.naturality f.op.toLoc).hom.toNatTrans.app x =
        (p.left.naturality f.op.toLoc).hom.toNatTrans.app x ≫
          (𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (Φ x) := by
  intro T' T f x
  obtain ⟨V, e, s, ε, heE, heS⟩ :=
    atlasLift_exists A ((𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x)
  haveI : Etale e := heE
  haveI : Surjective e := heS
  set x' := (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x with hx'def
  set ε'' := ε ≪≫ ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' f.op.toLoc
    e.op.toLoc (e ≫ f).op.toLoc (by rfl))).app x).symm with hε''def
  have hconv : ∀ {W : Scheme.{u}} (g : W ⟶ T)
      {z₁ : 𝒴.X.toSchPseudofunctor.obj (.mk (op T))}
      {z₂ : 𝒴.X.toSchPseudofunctor.obj (.mk (op T))}
      (m : z₁ ⟶ z₂),
      Pseudofunctor.LocallyDiscreteOpToCat.pullHom
          (𝒴.X.toSchPseudofunctor.presheafHomObjHomEquiv m) g g g
          (Category.comp_id g) (Category.comp_id g) =
        (𝒴.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map m := by
    intro W g z₁ z₂ m
    have hcong : 𝒴.X.toSchPseudofunctor.presheafHomObjHomEquiv m =
        ((Cat.Hom.toNatIso (𝒴.X.toSchPseudofunctor.mapId (.mk (op T)))).symm.app z₁).inv ≫ m ≫
          ((Cat.Hom.toNatIso (𝒴.X.toSchPseudofunctor.mapId (.mk (op T)))).symm.app z₂).hom :=
      Iso.homCongr_apply _ _ _
    simp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom,
      Pseudofunctor.mapComp'_id_comp_hom_app, Pseudofunctor.mapComp'_id_comp_inv_app]
    rw [hcong]
    simp [Pseudofunctor.mapComp'_id_comp_hom_app, Pseudofunctor.mapComp'_id_comp_inv_app]
    have e1 : (𝒴.X.toSchPseudofunctor.mapId (.mk (op T))).inv.toNatTrans.app z₁ ≫
        (𝒴.X.toSchPseudofunctor.mapId (.mk (op T))).hom.toNatTrans.app z₁ = 𝟙 _ := by
      rw [← Cat.Hom₂.comp_app, Iso.inv_hom_id]
      rfl
    have e2 : (𝒴.X.toSchPseudofunctor.mapId (.mk (op T))).inv.toNatTrans.app z₂ ≫
        (𝒴.X.toSchPseudofunctor.mapId (.mk (op T))).hom.toNatTrans.app z₂ = 𝟙 _ := by
      rw [← Cat.Hom₂.comp_app, Iso.inv_hom_id]
      rfl
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
    congr 1
    rw [← Category.assoc, e1, congrArg (fun z => m ≫ z) e2]
    exact (Category.id_comp _).trans (Category.comp_id m)
  have hMp : ((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp 𝒴.X.toSchPseudofunctor) f e (e ≫ f) rfl
        ((p.left.app (.mk (op T))).toFunctor.obj x)) =
      (Cat.Hom.toNatIso (𝒴.X.toSchPseudofunctor.mapComp' f.op.toLoc e.op.toLoc
        (e ≫ f).op.toLoc (by rfl))).app ((p.left.app (.mk (op T))).toFunctor.obj x) := rfl
  have hMq : ((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp 𝒴.X.toSchPseudofunctor) f e (e ≫ f) rfl
        ((q.left.app (.mk (op T))).toFunctor.obj x)) =
      (Cat.Hom.toNatIso (𝒴.X.toSchPseudofunctor.mapComp' f.op.toLoc e.op.toLoc
        (e ≫ f).op.toLoc (by rfl))).app ((q.left.app (.mk (op T))).toFunctor.obj x) := rfl
  have hpull : (𝒴.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.map
        ((𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (Φ x)) =
      ((Cat.Hom.toNatIso (𝒴.X.toSchPseudofunctor.mapComp' f.op.toLoc e.op.toLoc
          (e ≫ f).op.toLoc (by rfl))).app
        ((p.left.app (.mk (op T))).toFunctor.obj x)).inv ≫
        (atlasCandidateIso A ψ p.left q.left ηp ηq hηp hηq (e ≫ f) ε'').hom ≫
        ((Cat.Hom.toNatIso (𝒴.X.toSchPseudofunctor.mapComp' f.op.toLoc e.op.toLoc
          (e ≫ f).op.toLoc (by rfl))).app
          ((q.left.app (.mk (op T))).toFunctor.obj x)).hom := by
    have h1 : (𝒴.X.toSchPseudofunctor.map (e ≫ f).op.toLoc).toFunctor.map (Φ x) =
        ((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp 𝒴.X.toSchPseudofunctor) f e (e ≫ f) rfl
          ((p.left.app (.mk (op T))).toFunctor.obj x)).hom ≫
          (𝒴.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.map
            ((𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (Φ x)) ≫
          ((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp 𝒴.X.toSchPseudofunctor) f e (e ≫ f) rfl
            ((q.left.app (.mk (op T))).toFunctor.obj x)).inv := by
      calc (𝒴.X.toSchPseudofunctor.map (e ≫ f).op.toLoc).toFunctor.map (Φ x)
          = Pseudofunctor.LocallyDiscreteOpToCat.pullHom
              (𝒴.X.toSchPseudofunctor.presheafHomObjHomEquiv (Φ x)) (e ≫ f) (e ≫ f)
              (e ≫ f) (Category.comp_id _) (Category.comp_id _) :=
            (hconv (e ≫ f) (Φ x)).symm
        _ = Pseudofunctor.LocallyDiscreteOpToCat.pullHom
              ((𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (Φ x)) e (e ≫ f)
              (e ≫ f) rfl rfl := by
            rw [← hconv f (Φ x)]
            simp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom_pullHom]
        _ = ((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp 𝒴.X.toSchPseudofunctor) f e (e ≫ f) rfl
              ((p.left.app (.mk (op T))).toFunctor.obj x)).hom ≫
            (𝒴.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.map
              ((𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (Φ x)) ≫
            ((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp 𝒴.X.toSchPseudofunctor) f e (e ≫ f) rfl
              ((q.left.app (.mk (op T))).toFunctor.obj x)).inv := by
            rw [Stacks.CategoryTheory.Pseudofunctor.pullHom_eq_mapCompIsoApp]
    calc (𝒴.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.map
          ((𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (Φ x))
        = ((Cat.Hom.toNatIso (𝒴.X.toSchPseudofunctor.mapComp' f.op.toLoc e.op.toLoc
              (e ≫ f).op.toLoc (by rfl))).app
            ((p.left.app (.mk (op T))).toFunctor.obj x)).inv ≫
          (((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp 𝒴.X.toSchPseudofunctor) f e (e ≫ f) rfl
              ((p.left.app (.mk (op T))).toFunctor.obj x)).hom ≫
            (𝒴.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.map
              ((𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (Φ x)) ≫
            ((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp 𝒴.X.toSchPseudofunctor) f e (e ≫ f) rfl
              ((q.left.app (.mk (op T))).toFunctor.obj x)).inv) ≫
          ((Cat.Hom.toNatIso (𝒴.X.toSchPseudofunctor.mapComp' f.op.toLoc e.op.toLoc
            (e ≫ f).op.toLoc (by rfl))).app
            ((q.left.app (.mk (op T))).toFunctor.obj x)).hom := by
          rw [hMp, hMq]
          simp [Category.assoc]
      _ = ((Cat.Hom.toNatIso (𝒴.X.toSchPseudofunctor.mapComp' f.op.toLoc e.op.toLoc
              (e ≫ f).op.toLoc (by rfl))).app
            ((p.left.app (.mk (op T))).toFunctor.obj x)).inv ≫
          (atlasCandidateIso A ψ p.left q.left ηp ηq hηp hηq (e ≫ f) ε'').hom ≫
          ((Cat.Hom.toNatIso (𝒴.X.toSchPseudofunctor.mapComp' f.op.toLoc e.op.toLoc
            (e ≫ f).op.toLoc (by rfl))).app
            ((q.left.app (.mk (op T))).toFunctor.obj x)).hom := by
          rw [← h1, hΦchar x (e ≫ f) ε'']
  have hbeta : ∀ (F : 𝒳.X.toSchPseudofunctor.StrongTrans 𝒴.X.toSchPseudofunctor)
      (ηF : Pseudofunctor.StrongTrans.Modification (A.map.vcomp F) ψ)
      (hηF : ∀ (T : Scheme.{u})
        (a : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))),
        IsIso ((ηF.app (.mk (op T))).toNatTrans.app a)),
      (atlasBetaIso A ψ F ηF hηF (e ≫ f) ε'').hom =
        (𝒴.X.toSchPseudofunctor.mapComp' f.op.toLoc e.op.toLoc (e ≫ f).op.toLoc
            (by rfl)).hom.toNatTrans.app ((F.app (.mk (op T))).toFunctor.obj x) ≫
          (𝒴.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.map
            ((F.naturality f.op.toLoc).inv.toNatTrans.app x) ≫
          (atlasBetaIso A ψ F ηF hηF e ε).hom := by
    intro F ηF hηF
    have hεinv : ε''.inv =
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' f.op.toLoc e.op.toLoc
          (e ≫ f).op.toLoc (by rfl))).app x).hom ≫ ε.inv := by
      simp [hε''def, Iso.trans_inv]
    have hcancel : ∀ {Z : 𝒴.X.toSchPseudofunctor.obj (.mk (op V))}
        (t : (F.app (.mk (op V))).toFunctor.obj
          ((𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj
            ((𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x)) ⟶ Z),
        (F.app (.mk (op V))).toFunctor.map
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' f.op.toLoc e.op.toLoc
              (e ≫ f).op.toLoc (by rfl))).app x).inv ≫
          (F.app (.mk (op V))).toFunctor.map
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' f.op.toLoc e.op.toLoc
              (e ≫ f).op.toLoc (by rfl))).app x).hom ≫ t = t := by
      intro Z t
      rw [← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
        CategoryTheory.Functor.map_id, Category.id_comp]
    have hcomp : ((Cat.Hom.toNatIso (F.naturality (e ≫ f).op.toLoc)).app x).inv =
        (𝒴.X.toSchPseudofunctor.mapComp' f.op.toLoc e.op.toLoc (e ≫ f).op.toLoc
            (by rfl)).hom.toNatTrans.app ((F.app (.mk (op T))).toFunctor.obj x) ≫
          (𝒴.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.map
            ((F.naturality f.op.toLoc).inv.toNatTrans.app x) ≫
          ((Cat.Hom.toNatIso (F.naturality e.op.toLoc)).app x').inv ≫
          (F.app (.mk (op V))).toFunctor.map
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' f.op.toLoc e.op.toLoc
              (e ≫ f).op.toLoc (by rfl))).app x).inv :=
      Pseudofunctor.StrongTrans.naturality_comp'_inv_app F f.op.toLoc e.op.toLoc
        (e ≫ f).op.toLoc (by rfl) x
    rw [atlasBetaIso_hom, atlasBetaIso_hom, hεinv, hcomp]
    simp only [Functor.map_comp, Category.assoc, hcancel]
  have hbetaQinv : (atlasBetaIso A ψ q.left ηq hηq (e ≫ f) ε'').inv =
      (atlasBetaIso A ψ q.left ηq hηq e ε).inv ≫
        (𝒴.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.map
          ((q.left.naturality f.op.toLoc).hom.toNatTrans.app x) ≫
        (𝒴.X.toSchPseudofunctor.mapComp' f.op.toLoc e.op.toLoc (e ≫ f).op.toLoc
          (by rfl)).inv.toNatTrans.app ((q.left.app (.mk (op T))).toFunctor.obj x) := by
    have hhom := hbeta q.left ηq hηq
    have h1 : (atlasBetaIso A ψ q.left ηq hηq (e ≫ f) ε'').hom ≫
        ((atlasBetaIso A ψ q.left ηq hηq e ε).inv ≫
          (𝒴.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.map
            ((q.left.naturality f.op.toLoc).hom.toNatTrans.app x) ≫
          (𝒴.X.toSchPseudofunctor.mapComp' f.op.toLoc e.op.toLoc (e ≫ f).op.toLoc
            (by rfl)).inv.toNatTrans.app
            ((q.left.app (.mk (op T))).toFunctor.obj x)) = 𝟙 _ := by
      rw [hhom]
      simp [Category.assoc, ← Functor.map_comp_assoc]
    simpa using IsIso.inv_eq_of_hom_inv_id h1
  have hcand : (atlasCandidateIso A ψ p.left q.left ηp ηq hηp hηq (e ≫ f) ε'').hom =
      (𝒴.X.toSchPseudofunctor.mapComp' f.op.toLoc e.op.toLoc (e ≫ f).op.toLoc
          (by rfl)).hom.toNatTrans.app ((p.left.app (.mk (op T))).toFunctor.obj x) ≫
        (𝒴.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.map
          ((p.left.naturality f.op.toLoc).inv.toNatTrans.app x) ≫
        (atlasCandidateIso A ψ p.left q.left ηp ηq hηp hηq e ε).hom ≫
        (𝒴.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.map
          ((q.left.naturality f.op.toLoc).hom.toNatTrans.app x) ≫
        (𝒴.X.toSchPseudofunctor.mapComp' f.op.toLoc e.op.toLoc (e ≫ f).op.toLoc
          (by rfl)).inv.toNatTrans.app ((q.left.app (.mk (op T))).toFunctor.obj x) := by
    rw [atlasCandidateIso_hom, atlasCandidateIso_hom, hbeta p.left ηp hηp, hbetaQinv]
    simp [Category.assoc]
  apply eq_of_pullback_map_eq_of_etale_surjective e heE heS
  simp only [Functor.map_comp]
  rw [hΦchar x' e ε, hpull, hcand]
  have hMp' : ∀ {Z : 𝒴.X.toSchPseudofunctor.obj (.mk (op V))}
      (t : (𝒴.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj
        ((𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
          ((p.left.app (.mk (op T))).toFunctor.obj x)) ⟶ Z),
      ((Cat.Hom.toNatIso (𝒴.X.toSchPseudofunctor.mapComp' f.op.toLoc e.op.toLoc
          (e ≫ f).op.toLoc (by rfl))).app
        ((p.left.app (.mk (op T))).toFunctor.obj x)).inv ≫
        (𝒴.X.toSchPseudofunctor.mapComp' f.op.toLoc e.op.toLoc (e ≫ f).op.toLoc
          (by rfl)).hom.toNatTrans.app ((p.left.app (.mk (op T))).toFunctor.obj x) ≫ t = t := by
    intro Z t
    rw [← Category.assoc,
      show ((Cat.Hom.toNatIso (𝒴.X.toSchPseudofunctor.mapComp' f.op.toLoc e.op.toLoc
            (e ≫ f).op.toLoc (by rfl))).app
          ((p.left.app (.mk (op T))).toFunctor.obj x)).inv ≫
        (𝒴.X.toSchPseudofunctor.mapComp' f.op.toLoc e.op.toLoc (e ≫ f).op.toLoc
          (by rfl)).hom.toNatTrans.app ((p.left.app (.mk (op T))).toFunctor.obj x) = 𝟙 _ from
        Iso.inv_hom_id _, Category.id_comp]
  have hMq : (𝒴.X.toSchPseudofunctor.mapComp' f.op.toLoc e.op.toLoc (e ≫ f).op.toLoc
        (by rfl)).inv.toNatTrans.app ((q.left.app (.mk (op T))).toFunctor.obj x) ≫
      ((Cat.Hom.toNatIso (𝒴.X.toSchPseudofunctor.mapComp' f.op.toLoc e.op.toLoc
        (e ≫ f).op.toLoc (by rfl))).app
        ((q.left.app (.mk (op T))).toFunctor.obj x)).hom = 𝟙 _ :=
    Iso.inv_hom_id ((Cat.Hom.toNatIso (𝒴.X.toSchPseudofunctor.mapComp' f.op.toLoc e.op.toLoc
      (e ≫ f).op.toLoc (by rfl))).app ((q.left.app (.mk (op T))).toFunctor.obj x))
  have hPnat' : ∀ {Z : 𝒴.X.toSchPseudofunctor.obj (.mk (op V))}
      (t : (𝒴.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj
        ((p.left.app (.mk (op T'))).toFunctor.obj
          ((𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x)) ⟶ Z),
      (𝒴.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.map
          ((p.left.naturality f.op.toLoc).hom.toNatTrans.app x) ≫
        (𝒴.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.map
          ((p.left.naturality f.op.toLoc).inv.toNatTrans.app x) ≫ t = t := by
    intro Z t
    have h1 : (p.left.naturality f.op.toLoc).hom.toNatTrans.app x ≫
        (p.left.naturality f.op.toLoc).inv.toNatTrans.app x = 𝟙 _ :=
      Iso.hom_inv_id ((Cat.Hom.toNatIso (p.left.naturality f.op.toLoc)).app x)
    rw [← Category.assoc, ← Functor.map_comp, h1, CategoryTheory.Functor.map_id,
      Category.id_comp]
  simp only [Category.assoc, hMp', hPnat', hMq]
  convert (Category.comp_id ((atlasCandidateIso A ψ p.left q.left ηp ηq hηp hηq e ε).hom ≫
    (𝒴.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.map
      ((q.left.naturality f.op.toLoc).hom.toNatTrans.app x))).symm using 1
  simp only [Category.assoc]
  exact rfl

end HodgeAtoms.Stack.StacksBridge
