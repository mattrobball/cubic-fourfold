module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.lift_iso
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.lift_iso.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.compare_iso.api
import StacksFrontier.CategoryTheory.Sites.Descent.RestrictedBaseDescentData

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.StacksBridge

universe u w

set_option backward.isDefEq.respectTransparency false in
/-- Pullback stability of the atlas lift comparison: transporting `atlasLiftIso` along
`g` (via the atlas naturality components) agrees, up to the atlas images of the
`schemeStack` composition comparisons, with the lift comparison at the composed maps.
Step of `def.stack_layer.stacks_bridge.stack_morphism_descent.obj_data.descent_obj`. -/
@[blueprint "def.stack_layer.stacks_bridge.stack_morphism_descent.obj_data.lift_pullback"]
theorem atlasLiftIso_pullback {S : Scheme.{u}} {𝒳 : StackOver S}
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor)
    {T V W W' : Scheme.{u}} (e : V ⟶ T)
    {x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))} {s : V ⟶ A.U}
    (ε : (A.map.app (.mk (op V))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (V ⟶ A.U)) from ⟨⟨s⟩⟩) ≅
      (𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x)
    (g : W' ⟶ W) (f₁ f₂ : W ⟶ V) (h : f₁ ≫ e = f₂ ≫ e)
    (gf₁ gf₂ : W' ⟶ V) (hgf₁ : g ≫ f₁ = gf₁) (hgf₂ : g ≫ f₂ = gf₂) :
    (A.map.app (.mk (op W'))).toFunctor.mapIso
        (asIso (((schemeStack A.U).toSchPseudofunctor.mapComp' f₁.op.toLoc g.op.toLoc
          gf₁.op.toLoc (by rw [← hgf₁]; exact rfl)).hom.toNatTrans.app
          (show ULift.{u + 1} (Discrete (V ⟶ A.U)) from ⟨⟨s⟩⟩))) ≪≫
      ((Cat.Hom.toNatIso (A.map.naturality g.op.toLoc)).app
          (((schemeStack A.U).toSchPseudofunctor.map f₁.op.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (V ⟶ A.U)) from ⟨⟨s⟩⟩)) ≪≫
        (𝒳.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.mapIso
          (atlasLiftIso A e ε f₁ f₂ h) ≪≫
        ((Cat.Hom.toNatIso (A.map.naturality g.op.toLoc)).app
          (((schemeStack A.U).toSchPseudofunctor.map f₂.op.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (V ⟶ A.U)) from ⟨⟨s⟩⟩))).symm) =
    atlasLiftIso A e ε gf₁ gf₂
        (by simp only [← hgf₁, ← hgf₂, Category.assoc, h]) ≪≫
      (A.map.app (.mk (op W'))).toFunctor.mapIso
        (asIso (((schemeStack A.U).toSchPseudofunctor.mapComp' f₂.op.toLoc g.op.toLoc
          gf₂.op.toLoc (by rw [← hgf₂]; exact rfl)).hom.toNatTrans.app
          (show ULift.{u + 1} (Discrete (V ⟶ A.U)) from ⟨⟨s⟩⟩))) := by
  subst hgf₁
  subst hgf₂
  have eqToHom_self : ∀ {Y : ↑(𝒳.X.toSchPseudofunctor.obj (.mk (op W')))} (p : Y = Y),
      eqToHom p = 𝟙 Y := by
    intro Y p
    cases p
    rfl
  have htail :
      (A.map.app (.mk (op W'))).toFunctor.map
        (((schemeStack A.U).toSchPseudofunctor.mapComp' f₂.op.toLoc g.op.toLoc
          (g ≫ f₂).op.toLoc (by exact rfl)).inv.toNatTrans.app
          (show ULift.{u + 1} (Discrete (V ⟶ A.U)) from ⟨⟨s⟩⟩)) ≫
      (A.map.app (.mk (op W'))).toFunctor.map
        (((schemeStack A.U).toSchPseudofunctor.mapComp' f₂.op.toLoc g.op.toLoc
          (g ≫ f₂).op.toLoc (by exact rfl)).hom.toNatTrans.app
          (show ULift.{u + 1} (Discrete (V ⟶ A.U)) from ⟨⟨s⟩⟩)) = 𝟙 _ := by
    have hinner :
        ((schemeStack A.U).toSchPseudofunctor.mapComp' f₂.op.toLoc g.op.toLoc
          (g ≫ f₂).op.toLoc (by exact rfl)).inv.toNatTrans.app
          (show ULift.{u + 1} (Discrete (V ⟶ A.U)) from ⟨⟨s⟩⟩) ≫
        ((schemeStack A.U).toSchPseudofunctor.mapComp' f₂.op.toLoc g.op.toLoc
          (g ≫ f₂).op.toLoc (by exact rfl)).hom.toNatTrans.app
          (show ULift.{u + 1} (Discrete (V ⟶ A.U)) from ⟨⟨s⟩⟩) = 𝟙 _ :=
      Iso.inv_hom_id_app (Cat.Hom.toNatIso ((schemeStack A.U).toSchPseudofunctor.mapComp' f₂.op.toLoc g.op.toLoc
          (g ≫ f₂).op.toLoc (by exact rfl)))
        (show ULift.{u + 1} (Discrete (V ⟶ A.U)) from ⟨⟨s⟩⟩)
    rw [← Functor.map_comp, hinner]
    simp
  have hhom₁ :
      (𝒳.X.toSchPseudofunctor.mapComp' f₁.op.toLoc g.op.toLoc
        (g ≫ f₁).op.toLoc (by exact rfl)).hom.toNatTrans.app
        ((𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x) =
      eqToHom (congrArg (fun q => (𝒳.X.toSchPseudofunctor.map q).toFunctor.obj
        ((𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x))
        (by exact rfl : (g ≫ f₁).op.toLoc = f₁.op.toLoc ≫ g.op.toLoc)) ≫
      (𝒳.X.toSchPseudofunctor.mapComp f₁.op.toLoc g.op.toLoc).hom.toNatTrans.app
        ((𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x) := by
    exact congrArg (fun φ => φ.toNatTrans.app ((𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x))
      (Stacks.CategoryTheory.Pseudofunctor.mapComp'_hom_eq 𝒳.X.toSchPseudofunctor f₁.op.toLoc g.op.toLoc (g ≫ f₁).op.toLoc (by exact rfl))
  have hhom₂ :
      (𝒳.X.toSchPseudofunctor.mapComp' f₂.op.toLoc g.op.toLoc
        (g ≫ f₂).op.toLoc (by exact rfl)).hom.toNatTrans.app
        ((𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x) =
      eqToHom (congrArg (fun q => (𝒳.X.toSchPseudofunctor.map q).toFunctor.obj
        ((𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x))
        (by exact rfl : (g ≫ f₂).op.toLoc = f₂.op.toLoc ≫ g.op.toLoc)) ≫
      (𝒳.X.toSchPseudofunctor.mapComp f₂.op.toLoc g.op.toLoc).hom.toNatTrans.app
        ((𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x) := by
    exact congrArg (fun φ => φ.toNatTrans.app ((𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x))
      (Stacks.CategoryTheory.Pseudofunctor.mapComp'_hom_eq 𝒳.X.toSchPseudofunctor f₂.op.toLoc g.op.toLoc (g ≫ f₂).op.toLoc (by exact rfl))
  have hinv₁ :
      (𝒳.X.toSchPseudofunctor.mapComp' f₁.op.toLoc g.op.toLoc
        (g ≫ f₁).op.toLoc (by exact rfl)).inv.toNatTrans.app
        ((𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x) =
      (𝒳.X.toSchPseudofunctor.mapComp f₁.op.toLoc g.op.toLoc).inv.toNatTrans.app
        ((𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x) ≫
      eqToHom (congrArg (fun q => (𝒳.X.toSchPseudofunctor.map q).toFunctor.obj
        ((𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x))
        (by exact rfl : f₁.op.toLoc ≫ g.op.toLoc = (g ≫ f₁).op.toLoc)) := by
    have hc1 : ∀ {Z : ↑(𝒳.X.toSchPseudofunctor.obj (.mk (op W')))}
        (t : ((𝒳.X.toSchPseudofunctor.map f₁.op.toLoc ≫ 𝒳.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
          ((𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x)) ⟶ Z),
        (𝒳.X.toSchPseudofunctor.mapComp' f₁.op.toLoc g.op.toLoc
          (g ≫ f₁).op.toLoc (by exact rfl)).inv.toNatTrans.app
          ((𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x) ≫
        (𝒳.X.toSchPseudofunctor.mapComp' f₁.op.toLoc g.op.toLoc
          (g ≫ f₁).op.toLoc (by exact rfl)).hom.toNatTrans.app
          ((𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x) ≫ t = t := by
      intro Z t
      rw [← Category.assoc,
        show (𝒳.X.toSchPseudofunctor.mapComp' f₁.op.toLoc g.op.toLoc
          (g ≫ f₁).op.toLoc (by exact rfl)).inv.toNatTrans.app
          ((𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x) ≫
        (𝒳.X.toSchPseudofunctor.mapComp' f₁.op.toLoc g.op.toLoc
          (g ≫ f₁).op.toLoc (by exact rfl)).hom.toNatTrans.app
          ((𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x) = 𝟙 _
          from Iso.inv_hom_id_app (Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' f₁.op.toLoc g.op.toLoc
            (g ≫ f₁).op.toLoc (by exact rfl))) ((𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x)]
      exact Category.id_comp _
    have hc2 : ∀ {Z : ↑(𝒳.X.toSchPseudofunctor.obj (.mk (op W')))}
        (t : (𝒳.X.toSchPseudofunctor.map (f₁.op.toLoc ≫ g.op.toLoc)).toFunctor.obj
          ((𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x) ⟶ Z),
        (𝒳.X.toSchPseudofunctor.mapComp f₁.op.toLoc g.op.toLoc).hom.toNatTrans.app
          ((𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x) ≫
        (𝒳.X.toSchPseudofunctor.mapComp f₁.op.toLoc g.op.toLoc).inv.toNatTrans.app
          ((𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x) ≫ t = t := by
      intro Z t
      rw [← Category.assoc,
        show (𝒳.X.toSchPseudofunctor.mapComp f₁.op.toLoc g.op.toLoc).hom.toNatTrans.app
          ((𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x) ≫
        (𝒳.X.toSchPseudofunctor.mapComp f₁.op.toLoc g.op.toLoc).inv.toNatTrans.app
          ((𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x) = 𝟙 _
          from Iso.hom_inv_id_app (Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp f₁.op.toLoc g.op.toLoc))
            ((𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x)]
      exact Category.id_comp _
    calc (𝒳.X.toSchPseudofunctor.mapComp' f₁.op.toLoc g.op.toLoc
          (g ≫ f₁).op.toLoc (by exact rfl)).inv.toNatTrans.app
          ((𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x)
        = (𝒳.X.toSchPseudofunctor.mapComp' f₁.op.toLoc g.op.toLoc
            (g ≫ f₁).op.toLoc (by exact rfl)).inv.toNatTrans.app
            ((𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x) ≫
          (𝒳.X.toSchPseudofunctor.mapComp' f₁.op.toLoc g.op.toLoc
            (g ≫ f₁).op.toLoc (by exact rfl)).hom.toNatTrans.app
            ((𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x) ≫
          ((𝒳.X.toSchPseudofunctor.mapComp f₁.op.toLoc g.op.toLoc).inv.toNatTrans.app
            ((𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x) ≫
          eqToHom (congrArg (fun q => (𝒳.X.toSchPseudofunctor.map q).toFunctor.obj
            ((𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x))
            (by exact rfl : f₁.op.toLoc ≫ g.op.toLoc = (g ≫ f₁).op.toLoc))) := by
          rw [hhom₁]
          simp only [Category.assoc]
          rw [hc2]
          simp only [eqToHom_trans, eqToHom_self, Category.comp_id]
      _ = (𝒳.X.toSchPseudofunctor.mapComp f₁.op.toLoc g.op.toLoc).inv.toNatTrans.app
            ((𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x) ≫
          eqToHom (congrArg (fun q => (𝒳.X.toSchPseudofunctor.map q).toFunctor.obj
            ((𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x))
            (by exact rfl : f₁.op.toLoc ≫ g.op.toLoc = (g ≫ f₁).op.toLoc)) := hc1 _
  have hmid : ∀ {Z : ↑(𝒳.X.toSchPseudofunctor.obj (.mk (op W')))}
      (t : (𝒳.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
        ((𝒳.X.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.obj
          ((𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x)) ⟶ Z),
      (𝒳.X.toSchPseudofunctor.mapComp' f₁.op.toLoc g.op.toLoc
        (g ≫ f₁).op.toLoc (by exact rfl)).inv.toNatTrans.app
        ((𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x) ≫
      ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp e.op.toLoc (g ≫ f₁).op.toLoc)).app x).inv ≫
      (eqToIso (congrArg (fun q : W' ⟶ T => (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x)
        (show (g ≫ f₁) ≫ e = (g ≫ f₂) ≫ e by simp only [Category.assoc, h])) ≪≫
        (Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp e.op.toLoc (g ≫ f₂).op.toLoc)).app x).hom ≫
      (𝒳.X.toSchPseudofunctor.mapComp' f₂.op.toLoc g.op.toLoc
        (g ≫ f₂).op.toLoc (by exact rfl)).hom.toNatTrans.app
        ((𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x) ≫ t =
      (𝒳.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp e.op.toLoc f₁.op.toLoc)).app x).inv ≫
      (𝒳.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
        (eqToIso (congrArg (fun q : W ⟶ T => (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) h) ≪≫
          (Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp e.op.toLoc f₂.op.toLoc)).app x).hom ≫ t := by
    intro Z t
    rw [hinv₁, hhom₂]
    have heq1 : eqToHom (congrArg (fun q => (𝒳.X.toSchPseudofunctor.map q).toFunctor.obj
        ((𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x))
        (by exact rfl : f₁.op.toLoc ≫ g.op.toLoc = (g ≫ f₁).op.toLoc)) = 𝟙 _ := rfl
    have heq2 : eqToHom (congrArg (fun q => (𝒳.X.toSchPseudofunctor.map q).toFunctor.obj
        ((𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x))
        (by exact rfl : (g ≫ f₂).op.toLoc = f₂.op.toLoc ≫ g.op.toLoc)) = 𝟙 _ := rfl
    erw [heq1, heq2, Category.id_comp, Category.comp_id]
    have ha1 := Pseudofunctor.mapComp_assoc_left_inv_app 𝒳.X.toSchPseudofunctor
      e.op.toLoc f₁.op.toLoc g.op.toLoc x
    have ha2 := Pseudofunctor.mapComp_assoc_left_hom_app 𝒳.X.toSchPseudofunctor
      e.op.toLoc f₂.op.toLoc g.op.toLoc x
    have hw := Pseudofunctor.map₂_whisker_right_app 𝒳.X.toSchPseudofunctor
      (eqToHom (congrArg (fun q : W ⟶ T => q.op.toLoc) h)) g.op.toLoc x
    simp only [Stacks.CategoryTheory.Pseudofunctor.map₂_eq_eqToHom, Cat.Hom₂.comp_app, Cat.eqToHom_app] at ha1 ha2 hw
    have ha1_0 : (𝒳.X.toSchPseudofunctor.mapComp f₁.op.toLoc g.op.toLoc).inv.toNatTrans.app
          ((𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x) ≫
        (𝒳.X.toSchPseudofunctor.mapComp e.op.toLoc (f₁.op.toLoc ≫ g.op.toLoc)).inv.toNatTrans.app x ≫
        (eqToHom (congrArg (fun q : W' ⟶ T => (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) (Category.assoc g f₁ e)) : (𝒳.X.toSchPseudofunctor.map ((g ≫ f₁) ≫ e).op.toLoc).toFunctor.obj x ⟶ (𝒳.X.toSchPseudofunctor.map (g ≫ (f₁ ≫ e)).op.toLoc).toFunctor.obj x) =
      (𝒳.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
          ((𝒳.X.toSchPseudofunctor.mapComp e.op.toLoc f₁.op.toLoc).inv.toNatTrans.app x) ≫
        (𝒳.X.toSchPseudofunctor.mapComp (e.op.toLoc ≫ f₁.op.toLoc) g.op.toLoc).inv.toNatTrans.app x :=
      ha1.symm
    have ha2_0 : (eqToHom (congrArg (fun q : W' ⟶ T => (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) (Category.assoc g f₂ e).symm) : (𝒳.X.toSchPseudofunctor.map (g ≫ (f₂ ≫ e)).op.toLoc).toFunctor.obj x ⟶ (𝒳.X.toSchPseudofunctor.map ((g ≫ f₂) ≫ e).op.toLoc).toFunctor.obj x) ≫
        (𝒳.X.toSchPseudofunctor.mapComp e.op.toLoc (f₂.op.toLoc ≫ g.op.toLoc)).hom.toNatTrans.app x ≫
        (𝒳.X.toSchPseudofunctor.mapComp f₂.op.toLoc g.op.toLoc).hom.toNatTrans.app
          ((𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x) =
      (𝒳.X.toSchPseudofunctor.mapComp (e.op.toLoc ≫ f₂.op.toLoc) g.op.toLoc).hom.toNatTrans.app x ≫
        (𝒳.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
          ((𝒳.X.toSchPseudofunctor.mapComp e.op.toLoc f₂.op.toLoc).hom.toNatTrans.app x) :=
      ha2.symm
    have ha1'a : ∀ {Y : ↑(𝒳.X.toSchPseudofunctor.obj (.mk (op W')))}
        (u : (𝒳.X.toSchPseudofunctor.map ((e.op.toLoc ≫ f₁.op.toLoc) ≫ g.op.toLoc)).toFunctor.obj x ⟶ Y),
        (𝒳.X.toSchPseudofunctor.mapComp f₁.op.toLoc g.op.toLoc).inv.toNatTrans.app
          ((𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x) ≫
        (𝒳.X.toSchPseudofunctor.mapComp e.op.toLoc (f₁.op.toLoc ≫ g.op.toLoc)).inv.toNatTrans.app x ≫ u =
        (𝒳.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
          ((𝒳.X.toSchPseudofunctor.mapComp e.op.toLoc f₁.op.toLoc).inv.toNatTrans.app x) ≫
        (𝒳.X.toSchPseudofunctor.mapComp (e.op.toLoc ≫ f₁.op.toLoc) g.op.toLoc).inv.toNatTrans.app x ≫
        (eqToHom (congrArg (fun q : W' ⟶ T => (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) (Category.assoc g f₁ e).symm) : (𝒳.X.toSchPseudofunctor.map (g ≫ (f₁ ≫ e)).op.toLoc).toFunctor.obj x ⟶ (𝒳.X.toSchPseudofunctor.map ((g ≫ f₁) ≫ e).op.toLoc).toFunctor.obj x) ≫ u := by
      intro Y u
      calc (𝒳.X.toSchPseudofunctor.mapComp f₁.op.toLoc g.op.toLoc).inv.toNatTrans.app
            ((𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x) ≫
          (𝒳.X.toSchPseudofunctor.mapComp e.op.toLoc (f₁.op.toLoc ≫ g.op.toLoc)).inv.toNatTrans.app x ≫ u
          = ((𝒳.X.toSchPseudofunctor.mapComp f₁.op.toLoc g.op.toLoc).inv.toNatTrans.app
              ((𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x) ≫
            (𝒳.X.toSchPseudofunctor.mapComp e.op.toLoc (f₁.op.toLoc ≫ g.op.toLoc)).inv.toNatTrans.app x ≫
            (eqToHom (congrArg (fun q : W' ⟶ T => (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) (Category.assoc g f₁ e)) : (𝒳.X.toSchPseudofunctor.map ((g ≫ f₁) ≫ e).op.toLoc).toFunctor.obj x ⟶ (𝒳.X.toSchPseudofunctor.map (g ≫ (f₁ ≫ e)).op.toLoc).toFunctor.obj x)) ≫
            (eqToHom (congrArg (fun q : W' ⟶ T => (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) (Category.assoc g f₁ e).symm) : (𝒳.X.toSchPseudofunctor.map (g ≫ (f₁ ≫ e)).op.toLoc).toFunctor.obj x ⟶ (𝒳.X.toSchPseudofunctor.map ((g ≫ f₁) ≫ e).op.toLoc).toFunctor.obj x) ≫ u := by
            simp only [Category.assoc]
            rw [eqToHom_trans_assoc, eqToHom_self]
            erw [Category.id_comp]
        _ = (𝒳.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
              ((𝒳.X.toSchPseudofunctor.mapComp e.op.toLoc f₁.op.toLoc).inv.toNatTrans.app x) ≫
            (𝒳.X.toSchPseudofunctor.mapComp (e.op.toLoc ≫ f₁.op.toLoc) g.op.toLoc).inv.toNatTrans.app x ≫
            (eqToHom (congrArg (fun q : W' ⟶ T => (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) (Category.assoc g f₁ e).symm) : (𝒳.X.toSchPseudofunctor.map (g ≫ (f₁ ≫ e)).op.toLoc).toFunctor.obj x ⟶ (𝒳.X.toSchPseudofunctor.map ((g ≫ f₁) ≫ e).op.toLoc).toFunctor.obj x) ≫ u := by
            rw [ha1_0]
            simp only [Category.assoc]
    have ha2'a : ∀ {Y Z : ↑(𝒳.X.toSchPseudofunctor.obj (.mk (op W')))}
        (s : Y ⟶ (𝒳.X.toSchPseudofunctor.map ((e.op.toLoc ≫ f₂.op.toLoc) ≫ g.op.toLoc)).toFunctor.obj x)
        (u : (𝒳.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
          ((𝒳.X.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.obj
            ((𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x)) ⟶ Z),
        s ≫ (𝒳.X.toSchPseudofunctor.mapComp e.op.toLoc (f₂.op.toLoc ≫ g.op.toLoc)).hom.toNatTrans.app x ≫
        (𝒳.X.toSchPseudofunctor.mapComp f₂.op.toLoc g.op.toLoc).hom.toNatTrans.app
          ((𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x) ≫ u =
        s ≫ (eqToHom (congrArg (fun q : W' ⟶ T => (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) (Category.assoc g f₂ e)) : (𝒳.X.toSchPseudofunctor.map ((g ≫ f₂) ≫ e).op.toLoc).toFunctor.obj x ⟶ (𝒳.X.toSchPseudofunctor.map (g ≫ (f₂ ≫ e)).op.toLoc).toFunctor.obj x) ≫
        (𝒳.X.toSchPseudofunctor.mapComp (e.op.toLoc ≫ f₂.op.toLoc) g.op.toLoc).hom.toNatTrans.app x ≫
        (𝒳.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
          ((𝒳.X.toSchPseudofunctor.mapComp e.op.toLoc f₂.op.toLoc).hom.toNatTrans.app x) ≫ u := by
      intro Y Z s u
      calc s ≫ (𝒳.X.toSchPseudofunctor.mapComp e.op.toLoc (f₂.op.toLoc ≫ g.op.toLoc)).hom.toNatTrans.app x ≫
            (𝒳.X.toSchPseudofunctor.mapComp f₂.op.toLoc g.op.toLoc).hom.toNatTrans.app
              ((𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x) ≫ u
          = s ≫ (eqToHom (congrArg (fun q : W' ⟶ T => (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) (Category.assoc g f₂ e)) : (𝒳.X.toSchPseudofunctor.map ((g ≫ f₂) ≫ e).op.toLoc).toFunctor.obj x ⟶ (𝒳.X.toSchPseudofunctor.map (g ≫ (f₂ ≫ e)).op.toLoc).toFunctor.obj x) ≫
            ((eqToHom (congrArg (fun q : W' ⟶ T => (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) (Category.assoc g f₂ e).symm) : (𝒳.X.toSchPseudofunctor.map (g ≫ (f₂ ≫ e)).op.toLoc).toFunctor.obj x ⟶ (𝒳.X.toSchPseudofunctor.map ((g ≫ f₂) ≫ e).op.toLoc).toFunctor.obj x) ≫
            (𝒳.X.toSchPseudofunctor.mapComp e.op.toLoc (f₂.op.toLoc ≫ g.op.toLoc)).hom.toNatTrans.app x ≫
            (𝒳.X.toSchPseudofunctor.mapComp f₂.op.toLoc g.op.toLoc).hom.toNatTrans.app
              ((𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x)) ≫ u := by
            simp only [Category.assoc]
            rw [eqToHom_trans_assoc, eqToHom_self]
            erw [Category.id_comp]
        _ = s ≫ (eqToHom (congrArg (fun q : W' ⟶ T => (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) (Category.assoc g f₂ e)) : (𝒳.X.toSchPseudofunctor.map ((g ≫ f₂) ≫ e).op.toLoc).toFunctor.obj x ⟶ (𝒳.X.toSchPseudofunctor.map (g ≫ (f₂ ≫ e)).op.toLoc).toFunctor.obj x) ≫
            (𝒳.X.toSchPseudofunctor.mapComp (e.op.toLoc ≫ f₂.op.toLoc) g.op.toLoc).hom.toNatTrans.app x ≫
            (𝒳.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
              ((𝒳.X.toSchPseudofunctor.mapComp e.op.toLoc f₂.op.toLoc).hom.toNatTrans.app x) ≫ u := by
            rw [ha2_0]
            simp only [Category.assoc]
    have hw0 : (eqToHom (congrArg (fun q : W' ⟶ T => (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) (congrArg (g ≫ ·) h)) : (𝒳.X.toSchPseudofunctor.map (g ≫ (f₁ ≫ e)).op.toLoc).toFunctor.obj x ⟶ (𝒳.X.toSchPseudofunctor.map (g ≫ (f₂ ≫ e)).op.toLoc).toFunctor.obj x) =
        (𝒳.X.toSchPseudofunctor.mapComp (e.op.toLoc ≫ f₁.op.toLoc) g.op.toLoc).hom.toNatTrans.app x ≫
        (𝒳.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
          ((eqToHom (congrArg (fun q : W ⟶ T => (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) h) : (𝒳.X.toSchPseudofunctor.map (f₁ ≫ e).op.toLoc).toFunctor.obj x ⟶ (𝒳.X.toSchPseudofunctor.map (f₂ ≫ e).op.toLoc).toFunctor.obj x)) ≫
        (𝒳.X.toSchPseudofunctor.mapComp (e.op.toLoc ≫ f₂.op.toLoc) g.op.toLoc).inv.toNatTrans.app x :=
      hw
    have hw' : (𝒳.X.toSchPseudofunctor.mapComp (e.op.toLoc ≫ f₁.op.toLoc) g.op.toLoc).inv.toNatTrans.app x ≫
        (eqToHom (congrArg (fun q : W' ⟶ T => (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) (congrArg (g ≫ ·) h)) : (𝒳.X.toSchPseudofunctor.map (g ≫ (f₁ ≫ e)).op.toLoc).toFunctor.obj x ⟶ (𝒳.X.toSchPseudofunctor.map (g ≫ (f₂ ≫ e)).op.toLoc).toFunctor.obj x) ≫
        (𝒳.X.toSchPseudofunctor.mapComp (e.op.toLoc ≫ f₂.op.toLoc) g.op.toLoc).hom.toNatTrans.app x =
      (𝒳.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
        ((eqToHom (congrArg (fun q : W ⟶ T => (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) h) : (𝒳.X.toSchPseudofunctor.map (f₁ ≫ e).op.toLoc).toFunctor.obj x ⟶ (𝒳.X.toSchPseudofunctor.map (f₂ ≫ e).op.toLoc).toFunctor.obj x)) := by
      have hc_a1 : ∀ {Z : ↑(𝒳.X.toSchPseudofunctor.obj (.mk (op W')))}
          (t : ((𝒳.X.toSchPseudofunctor.map (e.op.toLoc ≫ f₁.op.toLoc) ≫ 𝒳.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x) ⟶ Z),
          (𝒳.X.toSchPseudofunctor.mapComp (e.op.toLoc ≫ f₁.op.toLoc) g.op.toLoc).inv.toNatTrans.app x ≫
          (𝒳.X.toSchPseudofunctor.mapComp (e.op.toLoc ≫ f₁.op.toLoc) g.op.toLoc).hom.toNatTrans.app x ≫ t = t := by
        intro Z t
        rw [← Category.assoc,
          show (𝒳.X.toSchPseudofunctor.mapComp (e.op.toLoc ≫ f₁.op.toLoc) g.op.toLoc).inv.toNatTrans.app x ≫
          (𝒳.X.toSchPseudofunctor.mapComp (e.op.toLoc ≫ f₁.op.toLoc) g.op.toLoc).hom.toNatTrans.app x = 𝟙 _
            from Iso.inv_hom_id_app (Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp (e.op.toLoc ≫ f₁.op.toLoc) g.op.toLoc)) x]
        exact Category.id_comp _
      have hc_a2 :
          (𝒳.X.toSchPseudofunctor.mapComp (e.op.toLoc ≫ f₂.op.toLoc) g.op.toLoc).inv.toNatTrans.app x ≫
          (𝒳.X.toSchPseudofunctor.mapComp (e.op.toLoc ≫ f₂.op.toLoc) g.op.toLoc).hom.toNatTrans.app x = 𝟙 _ :=
        Iso.inv_hom_id_app (Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp (e.op.toLoc ≫ f₂.op.toLoc) g.op.toLoc)) x
      calc (𝒳.X.toSchPseudofunctor.mapComp (e.op.toLoc ≫ f₁.op.toLoc) g.op.toLoc).inv.toNatTrans.app x ≫
            (eqToHom (congrArg (fun q : W' ⟶ T => (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) (congrArg (g ≫ ·) h)) : (𝒳.X.toSchPseudofunctor.map (g ≫ (f₁ ≫ e)).op.toLoc).toFunctor.obj x ⟶ (𝒳.X.toSchPseudofunctor.map (g ≫ (f₂ ≫ e)).op.toLoc).toFunctor.obj x) ≫
            (𝒳.X.toSchPseudofunctor.mapComp (e.op.toLoc ≫ f₂.op.toLoc) g.op.toLoc).hom.toNatTrans.app x
          = (𝒳.X.toSchPseudofunctor.mapComp (e.op.toLoc ≫ f₁.op.toLoc) g.op.toLoc).inv.toNatTrans.app x ≫
            ((𝒳.X.toSchPseudofunctor.mapComp (e.op.toLoc ≫ f₁.op.toLoc) g.op.toLoc).hom.toNatTrans.app x ≫
            (𝒳.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
              ((eqToHom (congrArg (fun q : W ⟶ T => (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) h) : (𝒳.X.toSchPseudofunctor.map (f₁ ≫ e).op.toLoc).toFunctor.obj x ⟶ (𝒳.X.toSchPseudofunctor.map (f₂ ≫ e).op.toLoc).toFunctor.obj x)) ≫
            (𝒳.X.toSchPseudofunctor.mapComp (e.op.toLoc ≫ f₂.op.toLoc) g.op.toLoc).inv.toNatTrans.app x) ≫
            (𝒳.X.toSchPseudofunctor.mapComp (e.op.toLoc ≫ f₂.op.toLoc) g.op.toLoc).hom.toNatTrans.app x := by
            rw [hw0]
        _ = (𝒳.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
              ((eqToHom (congrArg (fun q : W ⟶ T => (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) h) : (𝒳.X.toSchPseudofunctor.map (f₁ ≫ e).op.toLoc).toFunctor.obj x ⟶ (𝒳.X.toSchPseudofunctor.map (f₂ ≫ e).op.toLoc).toFunctor.obj x)) := by
            simp only [Category.assoc]
            rw [hc_a1, hc_a2]
            exact Category.comp_id _
    calc (𝒳.X.toSchPseudofunctor.mapComp f₁.op.toLoc g.op.toLoc).inv.toNatTrans.app
          ((𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x) ≫
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp e.op.toLoc (g ≫ f₁).op.toLoc)).app x).inv ≫
        (eqToIso (congrArg (fun q : W' ⟶ T => (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x)
          (show (g ≫ f₁) ≫ e = (g ≫ f₂) ≫ e by simp only [Category.assoc, h])) ≪≫
          (Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp e.op.toLoc (g ≫ f₂).op.toLoc)).app x).hom ≫
        (𝒳.X.toSchPseudofunctor.mapComp f₂.op.toLoc g.op.toLoc).hom.toNatTrans.app
          ((𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x) ≫ t
        = (𝒳.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
            ((𝒳.X.toSchPseudofunctor.mapComp e.op.toLoc f₁.op.toLoc).inv.toNatTrans.app x) ≫
          (𝒳.X.toSchPseudofunctor.mapComp (e.op.toLoc ≫ f₁.op.toLoc) g.op.toLoc).inv.toNatTrans.app x ≫
          (eqToHom (congrArg (fun q : W' ⟶ T => (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) (Category.assoc g f₁ e).symm) : (𝒳.X.toSchPseudofunctor.map (g ≫ (f₁ ≫ e)).op.toLoc).toFunctor.obj x ⟶ (𝒳.X.toSchPseudofunctor.map ((g ≫ f₁) ≫ e).op.toLoc).toFunctor.obj x) ≫
          (eqToIso (congrArg (fun q : W' ⟶ T => (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x)
            (show (g ≫ f₁) ≫ e = (g ≫ f₂) ≫ e by simp only [Category.assoc, h])) ≪≫
            (Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp e.op.toLoc (g ≫ f₂).op.toLoc)).app x).hom ≫
          (𝒳.X.toSchPseudofunctor.mapComp f₂.op.toLoc g.op.toLoc).hom.toNatTrans.app
            ((𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x) ≫ t := ha1'a _
      _ = (𝒳.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
            ((𝒳.X.toSchPseudofunctor.mapComp e.op.toLoc f₁.op.toLoc).inv.toNatTrans.app x) ≫
          (𝒳.X.toSchPseudofunctor.mapComp (e.op.toLoc ≫ f₁.op.toLoc) g.op.toLoc).inv.toNatTrans.app x ≫
          (eqToHom (congrArg (fun q : W' ⟶ T => (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) (Category.assoc g f₁ e).symm) : (𝒳.X.toSchPseudofunctor.map (g ≫ (f₁ ≫ e)).op.toLoc).toFunctor.obj x ⟶ (𝒳.X.toSchPseudofunctor.map ((g ≫ f₁) ≫ e).op.toLoc).toFunctor.obj x) ≫
          (eqToHom (congrArg (fun q : W' ⟶ T => (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) (show (g ≫ f₁) ≫ e = (g ≫ f₂) ≫ e by simp only [Category.assoc, h])) : (𝒳.X.toSchPseudofunctor.map ((g ≫ f₁) ≫ e).op.toLoc).toFunctor.obj x ⟶ (𝒳.X.toSchPseudofunctor.map ((g ≫ f₂) ≫ e).op.toLoc).toFunctor.obj x) ≫
          (𝒳.X.toSchPseudofunctor.mapComp e.op.toLoc (f₂.op.toLoc ≫ g.op.toLoc)).hom.toNatTrans.app x ≫
          (𝒳.X.toSchPseudofunctor.mapComp f₂.op.toLoc g.op.toLoc).hom.toNatTrans.app
            ((𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x) ≫ t := by
          simp only [Iso.trans_hom, eqToIso.hom, Category.assoc]
          try rfl
      _ = (𝒳.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
            ((𝒳.X.toSchPseudofunctor.mapComp e.op.toLoc f₁.op.toLoc).inv.toNatTrans.app x) ≫
          (𝒳.X.toSchPseudofunctor.mapComp (e.op.toLoc ≫ f₁.op.toLoc) g.op.toLoc).inv.toNatTrans.app x ≫
          (eqToHom (congrArg (fun q : W' ⟶ T => (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) (Category.assoc g f₁ e).symm) : (𝒳.X.toSchPseudofunctor.map (g ≫ (f₁ ≫ e)).op.toLoc).toFunctor.obj x ⟶ (𝒳.X.toSchPseudofunctor.map ((g ≫ f₁) ≫ e).op.toLoc).toFunctor.obj x) ≫
          (eqToHom (congrArg (fun q : W' ⟶ T => (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) (show (g ≫ f₁) ≫ e = (g ≫ f₂) ≫ e by simp only [Category.assoc, h])) : (𝒳.X.toSchPseudofunctor.map ((g ≫ f₁) ≫ e).op.toLoc).toFunctor.obj x ⟶ (𝒳.X.toSchPseudofunctor.map ((g ≫ f₂) ≫ e).op.toLoc).toFunctor.obj x) ≫
          (eqToHom (congrArg (fun q : W' ⟶ T => (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) (Category.assoc g f₂ e)) : (𝒳.X.toSchPseudofunctor.map ((g ≫ f₂) ≫ e).op.toLoc).toFunctor.obj x ⟶ (𝒳.X.toSchPseudofunctor.map (g ≫ (f₂ ≫ e)).op.toLoc).toFunctor.obj x) ≫
          (𝒳.X.toSchPseudofunctor.mapComp (e.op.toLoc ≫ f₂.op.toLoc) g.op.toLoc).hom.toNatTrans.app x ≫
          (𝒳.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
            ((𝒳.X.toSchPseudofunctor.mapComp e.op.toLoc f₂.op.toLoc).hom.toNatTrans.app x) ≫ t := congrArg (fun w => (𝒳.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map ((𝒳.X.toSchPseudofunctor.mapComp e.op.toLoc f₁.op.toLoc).inv.toNatTrans.app x) ≫ (𝒳.X.toSchPseudofunctor.mapComp (e.op.toLoc ≫ f₁.op.toLoc) g.op.toLoc).inv.toNatTrans.app x ≫ (eqToHom (congrArg (fun q : W' ⟶ T => (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) (Category.assoc g f₁ e).symm) : (𝒳.X.toSchPseudofunctor.map (g ≫ (f₁ ≫ e)).op.toLoc).toFunctor.obj x ⟶ (𝒳.X.toSchPseudofunctor.map ((g ≫ f₁) ≫ e).op.toLoc).toFunctor.obj x) ≫ w) (ha2'a (eqToHom (congrArg (fun q : W' ⟶ T => (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) (show (g ≫ f₁) ≫ e = (g ≫ f₂) ≫ e by simp only [Category.assoc, h])) : (𝒳.X.toSchPseudofunctor.map ((g ≫ f₁) ≫ e).op.toLoc).toFunctor.obj x ⟶ (𝒳.X.toSchPseudofunctor.map ((g ≫ f₂) ≫ e).op.toLoc).toFunctor.obj x) t)
      _ = (𝒳.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
            ((𝒳.X.toSchPseudofunctor.mapComp e.op.toLoc f₁.op.toLoc).inv.toNatTrans.app x) ≫
          ((𝒳.X.toSchPseudofunctor.mapComp (e.op.toLoc ≫ f₁.op.toLoc) g.op.toLoc).inv.toNatTrans.app x ≫
          (eqToHom (congrArg (fun q : W' ⟶ T => (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) (congrArg (g ≫ ·) h)) : (𝒳.X.toSchPseudofunctor.map (g ≫ (f₁ ≫ e)).op.toLoc).toFunctor.obj x ⟶ (𝒳.X.toSchPseudofunctor.map (g ≫ (f₂ ≫ e)).op.toLoc).toFunctor.obj x) ≫
          (𝒳.X.toSchPseudofunctor.mapComp (e.op.toLoc ≫ f₂.op.toLoc) g.op.toLoc).hom.toNatTrans.app x) ≫
          (𝒳.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
            ((𝒳.X.toSchPseudofunctor.mapComp e.op.toLoc f₂.op.toLoc).hom.toNatTrans.app x) ≫ t := by
          erw [eqToHom_trans_assoc, eqToHom_trans_assoc]
          erw [Category.assoc ((𝒳.X.toSchPseudofunctor.mapComp (e.op.toLoc ≫ f₁.op.toLoc) g.op.toLoc).inv.toNatTrans.app x) ((eqToHom (congrArg (fun q : W' ⟶ T => (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) (congrArg (g ≫ ·) h)) : (𝒳.X.toSchPseudofunctor.map (g ≫ (f₁ ≫ e)).op.toLoc).toFunctor.obj x ⟶ (𝒳.X.toSchPseudofunctor.map (g ≫ (f₂ ≫ e)).op.toLoc).toFunctor.obj x) ≫ (𝒳.X.toSchPseudofunctor.mapComp (e.op.toLoc ≫ f₂.op.toLoc) g.op.toLoc).hom.toNatTrans.app x) ((𝒳.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map ((𝒳.X.toSchPseudofunctor.mapComp e.op.toLoc f₂.op.toLoc).hom.toNatTrans.app x) ≫ t), Category.assoc (eqToHom (congrArg (fun q : W' ⟶ T => (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) (congrArg (g ≫ ·) h)) : (𝒳.X.toSchPseudofunctor.map (g ≫ (f₁ ≫ e)).op.toLoc).toFunctor.obj x ⟶ (𝒳.X.toSchPseudofunctor.map (g ≫ (f₂ ≫ e)).op.toLoc).toFunctor.obj x) ((𝒳.X.toSchPseudofunctor.mapComp (e.op.toLoc ≫ f₂.op.toLoc) g.op.toLoc).hom.toNatTrans.app x) ((𝒳.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map ((𝒳.X.toSchPseudofunctor.mapComp e.op.toLoc f₂.op.toLoc).hom.toNatTrans.app x) ≫ t)]
          try rfl
      _ = (𝒳.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
            (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp e.op.toLoc f₁.op.toLoc)).app x).inv) ≫
          (𝒳.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
            (eqToIso (congrArg (fun q : W ⟶ T => (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) h) ≪≫
              (Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp e.op.toLoc f₂.op.toLoc)).app x).hom ≫ t := by
          simp only [Iso.trans_hom, eqToIso.hom, Functor.map_comp]
          erw [← hw']
          simp only [Category.assoc]
          try rfl
          try rfl
  apply Iso.ext
  simp only [atlasLiftIso_eq, atlasCompareIso_eq, Iso.trans_hom, Functor.mapIso_hom,
    Iso.symm_hom, Functor.map_comp, Category.assoc]
  have hnat₁ : ((Cat.Hom.toNatIso (A.map.naturality (g ≫ f₁).op.toLoc)).app
        (show ULift.{u + 1} (Discrete (V ⟶ A.U)) from ⟨⟨s⟩⟩)).hom =
      (A.map.app (.mk (op W'))).toFunctor.map
        (((schemeStack A.U).toSchPseudofunctor.mapComp' f₁.op.toLoc g.op.toLoc
          (g ≫ f₁).op.toLoc (by exact rfl)).hom.toNatTrans.app
          (show ULift.{u + 1} (Discrete (V ⟶ A.U)) from ⟨⟨s⟩⟩)) ≫
      ((Cat.Hom.toNatIso (A.map.naturality g.op.toLoc)).app
        (((schemeStack A.U).toSchPseudofunctor.map f₁.op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (V ⟶ A.U)) from ⟨⟨s⟩⟩))).hom ≫
      (𝒳.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
        (((Cat.Hom.toNatIso (A.map.naturality f₁.op.toLoc)).app
          (show ULift.{u + 1} (Discrete (V ⟶ A.U)) from ⟨⟨s⟩⟩)).hom) ≫
      (𝒳.X.toSchPseudofunctor.mapComp' f₁.op.toLoc g.op.toLoc
        (g ≫ f₁).op.toLoc (by exact rfl)).inv.toNatTrans.app
        ((A.map.app (.mk (op V))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (V ⟶ A.U)) from ⟨⟨s⟩⟩)) := by
    exact Pseudofunctor.StrongTrans.naturality_comp'_hom_app A.map f₁.op.toLoc g.op.toLoc
      (g ≫ f₁).op.toLoc (by exact rfl)
      (show ULift.{u + 1} (Discrete (V ⟶ A.U)) from ⟨⟨s⟩⟩)
  have hnat₂ : ((Cat.Hom.toNatIso (A.map.naturality (g ≫ f₂).op.toLoc)).app
        (show ULift.{u + 1} (Discrete (V ⟶ A.U)) from ⟨⟨s⟩⟩)).inv =
      (𝒳.X.toSchPseudofunctor.mapComp' f₂.op.toLoc g.op.toLoc
        (g ≫ f₂).op.toLoc (by exact rfl)).hom.toNatTrans.app
        ((A.map.app (.mk (op V))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (V ⟶ A.U)) from ⟨⟨s⟩⟩)) ≫
      (𝒳.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
        (((Cat.Hom.toNatIso (A.map.naturality f₂.op.toLoc)).app
          (show ULift.{u + 1} (Discrete (V ⟶ A.U)) from ⟨⟨s⟩⟩)).inv) ≫
      ((Cat.Hom.toNatIso (A.map.naturality g.op.toLoc)).app
        (((schemeStack A.U).toSchPseudofunctor.map f₂.op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (V ⟶ A.U)) from ⟨⟨s⟩⟩))).inv ≫
      (A.map.app (.mk (op W'))).toFunctor.map
        (((schemeStack A.U).toSchPseudofunctor.mapComp' f₂.op.toLoc g.op.toLoc
          (g ≫ f₂).op.toLoc (by exact rfl)).inv.toNatTrans.app
          (show ULift.{u + 1} (Discrete (V ⟶ A.U)) from ⟨⟨s⟩⟩)) := by
    exact Pseudofunctor.StrongTrans.naturality_comp'_inv_app A.map f₂.op.toLoc g.op.toLoc
      (g ≫ f₂).op.toLoc (by exact rfl)
      (show ULift.{u + 1} (Discrete (V ⟶ A.U)) from ⟨⟨s⟩⟩)
  rw [hnat₁, hnat₂]
  simp only [Category.assoc]
  rw [← (𝒳.X.toSchPseudofunctor.mapComp' f₁.op.toLoc g.op.toLoc
      (g ≫ f₁).op.toLoc (by exact rfl)).inv.toNatTrans.naturality_assoc ε.hom,
    (𝒳.X.toSchPseudofunctor.mapComp' f₂.op.toLoc g.op.toLoc
      (g ≫ f₂).op.toLoc (by exact rfl)).hom.toNatTrans.naturality_assoc ε.inv]
  simp only [asIso_hom, Cat.Hom.comp_toFunctor, Functor.comp_map, Functor.comp_obj,
    Category.assoc]
  rw [htail]
  erw [Category.comp_id]
  simp only [Iso.trans_hom, eqToIso.hom, Functor.map_comp, Category.assoc] at hmid ⊢
  erw [hmid]
end HodgeAtoms.Stack.StacksBridge
