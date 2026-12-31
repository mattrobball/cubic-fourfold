module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import StacksFrontier.AlgebraicGeometry.Chow.BivariantLemmas.LocalizedChernCompositionBaseChange

public section

open CategoryTheory Bicategory AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

private lemma ofPresheaf_hom_eq {U : Scheme.{u}} {bb : Scheme.{u}ᵒᵖ}
    {x y : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).obj ⟨bb⟩} (φ ψ : x ⟶ y) :
    φ = ψ := by
  rcases φ with ⟨φ⟩
  rcases ψ with ⟨ψ⟩
  rfl

private lemma eqToHom_cancel4 {C : Type*} [Category C] {a b c d : C}
    (h1 : a = b) (h2 : b = c) (h3 : c = b) (h4 : b = a) (f : a ⟶ d) :
    eqToHom h1 ≫ eqToHom h2 ≫ eqToHom h3 ≫ eqToHom h4 ≫ f = f := by
  subst h1 h2
  simp only [eqToHom_refl, Category.id_comp]

private def catPullbackFstIso {C D E : Type*} [Category C] [Category D] [Category E]
    {F : C ⥤ E} {G : D ⥤ E} {x y : CategoricalPullback F G} (e : x ≅ y) :
    x.fst ≅ y.fst where
  hom := e.hom.fst
  inv := e.inv.fst
  hom_inv_id := congrArg CategoricalPullback.Hom.fst e.hom_inv_id
  inv_hom_id := congrArg CategoricalPullback.Hom.fst e.inv_hom_id

private lemma catPullback_map_eqToHom_fst {C D E I : Type*} [Category C] [Category D]
    [Category E] [Category I] {F : C ⥤ E} {G : D ⥤ E} (H : I ⥤ CategoricalPullback F G)
    {i j : I} (h : i = j) :
    (H.map (eqToHom h)).fst = eqToHom (congrArg (fun k => (H.obj k).fst) h) := by
  subst h
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id]
  rfl

private def mkCatPullbackFunctor
    {C₁ D₁ E₁ C₂ D₂ E₂ : Type*}
    [Category C₁] [Category D₁] [Category E₁]
    [Category C₂] [Category D₂] [Category E₂]
    {F₁ : C₁ ⥤ E₁} {G₁ : D₁ ⥤ E₁}
    {F₂ : C₂ ⥤ E₂} {G₂ : D₂ ⥤ E₂}
    (hSubC : ∀ {a b : C₂} (f g : a ⟶ b), f = g)
    (hSubD : ∀ {a b : D₂} (f g : a ⟶ b), f = g)
    (objFst : CategoricalPullback F₁ G₁ → C₂)
    (objSnd : CategoricalPullback F₁ G₁ → D₂)
    (objIso : ∀ x, F₂.obj (objFst x) ≅ G₂.obj (objSnd x))
    (mapFst : ∀ {x y : CategoricalPullback F₁ G₁}, (x ⟶ y) → (objFst x ⟶ objFst y))
    (mapSnd : ∀ {x y : CategoricalPullback F₁ G₁}, (x ⟶ y) → (objSnd x ⟶ objSnd y))
    (mapW : ∀ {x y : CategoricalPullback F₁ G₁} (φ : x ⟶ y),
      F₂.map (mapFst φ) ≫ (objIso y).hom = (objIso x).hom ≫ G₂.map (mapSnd φ)) :
    CategoricalPullback F₁ G₁ ⥤ CategoricalPullback F₂ G₂ where
  obj x := ⟨objFst x, objSnd x, objIso x⟩
  map φ := ⟨mapFst φ, mapSnd φ, mapW φ⟩
  map_id _ := CategoricalPullback.hom_ext (hSubC _ _) (hSubD _ _)
  map_comp _ _ := CategoricalPullback.hom_ext (hSubC _ _) (hSubD _ _)

private def mkCatPullbackNatIso
    {I C D E : Type*} [Category I] [Category C] [Category D] [Category E]
    {F : C ⥤ E} {G : D ⥤ E}
    (H₁ H₂ : I ⥤ CategoricalPullback F G)
    (hSubC : ∀ {a b : C} (f g : a ⟶ b), f = g)
    (hSubD : ∀ {a b : D} (f g : a ⟶ b), f = g)
    (app : ∀ x : I, H₁.obj x ≅ H₂.obj x) :
    H₁ ≅ H₂ :=
  NatIso.ofComponents app (fun _ => CategoricalPullback.hom_ext (hSubC _ _) (hSubD _ _))

private noncomputable def yoneda_ofPresheaf_comp {U V W : Scheme.{u}} (f : U ⟶ V) (g : V ⟶ W) :
    ofPresheafHom (yoneda.map f) ≫ ofPresheafHom (yoneda.map g) ≅
      ofPresheafHom (yoneda.map (f ≫ g)) :=
  (CategoryTheory.Pseudofunctor.ofPresheafMapComp.{u + 1} (yoneda.map f) (yoneda.map g)).symm ≪≫
    eqToIso (congrArg ofPresheafHom (yoneda.map_comp f g).symm)

private noncomputable def tZCell
    {X S : StackInGroupoids.{u}} (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    {T Z W : Scheme.{u}}
    (t : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T) ⟶ S.toSchPseudofunctor)
    (s : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Z) ⟶ S.toSchPseudofunctor)
    (q : Z ⟶ T) (η : s ≅ ofPresheafHom (yoneda.map q) ≫ t)
    (tW : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p t)
    (b : W ⟶ T)
    (hb : ofPresheafHom (yoneda.map b) ≅
      tW ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p t) :
    (ofPresheafHom (yoneda.map (pullback.snd q b)) ≫
      tW ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p t) ≫ p ≅
      ofPresheafHom (yoneda.map (pullback.fst q b)) ≫ s :=
  let fstP : pullback q b ⟶ Z := pullback.fst q b
  let sndP : pullback q b ⟶ W := pullback.snd q b
  let hf := ofPresheafHom (yoneda.map fstP)
  let hs := ofPresheafHom (yoneda.map sndP)
  let ofB := ofPresheafHom (yoneda.map b)
  let ofQ := ofPresheafHom (yoneda.map q)
  (α_ hs (tW ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p t) p) ≪≫
    whiskerLeftIso hs ((α_ tW (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p t) p) ≪≫
      whiskerLeftIso tW (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} p t)) ≪≫
    whiskerLeftIso hs (α_ tW (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p t) t).symm ≪≫
    whiskerLeftIso hs (whiskerRightIso hb.symm t) ≪≫
    (α_ hs ofB t).symm ≪≫
    whiskerRightIso (yoneda_ofPresheaf_comp sndP b) t ≪≫
    whiskerRightIso (eqToIso (congrArg (ofPresheafHom ∘ yoneda.map)
      (pullback.condition (f := q) (g := b)).symm)) t ≪≫
    whiskerRightIso (yoneda_ofPresheaf_comp fstP q).symm t ≪≫
    (α_ hf ofQ t) ≪≫
    whiskerLeftIso hf η.symm

private noncomputable def tZMap
    {X S : StackInGroupoids.{u}} (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    {T Z W : Scheme.{u}}
    (t : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T) ⟶ S.toSchPseudofunctor)
    (s : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Z) ⟶ S.toSchPseudofunctor)
    (q : Z ⟶ T) (η : s ≅ ofPresheafHom (yoneda.map q) ≫ t)
    (tW : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p t)
    (b : W ⟶ T)
    (hb : ofPresheafHom (yoneda.map b) ≅
      tW ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p t) :
    Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (pullback q b)) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p s :=
  TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} p s
    (ofPresheafHom (yoneda.map (pullback.snd q b)) ≫
      tW ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p t)
    (ofPresheafHom (yoneda.map (pullback.fst q b)))
    (tZCell p t s q η tW b hb)

private lemma tZMap_app_obj_fst
    {X S : StackInGroupoids.{u}} (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    {T Z W : Scheme.{u}}
    (t : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T) ⟶ S.toSchPseudofunctor)
    (s : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Z) ⟶ S.toSchPseudofunctor)
    (q : Z ⟶ T) (η : s ≅ ofPresheafHom (yoneda.map q) ≫ t)
    (tW : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p t)
    (b : W ⟶ T)
    (hb : ofPresheafHom (yoneda.map b) ≅
      tW ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p t)
    (bb : Scheme.{u}ᵒᵖ)
    (z : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (pullback q b))).obj ⟨bb⟩) :
    (((tZMap p t s q η tW b hb).app ⟨bb⟩).toFunctor.obj z).fst =
      ((tW.app ⟨bb⟩).toFunctor.obj
        (((ofPresheafHom (yoneda.map (pullback.snd q b))).app ⟨bb⟩).toFunctor.obj z)).fst :=
  rfl

private lemma tZMap_app_obj_snd
    {X S : StackInGroupoids.{u}} (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    {T Z W : Scheme.{u}}
    (t : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T) ⟶ S.toSchPseudofunctor)
    (s : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Z) ⟶ S.toSchPseudofunctor)
    (q : Z ⟶ T) (η : s ≅ ofPresheafHom (yoneda.map q) ≫ t)
    (tW : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p t)
    (b : W ⟶ T)
    (hb : ofPresheafHom (yoneda.map b) ≅
      tW ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p t)
    (bb : Scheme.{u}ᵒᵖ)
    (z : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (pullback q b))).obj ⟨bb⟩) :
    (((tZMap p t s q η tW b hb).app ⟨bb⟩).toFunctor.obj z).snd =
      ((ofPresheafHom (yoneda.map (pullback.fst q b))).app ⟨bb⟩).toFunctor.obj z :=
  rfl

private lemma tZMap_iso_hom
    {X S : StackInGroupoids.{u}} (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    {T Z W : Scheme.{u}}
    (t : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T) ⟶ S.toSchPseudofunctor)
    (s : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Z) ⟶ S.toSchPseudofunctor)
    (q : Z ⟶ T) (η : s ≅ ofPresheafHom (yoneda.map q) ≫ t)
    (tW : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p t)
    (b : W ⟶ T)
    (hb : ofPresheafHom (yoneda.map b) ≅
      tW ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p t)
    (bb : Scheme.{u}ᵒᵖ)
    (z : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (pullback q b))).obj ⟨bb⟩)
    (γ : ((tW.app ⟨bb⟩).toFunctor.obj
        (((ofPresheafHom (yoneda.map (pullback.snd q b))).app ⟨bb⟩).toFunctor.obj z)).snd ⟶
      ((ofPresheafHom (yoneda.map q)).app ⟨bb⟩).toFunctor.obj
        (((ofPresheafHom (yoneda.map (pullback.fst q b))).app ⟨bb⟩).toFunctor.obj z)) :
    (((tZMap p t s q η tW b hb).app ⟨bb⟩).toFunctor.obj z).iso.hom =
      ((tW.app ⟨bb⟩).toFunctor.obj
        (((ofPresheafHom (yoneda.map (pullback.snd q b))).app ⟨bb⟩).toFunctor.obj z)).iso.hom ≫
      (t.app ⟨bb⟩).toFunctor.map γ ≫
      (η.inv.as.app ⟨bb⟩).toNatTrans.app
        (((ofPresheafHom (yoneda.map (pullback.fst q b))).app ⟨bb⟩).toFunctor.obj z) :=
  set_option backward.isDefEq.respectTransparency false in
  by
  let fstP : pullback q b ⟶ Z := pullback.fst q b
  let sndP : pullback q b ⟶ W := pullback.snd q b
  let hf := ofPresheafHom (yoneda.map fstP)
  let hs := ofPresheafHom (yoneda.map sndP)
  let ofB := ofPresheafHom (yoneda.map b)
  let ofQ := ofPresheafHom (yoneda.map q)
  change ((((α_ hs (tW ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p t) p) ≪≫
      whiskerLeftIso hs ((α_ tW (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p t) p) ≪≫
        whiskerLeftIso tW (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} p t)) ≪≫
      whiskerLeftIso hs (α_ tW (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p t) t).symm ≪≫
      whiskerLeftIso hs (whiskerRightIso hb.symm t) ≪≫
      (α_ hs ofB t).symm ≪≫
      whiskerRightIso (yoneda_ofPresheaf_comp sndP b) t ≪≫
      whiskerRightIso (eqToIso (congrArg (ofPresheafHom ∘ yoneda.map)
        (pullback.condition (f := q) (g := b)).symm)) t ≪≫
      whiskerRightIso (yoneda_ofPresheaf_comp fstP q).symm t ≪≫
      (α_ hf ofQ t) ≪≫
      whiskerLeftIso hf η.symm).hom.as.app ⟨bb⟩).toNatTrans.app z) = _
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
    Pseudofunctor.StrongTrans.homCategory_comp_as_app,
    Pseudofunctor.StrongTrans.whiskerLeft_as_app,
    Pseudofunctor.StrongTrans.whiskerRight_as_app,
    Pseudofunctor.StrongTrans.associator_hom_as_app,
    Pseudofunctor.StrongTrans.associator_inv_as_app,
    Cat.Hom.toNatTrans_comp, NatTrans.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
    Cat.associator_hom_app, Cat.associator_inv_app, Category.assoc]
  have htwo :
      ((TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} p t).hom.as.app ⟨bb⟩).toNatTrans.app
        ((tW.app ⟨bb⟩).toFunctor.obj ((hs.app ⟨bb⟩).toFunctor.obj z)) =
      ((tW.app ⟨bb⟩).toFunctor.obj ((hs.app ⟨bb⟩).toFunctor.obj z)).iso.hom :=
    rfl
  rw [htwo]
  change 𝟙 _ ≫ 𝟙 _ ≫ ((tW.app ⟨bb⟩).toFunctor.obj ((hs.app ⟨bb⟩).toFunctor.obj z)).iso.hom ≫
      𝟙 _ ≫ (t.app ⟨bb⟩).toFunctor.map _ ≫ 𝟙 _ ≫ (t.app ⟨bb⟩).toFunctor.map _ ≫
      (t.app ⟨bb⟩).toFunctor.map _ ≫ (t.app ⟨bb⟩).toFunctor.map _ ≫ 𝟙 _ ≫
      (η.inv.as.app ⟨bb⟩).toNatTrans.app ((hf.app ⟨bb⟩).toFunctor.obj z) = _
  simp only [Category.id_comp]
  refine congrArg (((tW.app ⟨bb⟩).toFunctor.obj ((hs.app ⟨bb⟩).toFunctor.obj z)).iso.hom ≫ ·) ?_
  rw [← Category.assoc ((t.app ⟨bb⟩).toFunctor.map _), ← CategoryTheory.Functor.map_comp,
    ← Category.assoc ((t.app ⟨bb⟩).toFunctor.map _), ← CategoryTheory.Functor.map_comp,
    ← Category.assoc ((t.app ⟨bb⟩).toFunctor.map _), ← CategoryTheory.Functor.map_comp]
  refine congrArg (· ≫ (η.inv.as.app ⟨bb⟩).toNatTrans.app ((hf.app ⟨bb⟩).toFunctor.obj z)) ?_
  exact congrArg (t.app ⟨bb⟩).toFunctor.map (ofPresheaf_hom_eq _ γ)

private lemma tZMap_naturality_inv_fst
    {X S : StackInGroupoids.{u}} (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    {T Z W : Scheme.{u}}
    (t : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T) ⟶ S.toSchPseudofunctor)
    (s : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Z) ⟶ S.toSchPseudofunctor)
    (q : Z ⟶ T) (η : s ≅ ofPresheafHom (yoneda.map q) ≫ t)
    (tW : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p t)
    (b : W ⟶ T)
    (hb : ofPresheafHom (yoneda.map b) ≅
      tW ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p t)
    {bb bb' : Scheme.{u}ᵒᵖ} (u : bb ⟶ bb')
    (z : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (pullback q b))).obj ⟨bb⟩)
    (w : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W)).obj ⟨bb⟩)
    (hw : ((ofPresheafHom (yoneda.map (pullback.snd q b))).app ⟨bb⟩).toFunctor.obj z = w)
    (z' : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (pullback q b))).obj ⟨bb'⟩)
    (hz' : z' = ((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (pullback q b))).map u.toLoc).toFunctor.obj z)
    (hw' : ((ofPresheafHom (yoneda.map (pullback.snd q b))).app ⟨bb'⟩).toFunctor.obj z' =
      ((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W)).map u.toLoc).toFunctor.obj w) :
    (X.toSchPseudofunctor.map u.toLoc).toFunctor.map
        (eqToHom ((congrArg (fun w₀ => ((tW.app ⟨bb⟩).toFunctor.obj w₀).fst) hw.symm).trans
          (tZMap_app_obj_fst p t s q η tW b hb bb z).symm)) ≫
      (((tZMap p t s q η tW b hb).naturality u.toLoc).inv.toNatTrans.app z).fst =
    ((tW.naturality u.toLoc).inv.toNatTrans.app w).fst ≫
      eqToHom ((congrArg (fun w₀ => ((tW.app ⟨bb'⟩).toFunctor.obj w₀).fst) hw'.symm).trans
        (tZMap_app_obj_fst p t s q η tW b hb bb' z').symm) ≫
      (((tZMap p t s q η tW b hb).app ⟨bb'⟩).toFunctor.map (eqToHom hz')).fst :=
  set_option backward.isDefEq.respectTransparency false in
  by
  subst hw
  subst hz'
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp]
  have hstep1 : (((tZMap p t s q η tW b hb).naturality u.toLoc).inv.toNatTrans.app z).fst =
      ((tW.naturality u.toLoc).inv.toNatTrans.app
        (((ofPresheafHom (yoneda.map (pullback.snd q b))).app ⟨bb⟩).toFunctor.obj z)).fst ≫
      ((tW.app ⟨bb'⟩).toFunctor.map
        (((ofPresheafHom (yoneda.map (pullback.snd q b))).naturality u.toLoc).inv.toNatTrans.app z)).fst := by
    let hs := ofPresheafHom (yoneda.map (pullback.snd q b))
    have hlift : (((tZMap p t s q η tW b hb).naturality u.toLoc).inv.toNatTrans.app z).fst =
        (((hs ≫ tW ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p t).naturality u.toLoc).inv.toNatTrans.app z) :=
      TauCeti.Stack.twoFiberProduct.liftNaturality_inv_app_fst.{u + 1, u} p s
        (hs ≫ tW ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p t)
        (ofPresheafHom (yoneda.map (pullback.fst q b)))
        (tZCell p t s q η tW b hb) u.toLoc z
    rw [hlift]
    have hvcomp : ∀ {F G H : SchPseudofunctor.{u}} (α : F ⟶ G) (β : G ⟶ H) (y : F.obj ⟨bb⟩),
        ((α ≫ β).naturality u.toLoc).inv.toNatTrans.app y =
          (β.naturality u.toLoc).inv.toNatTrans.app ((α.app ⟨bb⟩).toFunctor.obj y) ≫
            (β.app ⟨bb'⟩).toFunctor.map ((α.naturality u.toLoc).inv.toNatTrans.app y) := by
      intro F G H α β y
      change ((((𝟙 _ ≫ (β.naturality u.toLoc).inv.toNatTrans.app ((α.app ⟨bb⟩).toFunctor.obj y)) ≫ 𝟙 _) ≫
          (β.app ⟨bb'⟩).toFunctor.map ((α.naturality u.toLoc).inv.toNatTrans.app y)) ≫ 𝟙 _) = _
      simp only [Category.id_comp, Category.comp_id]
    rw [hvcomp, hvcomp]
    have hfst_nat : ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p t).naturality u.toLoc).inv.toNatTrans.app
        ((tW.app ⟨bb⟩).toFunctor.obj ((hs.app ⟨bb⟩).toFunctor.obj z)) = 𝟙 _ := rfl
    rw [hfst_nat, Category.id_comp]
    rfl
  rw [hstep1]
  have hhs_nat :
      ((ofPresheafHom (yoneda.map (pullback.snd q b))).naturality u.toLoc).inv.toNatTrans.app z =
      eqToHom hw'.symm := ofPresheaf_hom_eq _ _
  rw [hhs_nat, catPullback_map_eqToHom_fst (tW.app ⟨bb'⟩).toFunctor hw'.symm,
    TauCeti.Stack.twoFiberProduct.id_fst']
  simp only [eqToHom_refl]
  rfl

private lemma compat_iff
    {X S : StackInGroupoids.{u}} (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    {T Z D W : Scheme.{u}}
    (t : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T) ⟶ S.toSchPseudofunctor)
    (s : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Z) ⟶ S.toSchPseudofunctor)
    (q : Z ⟶ T) (η : s ≅ ofPresheafHom (yoneda.map q) ≫ t)
    (A₀ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D) ⟶ X.toSchPseudofunctor) (r : D ⟶ Z)
    (θZ : A₀ ≫ p ≅ ofPresheafHom (yoneda.map r) ≫ s)
    (hRq : ofPresheafHom (yoneda.map r) ≫ ofPresheafHom (yoneda.map q) ≅
      ofPresheafHom (yoneda.map (r ≫ q)))
    (θ : A₀ ≫ p ≅ ofPresheafHom (yoneda.map (r ≫ q)) ≫ t)
    (hθcomp : ∀ (bb : Scheme.{u}ᵒᵖ) (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      (θ.hom.as.app ⟨bb⟩).toNatTrans.app d =
        (θZ.hom.as.app ⟨bb⟩).toNatTrans.app d ≫
        (η.hom.as.app ⟨bb⟩).toNatTrans.app
          (((ofPresheafHom (yoneda.map r)).app ⟨bb⟩).toFunctor.obj d) ≫
        (t.app ⟨bb⟩).toFunctor.map ((hRq.hom.as.app ⟨bb⟩).toNatTrans.app d))
    (tW : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p t)
    (b : W ⟶ T)
    (hb : ofPresheafHom (yoneda.map b) ≅
      tW ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p t)
    (bb : Scheme.{u}ᵒᵖ)
    (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩)
    (z : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (pullback q b))).obj ⟨bb⟩)
    (φ₁ : (A₀.app ⟨bb⟩).toFunctor.obj d ⟶
      ((tW.app ⟨bb⟩).toFunctor.obj
        (((ofPresheafHom (yoneda.map (pullback.snd q b))).app ⟨bb⟩).toFunctor.obj z)).fst)
    (φ₂ : ((ofPresheafHom (yoneda.map r)).app ⟨bb⟩).toFunctor.obj d ⟶
      ((ofPresheafHom (yoneda.map (pullback.fst q b))).app ⟨bb⟩).toFunctor.obj z)
    (ψ₂ : ((ofPresheafHom (yoneda.map (r ≫ q))).app ⟨bb⟩).toFunctor.obj d ⟶
      ((tW.app ⟨bb⟩).toFunctor.obj
        (((ofPresheafHom (yoneda.map (pullback.snd q b))).app ⟨bb⟩).toFunctor.obj z)).snd) :
    ((p.app ⟨bb⟩).toFunctor.map φ₁ ≫
        (((tZMap p t s q η tW b hb).app ⟨bb⟩).toFunctor.obj z).iso.hom =
      (θZ.hom.as.app ⟨bb⟩).toNatTrans.app d ≫ (s.app ⟨bb⟩).toFunctor.map φ₂) ↔
    ((p.app ⟨bb⟩).toFunctor.map φ₁ ≫
        ((tW.app ⟨bb⟩).toFunctor.obj
          (((ofPresheafHom (yoneda.map (pullback.snd q b))).app ⟨bb⟩).toFunctor.obj z)).iso.hom =
      (θ.hom.as.app ⟨bb⟩).toNatTrans.app d ≫ (t.app ⟨bb⟩).toFunctor.map ψ₂) :=
  set_option backward.isDefEq.respectTransparency false in
  by
  let w := ((ofPresheafHom (yoneda.map (pullback.snd q b))).app ⟨bb⟩).toFunctor.obj z
  let zZ := ((ofPresheafHom (yoneda.map (pullback.fst q b))).app ⟨bb⟩).toFunctor.obj z
  have hγ_eq :
      Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) bb ((tW.app ⟨bb⟩).toFunctor.obj w).snd =
      Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) bb
        (((ofPresheafHom (yoneda.map q)).app ⟨bb⟩).toFunctor.obj zZ) := by
    have h1 : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) bb
          (((ofPresheafHom (yoneda.map b)).app ⟨bb⟩).toFunctor.obj w) =
        Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) bb
          ((tW.app ⟨bb⟩).toFunctor.obj w).snd :=
      Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj T)
        ((hb.hom.as.app ⟨bb⟩).toNatTrans.app w)
    have h2 : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) bb
          (((ofPresheafHom (yoneda.map b)).app ⟨bb⟩).toFunctor.obj w) =
        Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (pullback q b)) bb z ≫
          (pullback.snd q b ≫ b) := by
      change (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (pullback q b)) bb z ≫
          pullback.snd q b) ≫ b = _
      exact Category.assoc _ _ _
    have h3 : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) bb
          (((ofPresheafHom (yoneda.map q)).app ⟨bb⟩).toFunctor.obj zZ) =
        Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (pullback q b)) bb z ≫
          (pullback.fst q b ≫ q) := by
      change (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (pullback q b)) bb z ≫
          pullback.fst q b) ≫ q = _
      exact Category.assoc _ _ _
    rw [h3, ← h1, h2, pullback.condition]
  let γIso : ((tW.app ⟨bb⟩).toFunctor.obj w).snd ≅
      ((ofPresheafHom (yoneda.map q)).app ⟨bb⟩).toFunctor.obj zZ :=
    Pseudofunctor.ofPresheaf.isoMk (P := yoneda.obj T) (X := bb) hγ_eq
  have hη_hi :
      (η.hom.as.app ⟨bb⟩).toNatTrans.app zZ ≫ (η.inv.as.app ⟨bb⟩).toNatTrans.app zZ = 𝟙 _ := by
    have h := congrArg (fun α => (α.as.app ⟨bb⟩).toNatTrans.app zZ) η.hom_inv_id
    change (η.hom.as.app ⟨bb⟩).toNatTrans.app zZ ≫ (η.inv.as.app ⟨bb⟩).toNatTrans.app zZ = 𝟙 _ at h
    exact h
  have hη_ih :
      (η.inv.as.app ⟨bb⟩).toNatTrans.app zZ ≫ (η.hom.as.app ⟨bb⟩).toNatTrans.app zZ = 𝟙 _ := by
    have h := congrArg (fun α => (α.as.app ⟨bb⟩).toNatTrans.app zZ) η.inv_hom_id
    change (η.inv.as.app ⟨bb⟩).toNatTrans.app zZ ≫ (η.hom.as.app ⟨bb⟩).toNatTrans.app zZ = 𝟙 _ at h
    exact h
  have hη_nat :
      (s.app ⟨bb⟩).toFunctor.map φ₂ ≫ (η.hom.as.app ⟨bb⟩).toNatTrans.app zZ =
        (η.hom.as.app ⟨bb⟩).toNatTrans.app
          (((ofPresheafHom (yoneda.map r)).app ⟨bb⟩).toFunctor.obj d) ≫
        (t.app ⟨bb⟩).toFunctor.map
          (((ofPresheafHom (yoneda.map q)).app ⟨bb⟩).toFunctor.map φ₂) :=
    (η.hom.as.app ⟨bb⟩).toNatTrans.naturality φ₂
  rw [tZMap_iso_hom p t s q η tW b hb bb z γIso.hom, hθcomp bb d]
  constructor
  · intro hA
    change (p.app ⟨bb⟩).toFunctor.map φ₁ ≫
        ((tW.app ⟨bb⟩).toFunctor.obj w).iso.hom ≫
        (t.app ⟨bb⟩).toFunctor.map γIso.hom ≫
        (η.inv.as.app ⟨bb⟩).toNatTrans.app zZ =
      (θZ.hom.as.app ⟨bb⟩).toNatTrans.app d ≫ (s.app ⟨bb⟩).toFunctor.map φ₂ at hA
    have hA' := congrArg (· ≫ (η.hom.as.app ⟨bb⟩).toNatTrans.app zZ ≫
      (t.app ⟨bb⟩).toFunctor.map γIso.inv) hA
    simp only [Category.assoc] at hA'
    rw [← Category.assoc ((η.inv.as.app ⟨bb⟩).toNatTrans.app zZ), hη_ih, Category.id_comp,
      ← CategoryTheory.Functor.map_comp, γIso.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.comp_id] at hA'
    rw [← Category.assoc ((s.app ⟨bb⟩).toFunctor.map φ₂), hη_nat, Category.assoc,
      ← CategoryTheory.Functor.map_comp] at hA'
    have hsub :
        ((ofPresheafHom (yoneda.map q)).app ⟨bb⟩).toFunctor.map φ₂ ≫ γIso.inv =
          (hRq.hom.as.app ⟨bb⟩).toNatTrans.app d ≫ ψ₂ :=
      ofPresheaf_hom_eq _ _
    rw [hsub, CategoryTheory.Functor.map_comp] at hA'
    simpa only [Category.assoc] using hA'
  · intro hB
    calc (p.app ⟨bb⟩).toFunctor.map φ₁ ≫
          ((tW.app ⟨bb⟩).toFunctor.obj w).iso.hom ≫
          (t.app ⟨bb⟩).toFunctor.map γIso.hom ≫
          (η.inv.as.app ⟨bb⟩).toNatTrans.app zZ
        = ((p.app ⟨bb⟩).toFunctor.map φ₁ ≫ ((tW.app ⟨bb⟩).toFunctor.obj w).iso.hom) ≫
          (t.app ⟨bb⟩).toFunctor.map γIso.hom ≫ (η.inv.as.app ⟨bb⟩).toNatTrans.app zZ := by
            simp only [Category.assoc]
      _ = (((θZ.hom.as.app ⟨bb⟩).toNatTrans.app d ≫
            (η.hom.as.app ⟨bb⟩).toNatTrans.app
              (((ofPresheafHom (yoneda.map r)).app ⟨bb⟩).toFunctor.obj d) ≫
            (t.app ⟨bb⟩).toFunctor.map ((hRq.hom.as.app ⟨bb⟩).toNatTrans.app d)) ≫
            (t.app ⟨bb⟩).toFunctor.map ψ₂) ≫
          (t.app ⟨bb⟩).toFunctor.map γIso.hom ≫ (η.inv.as.app ⟨bb⟩).toNatTrans.app zZ := by
            rw [hB]
      _ = (θZ.hom.as.app ⟨bb⟩).toNatTrans.app d ≫
          ((η.hom.as.app ⟨bb⟩).toNatTrans.app
              (((ofPresheafHom (yoneda.map r)).app ⟨bb⟩).toFunctor.obj d) ≫
            (t.app ⟨bb⟩).toFunctor.map
              (((hRq.hom.as.app ⟨bb⟩).toNatTrans.app d ≫ ψ₂) ≫ γIso.hom)) ≫
          (η.inv.as.app ⟨bb⟩).toNatTrans.app zZ := by
            simp only [CategoryTheory.Functor.map_comp, Category.assoc]
      _ = (θZ.hom.as.app ⟨bb⟩).toNatTrans.app d ≫
          ((η.hom.as.app ⟨bb⟩).toNatTrans.app
              (((ofPresheafHom (yoneda.map r)).app ⟨bb⟩).toFunctor.obj d) ≫
            (t.app ⟨bb⟩).toFunctor.map
              (((ofPresheafHom (yoneda.map q)).app ⟨bb⟩).toFunctor.map φ₂)) ≫
          (η.inv.as.app ⟨bb⟩).toNatTrans.app zZ := by
            congr 3
            exact congrArg (t.app ⟨bb⟩).toFunctor.map (ofPresheaf_hom_eq _ _)
      _ = (θZ.hom.as.app ⟨bb⟩).toNatTrans.app d ≫
          ((s.app ⟨bb⟩).toFunctor.map φ₂ ≫ (η.hom.as.app ⟨bb⟩).toNatTrans.app zZ) ≫
          (η.inv.as.app ⟨bb⟩).toNatTrans.app zZ := by
            rw [← hη_nat]
      _ = (θZ.hom.as.app ⟨bb⟩).toNatTrans.app d ≫ (s.app ⟨bb⟩).toFunctor.map φ₂ := by
            simp only [Category.assoc, hη_hi]
            erw [Category.comp_id]

private noncomputable def pntOfObj
    {X S : StackInGroupoids.{u}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {T Z D W : Scheme.{u}}
    {t : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T) ⟶ S.toSchPseudofunctor}
    (q : Z ⟶ T) (r : D ⟶ Z)
    (liftT : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p t)
    (hliftT_snd : ∀ (bb : Scheme.{u}ᵒᵖ) (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      ((liftT.app ⟨bb⟩).toFunctor.obj d).snd =
        ((ofPresheafHom (yoneda.map (r ≫ q))).app ⟨bb⟩).toFunctor.obj d)
    (tW : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p t)
    (b : W ⟶ T)
    (hb : ofPresheafHom (yoneda.map b) ≅
      tW ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p t)
    (bb : Scheme.{u}ᵒᵖ)
    (x : CategoricalPullback (liftT.app ⟨bb⟩).toFunctor (tW.app ⟨bb⟩).toFunctor) :
    (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (pullback q b))).obj ⟨bb⟩ :=
  (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (pullback q b)) bb).symm
    (pullback.lift
      (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj D) bb x.fst ≫ r)
      (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj W) bb x.snd)
      (by
        have e1 := Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj T) x.iso.hom.snd
        have e2 : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) bb
              (((ofPresheafHom (yoneda.map b)).app ⟨bb⟩).toFunctor.obj x.snd) =
            Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) bb
              ((tW.app ⟨bb⟩).toFunctor.obj x.snd).snd :=
          Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj T)
            ((hb.hom.as.app ⟨bb⟩).toNatTrans.app x.snd)
        have hL : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) bb
              ((liftT.app ⟨bb⟩).toFunctor.obj x.fst).snd =
            (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj D) bb x.fst ≫ r) ≫ q := by
          rw [hliftT_snd bb x.fst]
          change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj D) bb x.fst ≫ (r ≫ q) = _
          exact (Category.assoc _ _ _).symm
        have hR : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) bb
              (((ofPresheafHom (yoneda.map b)).app ⟨bb⟩).toFunctor.obj x.snd) =
            Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj W) bb x.snd ≫ b := rfl
        rw [hL] at e1
        rw [hR] at e2
        exact e1.trans e2.symm))

private lemma hs_pntOfObj
    {X S : StackInGroupoids.{u}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {T Z D W : Scheme.{u}}
    {t : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T) ⟶ S.toSchPseudofunctor}
    (q : Z ⟶ T) (r : D ⟶ Z)
    (liftT : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p t)
    (hliftT_snd : ∀ (bb : Scheme.{u}ᵒᵖ) (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      ((liftT.app ⟨bb⟩).toFunctor.obj d).snd =
        ((ofPresheafHom (yoneda.map (r ≫ q))).app ⟨bb⟩).toFunctor.obj d)
    (tW : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p t)
    (b : W ⟶ T)
    (hb : ofPresheafHom (yoneda.map b) ≅
      tW ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p t)
    (bb : Scheme.{u}ᵒᵖ)
    (x : CategoricalPullback (liftT.app ⟨bb⟩).toFunctor (tW.app ⟨bb⟩).toFunctor) :
    ((ofPresheafHom (yoneda.map (pullback.snd q b))).app ⟨bb⟩).toFunctor.obj
        (pntOfObj q r liftT hliftT_snd tW b hb bb x) = x.snd := by
  apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj W) bb).injective
  change (pullback.lift _ _ _) ≫ pullback.snd q b = _
  exact pullback.lift_snd _ _ _

private lemma hf_pntOfObj
    {X S : StackInGroupoids.{u}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {T Z D W : Scheme.{u}}
    {t : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T) ⟶ S.toSchPseudofunctor}
    (q : Z ⟶ T) (r : D ⟶ Z)
    (liftT : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p t)
    (hliftT_snd : ∀ (bb : Scheme.{u}ᵒᵖ) (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      ((liftT.app ⟨bb⟩).toFunctor.obj d).snd =
        ((ofPresheafHom (yoneda.map (r ≫ q))).app ⟨bb⟩).toFunctor.obj d)
    (tW : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p t)
    (b : W ⟶ T)
    (hb : ofPresheafHom (yoneda.map b) ≅
      tW ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p t)
    (bb : Scheme.{u}ᵒᵖ)
    (x : CategoricalPullback (liftT.app ⟨bb⟩).toFunctor (tW.app ⟨bb⟩).toFunctor) :
    ((ofPresheafHom (yoneda.map (pullback.fst q b))).app ⟨bb⟩).toFunctor.obj
        (pntOfObj q r liftT hliftT_snd tW b hb bb x) =
      ((ofPresheafHom (yoneda.map r)).app ⟨bb⟩).toFunctor.obj x.fst := by
  apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Z) bb).injective
  change (pullback.lift _ _ _) ≫ pullback.fst q b = _
  exact pullback.lift_fst _ _ _

private lemma pntOfObj_eq_of_hom
    {X S : StackInGroupoids.{u}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {T Z D W : Scheme.{u}}
    {t : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T) ⟶ S.toSchPseudofunctor}
    (q : Z ⟶ T) (r : D ⟶ Z)
    (liftT : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p t)
    (hliftT_snd : ∀ (bb : Scheme.{u}ᵒᵖ) (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      ((liftT.app ⟨bb⟩).toFunctor.obj d).snd =
        ((ofPresheafHom (yoneda.map (r ≫ q))).app ⟨bb⟩).toFunctor.obj d)
    (tW : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p t)
    (b : W ⟶ T)
    (hb : ofPresheafHom (yoneda.map b) ≅
      tW ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p t)
    (bb : Scheme.{u}ᵒᵖ)
    {x y : CategoricalPullback (liftT.app ⟨bb⟩).toFunctor (tW.app ⟨bb⟩).toFunctor}
    (φ : x ⟶ y) :
    pntOfObj q r liftT hliftT_snd tW b hb bb x = pntOfObj q r liftT hliftT_snd tW b hb bb y := by
  have hd : x.fst = y.fst :=
    (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj D) bb).injective
      (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj D) φ.fst)
  have hw : x.snd = y.snd :=
    (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj W) bb).injective
      (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj W) φ.snd)
  apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (pullback q b)) bb).injective
  apply pullback.hom_ext
  · change (pullback.lift _ _ _) ≫ pullback.fst q b = (pullback.lift _ _ _) ≫ pullback.fst q b
    simp only [pullback.lift_fst, hd]
  · change (pullback.lift _ _ _) ≫ pullback.snd q b = (pullback.lift _ _ _) ≫ pullback.snd q b
    simp only [pullback.lift_snd, hw]

private lemma lift_map_fst_eq
    {X S : StackInGroupoids.{u}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {T Z D : Scheme.{u}}
    {t : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T) ⟶ S.toSchPseudofunctor}
    {s : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Z) ⟶ S.toSchPseudofunctor}
    (A₀ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D) ⟶ X.toSchPseudofunctor)
    (lift₁ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p t)
    (lift₂ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p s)
    (bb : Scheme.{u}ᵒᵖ)
    (h₁ : ∀ d, ((lift₁.app ⟨bb⟩).toFunctor.obj d).fst = (A₀.app ⟨bb⟩).toFunctor.obj d)
    (h₂ : ∀ d, ((lift₂.app ⟨bb⟩).toFunctor.obj d).fst = (A₀.app ⟨bb⟩).toFunctor.obj d)
    {d₁ d₂ : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩}
    (hd : d₁ = d₂) (φ : d₁ ⟶ d₂) :
    ((lift₂.app ⟨bb⟩).toFunctor.map φ).fst =
      eqToHom (h₂ d₁) ≫
      eqToHom (h₁ d₁).symm ≫
      ((lift₁.app ⟨bb⟩).toFunctor.map φ).fst ≫
      eqToHom (h₁ d₂) ≫
      eqToHom (h₂ d₂).symm := by
  subst hd
  have hφ : φ = 𝟙 _ := ofPresheaf_hom_eq _ _
  rw [hφ]
  simp only [CategoryTheory.Functor.map_id, TauCeti.Stack.twoFiberProduct.id_fst',
    Category.id_comp, eqToHom_trans, eqToHom_refl]

private lemma toZObjIso_w
    {X S : StackInGroupoids.{u}} (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    {T Z D W : Scheme.{u}}
    (t : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T) ⟶ S.toSchPseudofunctor)
    (s : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Z) ⟶ S.toSchPseudofunctor)
    (q : Z ⟶ T)
    (A₀ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D) ⟶ X.toSchPseudofunctor) (r : D ⟶ Z)
    (θZ : A₀ ≫ p ≅ ofPresheafHom (yoneda.map r) ≫ s)
    (θ : A₀ ≫ p ≅ ofPresheafHom (yoneda.map (r ≫ q)) ≫ t)
    (liftT : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p t)
    (hliftT_fst : ∀ (bb : Scheme.{u}ᵒᵖ) (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      ((liftT.app ⟨bb⟩).toFunctor.obj d).fst = (A₀.app ⟨bb⟩).toFunctor.obj d)
    (hliftT_snd : ∀ (bb : Scheme.{u}ᵒᵖ) (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      ((liftT.app ⟨bb⟩).toFunctor.obj d).snd =
        ((ofPresheafHom (yoneda.map (r ≫ q))).app ⟨bb⟩).toFunctor.obj d)
    (hliftT_iso : ∀ (bb : Scheme.{u}ᵒᵖ) (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      ((liftT.app ⟨bb⟩).toFunctor.obj d).iso.hom =
        eqToHom (congrArg (p.app ⟨bb⟩).toFunctor.obj (hliftT_fst bb d)) ≫
        (θ.hom.as.app ⟨bb⟩).toNatTrans.app d ≫
        eqToHom (congrArg (t.app ⟨bb⟩).toFunctor.obj (hliftT_snd bb d)).symm)
    (liftZ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p s)
    (hliftZ_fst : ∀ (bb : Scheme.{u}ᵒᵖ) (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      ((liftZ.app ⟨bb⟩).toFunctor.obj d).fst = (A₀.app ⟨bb⟩).toFunctor.obj d)
    (hliftZ_snd : ∀ (bb : Scheme.{u}ᵒᵖ) (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      ((liftZ.app ⟨bb⟩).toFunctor.obj d).snd =
        ((ofPresheafHom (yoneda.map r)).app ⟨bb⟩).toFunctor.obj d)
    (hliftZ_iso : ∀ (bb : Scheme.{u}ᵒᵖ) (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      ((liftZ.app ⟨bb⟩).toFunctor.obj d).iso.hom =
        eqToHom (congrArg (p.app ⟨bb⟩).toFunctor.obj (hliftZ_fst bb d)) ≫
        (θZ.hom.as.app ⟨bb⟩).toNatTrans.app d ≫
        eqToHom (congrArg (s.app ⟨bb⟩).toFunctor.obj (hliftZ_snd bb d)).symm)
    (tW : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p t)
    (b : W ⟶ T)
    (hb : ofPresheafHom (yoneda.map b) ≅
      tW ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p t)
    (tZ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (pullback q b)) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p s)
    (htZ_fst : ∀ (bb : Scheme.{u}ᵒᵖ) (z : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (pullback q b))).obj ⟨bb⟩),
      ((tZ.app ⟨bb⟩).toFunctor.obj z).fst =
        ((tW.app ⟨bb⟩).toFunctor.obj
          (((ofPresheafHom (yoneda.map (pullback.snd q b))).app ⟨bb⟩).toFunctor.obj z)).fst)
    (htZ_snd : ∀ (bb : Scheme.{u}ᵒᵖ) (z : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (pullback q b))).obj ⟨bb⟩),
      ((tZ.app ⟨bb⟩).toFunctor.obj z).snd =
        ((ofPresheafHom (yoneda.map (pullback.fst q b))).app ⟨bb⟩).toFunctor.obj z)
    (hcompat : ∀ (bb : Scheme.{u}ᵒᵖ)
      (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩)
      (z : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (pullback q b))).obj ⟨bb⟩)
      (φ₁ : (A₀.app ⟨bb⟩).toFunctor.obj d ⟶
        ((tW.app ⟨bb⟩).toFunctor.obj
          (((ofPresheafHom (yoneda.map (pullback.snd q b))).app ⟨bb⟩).toFunctor.obj z)).fst)
      (φ₂ : ((ofPresheafHom (yoneda.map r)).app ⟨bb⟩).toFunctor.obj d ⟶
        ((ofPresheafHom (yoneda.map (pullback.fst q b))).app ⟨bb⟩).toFunctor.obj z)
      (ψ₂ : ((ofPresheafHom (yoneda.map (r ≫ q))).app ⟨bb⟩).toFunctor.obj d ⟶
        ((tW.app ⟨bb⟩).toFunctor.obj
          (((ofPresheafHom (yoneda.map (pullback.snd q b))).app ⟨bb⟩).toFunctor.obj z)).snd),
      ((p.app ⟨bb⟩).toFunctor.map (φ₁ ≫ eqToHom (htZ_fst bb z).symm) ≫
          ((tZ.app ⟨bb⟩).toFunctor.obj z).iso.hom =
        (θZ.hom.as.app ⟨bb⟩).toNatTrans.app d ≫
        (s.app ⟨bb⟩).toFunctor.map (φ₂ ≫ eqToHom (htZ_snd bb z).symm)) ↔
      ((p.app ⟨bb⟩).toFunctor.map φ₁ ≫
          ((tW.app ⟨bb⟩).toFunctor.obj
            (((ofPresheafHom (yoneda.map (pullback.snd q b))).app ⟨bb⟩).toFunctor.obj z)).iso.hom =
        (θ.hom.as.app ⟨bb⟩).toNatTrans.app d ≫ (t.app ⟨bb⟩).toFunctor.map ψ₂))
    (bb : Scheme.{u}ᵒᵖ)
    (x : CategoricalPullback (liftT.app ⟨bb⟩).toFunctor (tW.app ⟨bb⟩).toFunctor) :
    (p.app ⟨bb⟩).toFunctor.map
        ((eqToIso (hliftZ_fst bb x.fst) ≪≫
          (eqToIso (hliftT_fst bb x.fst)).symm ≪≫
          catPullbackFstIso x.iso ≪≫
          eqToIso ((congrArg (fun w => ((tW.app ⟨bb⟩).toFunctor.obj w).fst)
            (hs_pntOfObj q r liftT hliftT_snd tW b hb bb x).symm).trans
            (htZ_fst bb (pntOfObj q r liftT hliftT_snd tW b hb bb x)).symm)).hom) ≫
      ((tZ.app ⟨bb⟩).toFunctor.obj
        (pntOfObj q r liftT hliftT_snd tW b hb bb x)).iso.hom =
    ((liftZ.app ⟨bb⟩).toFunctor.obj x.fst).iso.hom ≫
      (s.app ⟨bb⟩).toFunctor.map
        ((eqToIso (((hliftZ_snd bb x.fst).trans
          (hf_pntOfObj q r liftT hliftT_snd tW b hb bb x).symm).trans
          (htZ_snd bb (pntOfObj q r liftT hliftT_snd tW b hb bb x)).symm)).hom) :=
  set_option backward.isDefEq.respectTransparency false in
  by
  let z := pntOfObj q r liftT hliftT_snd tW b hb bb x
  let hw := hs_pntOfObj q r liftT hliftT_snd tW b hb bb x
  let hfz := hf_pntOfObj q r liftT hliftT_snd tW b hb bb x
  have hgen :
      ∀ {w₁ w₂ : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W)).obj ⟨bb⟩} (hw' : w₁ = w₂)
        (α : (liftT.app ⟨bb⟩).toFunctor.obj x.fst ⟶ (tW.app ⟨bb⟩).toFunctor.obj w₂),
        (p.app ⟨bb⟩).toFunctor.map
            (eqToHom (hliftT_fst bb x.fst).symm ≫
              α.fst ≫
              eqToHom (congrArg (fun w => ((tW.app ⟨bb⟩).toFunctor.obj w).fst) hw'.symm)) ≫
          ((tW.app ⟨bb⟩).toFunctor.obj w₁).iso.hom =
        (θ.hom.as.app ⟨bb⟩).toNatTrans.app x.fst ≫
          (t.app ⟨bb⟩).toFunctor.map
            (eqToHom (hliftT_snd bb x.fst).symm ≫
              α.snd ≫
              eqToHom (congrArg (fun w => ((tW.app ⟨bb⟩).toFunctor.obj w).snd) hw'.symm)) := by
    intro w₁ w₂ hw' α
    subst hw'
    have h1 := α.w
    rw [hliftT_iso bb x.fst] at h1
    simp only [CategoryTheory.Functor.map_comp, eqToHom_map, eqToHom_refl,
      Category.comp_id, Category.assoc]
    have h1' := congrArg (eqToHom (congrArg (p.app ⟨bb⟩).toFunctor.obj (hliftT_fst bb x.fst)).symm ≫ ·) h1
    simp only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp] at h1'
    simpa only [Category.assoc] using h1'
  have hT := hgen hw x.iso.hom
  have hZ := (hcompat bb x.fst z _ (eqToHom hfz.symm) _).mpr hT
  rw [hliftZ_iso bb x.fst]
  have hmapL : (p.app ⟨bb⟩).toFunctor.map
      ((eqToIso (hliftZ_fst bb x.fst) ≪≫
        (eqToIso (hliftT_fst bb x.fst)).symm ≪≫
        catPullbackFstIso x.iso ≪≫
        eqToIso ((congrArg (fun w => ((tW.app ⟨bb⟩).toFunctor.obj w).fst) hw.symm).trans
          (htZ_fst bb z).symm)).hom) =
      eqToHom (congrArg (p.app ⟨bb⟩).toFunctor.obj (hliftZ_fst bb x.fst)) ≫
      (p.app ⟨bb⟩).toFunctor.map
        ((eqToHom (hliftT_fst bb x.fst).symm ≫ x.iso.hom.fst ≫
          eqToHom (congrArg (fun w => ((tW.app ⟨bb⟩).toFunctor.obj w).fst) hw.symm)) ≫
          eqToHom (htZ_fst bb z).symm) := by
    simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv, catPullbackFstIso,
      CategoryTheory.Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans]
  have hmapR : (s.app ⟨bb⟩).toFunctor.map
      ((eqToIso (((hliftZ_snd bb x.fst).trans hfz.symm).trans (htZ_snd bb z).symm)).hom) =
      eqToHom (congrArg (s.app ⟨bb⟩).toFunctor.obj (hliftZ_snd bb x.fst)) ≫
      (s.app ⟨bb⟩).toFunctor.map (eqToHom hfz.symm ≫ eqToHom (htZ_snd bb z).symm) := by
    simp only [eqToIso.hom, eqToHom_map, eqToHom_trans]
  rw [hmapL, hmapR, Category.assoc, hZ]
  simp only [Category.assoc]
  rw [Stacks.Chow.eqToHom_comp_eqToHom_comp]

private noncomputable def toZObjIso
    {X S : StackInGroupoids.{u}} (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    {T Z D W : Scheme.{u}}
    (t : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T) ⟶ S.toSchPseudofunctor)
    (s : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Z) ⟶ S.toSchPseudofunctor)
    (q : Z ⟶ T)
    (A₀ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D) ⟶ X.toSchPseudofunctor) (r : D ⟶ Z)
    (θZ : A₀ ≫ p ≅ ofPresheafHom (yoneda.map r) ≫ s)
    (θ : A₀ ≫ p ≅ ofPresheafHom (yoneda.map (r ≫ q)) ≫ t)
    (liftT : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p t)
    (hliftT_fst : ∀ (bb : Scheme.{u}ᵒᵖ) (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      ((liftT.app ⟨bb⟩).toFunctor.obj d).fst = (A₀.app ⟨bb⟩).toFunctor.obj d)
    (hliftT_snd : ∀ (bb : Scheme.{u}ᵒᵖ) (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      ((liftT.app ⟨bb⟩).toFunctor.obj d).snd =
        ((ofPresheafHom (yoneda.map (r ≫ q))).app ⟨bb⟩).toFunctor.obj d)
    (hliftT_iso : ∀ (bb : Scheme.{u}ᵒᵖ) (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      ((liftT.app ⟨bb⟩).toFunctor.obj d).iso.hom =
        eqToHom (congrArg (p.app ⟨bb⟩).toFunctor.obj (hliftT_fst bb d)) ≫
        (θ.hom.as.app ⟨bb⟩).toNatTrans.app d ≫
        eqToHom (congrArg (t.app ⟨bb⟩).toFunctor.obj (hliftT_snd bb d)).symm)
    (liftZ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p s)
    (hliftZ_fst : ∀ (bb : Scheme.{u}ᵒᵖ) (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      ((liftZ.app ⟨bb⟩).toFunctor.obj d).fst = (A₀.app ⟨bb⟩).toFunctor.obj d)
    (hliftZ_snd : ∀ (bb : Scheme.{u}ᵒᵖ) (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      ((liftZ.app ⟨bb⟩).toFunctor.obj d).snd =
        ((ofPresheafHom (yoneda.map r)).app ⟨bb⟩).toFunctor.obj d)
    (hliftZ_iso : ∀ (bb : Scheme.{u}ᵒᵖ) (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      ((liftZ.app ⟨bb⟩).toFunctor.obj d).iso.hom =
        eqToHom (congrArg (p.app ⟨bb⟩).toFunctor.obj (hliftZ_fst bb d)) ≫
        (θZ.hom.as.app ⟨bb⟩).toNatTrans.app d ≫
        eqToHom (congrArg (s.app ⟨bb⟩).toFunctor.obj (hliftZ_snd bb d)).symm)
    (tW : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p t)
    (b : W ⟶ T)
    (hb : ofPresheafHom (yoneda.map b) ≅
      tW ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p t)
    (tZ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (pullback q b)) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p s)
    (htZ_fst : ∀ (bb : Scheme.{u}ᵒᵖ) (z : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (pullback q b))).obj ⟨bb⟩),
      ((tZ.app ⟨bb⟩).toFunctor.obj z).fst =
        ((tW.app ⟨bb⟩).toFunctor.obj
          (((ofPresheafHom (yoneda.map (pullback.snd q b))).app ⟨bb⟩).toFunctor.obj z)).fst)
    (htZ_snd : ∀ (bb : Scheme.{u}ᵒᵖ) (z : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (pullback q b))).obj ⟨bb⟩),
      ((tZ.app ⟨bb⟩).toFunctor.obj z).snd =
        ((ofPresheafHom (yoneda.map (pullback.fst q b))).app ⟨bb⟩).toFunctor.obj z)
    (hcompat : ∀ (bb : Scheme.{u}ᵒᵖ)
      (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩)
      (z : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (pullback q b))).obj ⟨bb⟩)
      (φ₁ : (A₀.app ⟨bb⟩).toFunctor.obj d ⟶
        ((tW.app ⟨bb⟩).toFunctor.obj
          (((ofPresheafHom (yoneda.map (pullback.snd q b))).app ⟨bb⟩).toFunctor.obj z)).fst)
      (φ₂ : ((ofPresheafHom (yoneda.map r)).app ⟨bb⟩).toFunctor.obj d ⟶
        ((ofPresheafHom (yoneda.map (pullback.fst q b))).app ⟨bb⟩).toFunctor.obj z)
      (ψ₂ : ((ofPresheafHom (yoneda.map (r ≫ q))).app ⟨bb⟩).toFunctor.obj d ⟶
        ((tW.app ⟨bb⟩).toFunctor.obj
          (((ofPresheafHom (yoneda.map (pullback.snd q b))).app ⟨bb⟩).toFunctor.obj z)).snd),
      ((p.app ⟨bb⟩).toFunctor.map (φ₁ ≫ eqToHom (htZ_fst bb z).symm) ≫
          ((tZ.app ⟨bb⟩).toFunctor.obj z).iso.hom =
        (θZ.hom.as.app ⟨bb⟩).toNatTrans.app d ≫
        (s.app ⟨bb⟩).toFunctor.map (φ₂ ≫ eqToHom (htZ_snd bb z).symm)) ↔
      ((p.app ⟨bb⟩).toFunctor.map φ₁ ≫
          ((tW.app ⟨bb⟩).toFunctor.obj
            (((ofPresheafHom (yoneda.map (pullback.snd q b))).app ⟨bb⟩).toFunctor.obj z)).iso.hom =
        (θ.hom.as.app ⟨bb⟩).toNatTrans.app d ≫ (t.app ⟨bb⟩).toFunctor.map ψ₂))
    (bb : Scheme.{u}ᵒᵖ)
    (x : CategoricalPullback (liftT.app ⟨bb⟩).toFunctor (tW.app ⟨bb⟩).toFunctor) :
    (liftZ.app ⟨bb⟩).toFunctor.obj x.fst ≅
      (tZ.app ⟨bb⟩).toFunctor.obj (pntOfObj q r liftT hliftT_snd tW b hb bb x) :=
  CategoricalPullback.mkIso
    (eqToIso (hliftZ_fst bb x.fst) ≪≫
      (eqToIso (hliftT_fst bb x.fst)).symm ≪≫
      catPullbackFstIso x.iso ≪≫
      eqToIso ((congrArg (fun w => ((tW.app ⟨bb⟩).toFunctor.obj w).fst)
        (hs_pntOfObj q r liftT hliftT_snd tW b hb bb x).symm).trans
        (htZ_fst bb (pntOfObj q r liftT hliftT_snd tW b hb bb x)).symm))
    (eqToIso (((hliftZ_snd bb x.fst).trans
      (hf_pntOfObj q r liftT hliftT_snd tW b hb bb x).symm).trans
      (htZ_snd bb (pntOfObj q r liftT hliftT_snd tW b hb bb x)).symm))
    (toZObjIso_w p t s q A₀ r θZ θ liftT hliftT_fst hliftT_snd hliftT_iso
      liftZ hliftZ_fst hliftZ_snd hliftZ_iso tW b hb tZ htZ_fst htZ_snd hcompat bb x)

private lemma toZObjIso_hom_fst
    {X S : StackInGroupoids.{u}} (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    {T Z D W : Scheme.{u}}
    (t : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T) ⟶ S.toSchPseudofunctor)
    (s : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Z) ⟶ S.toSchPseudofunctor)
    (q : Z ⟶ T)
    (A₀ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D) ⟶ X.toSchPseudofunctor) (r : D ⟶ Z)
    (θZ : A₀ ≫ p ≅ ofPresheafHom (yoneda.map r) ≫ s)
    (θ : A₀ ≫ p ≅ ofPresheafHom (yoneda.map (r ≫ q)) ≫ t)
    (liftT : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p t)
    (hliftT_fst : ∀ (bb : Scheme.{u}ᵒᵖ) (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      ((liftT.app ⟨bb⟩).toFunctor.obj d).fst = (A₀.app ⟨bb⟩).toFunctor.obj d)
    (hliftT_snd : ∀ (bb : Scheme.{u}ᵒᵖ) (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      ((liftT.app ⟨bb⟩).toFunctor.obj d).snd =
        ((ofPresheafHom (yoneda.map (r ≫ q))).app ⟨bb⟩).toFunctor.obj d)
    (hliftT_iso : ∀ (bb : Scheme.{u}ᵒᵖ) (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      ((liftT.app ⟨bb⟩).toFunctor.obj d).iso.hom =
        eqToHom (congrArg (p.app ⟨bb⟩).toFunctor.obj (hliftT_fst bb d)) ≫
        (θ.hom.as.app ⟨bb⟩).toNatTrans.app d ≫
        eqToHom (congrArg (t.app ⟨bb⟩).toFunctor.obj (hliftT_snd bb d)).symm)
    (liftZ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p s)
    (hliftZ_fst : ∀ (bb : Scheme.{u}ᵒᵖ) (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      ((liftZ.app ⟨bb⟩).toFunctor.obj d).fst = (A₀.app ⟨bb⟩).toFunctor.obj d)
    (hliftZ_snd : ∀ (bb : Scheme.{u}ᵒᵖ) (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      ((liftZ.app ⟨bb⟩).toFunctor.obj d).snd =
        ((ofPresheafHom (yoneda.map r)).app ⟨bb⟩).toFunctor.obj d)
    (hliftZ_iso : ∀ (bb : Scheme.{u}ᵒᵖ) (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      ((liftZ.app ⟨bb⟩).toFunctor.obj d).iso.hom =
        eqToHom (congrArg (p.app ⟨bb⟩).toFunctor.obj (hliftZ_fst bb d)) ≫
        (θZ.hom.as.app ⟨bb⟩).toNatTrans.app d ≫
        eqToHom (congrArg (s.app ⟨bb⟩).toFunctor.obj (hliftZ_snd bb d)).symm)
    (tW : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p t)
    (b : W ⟶ T)
    (hb : ofPresheafHom (yoneda.map b) ≅
      tW ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p t)
    (tZ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (pullback q b)) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p s)
    (htZ_fst : ∀ (bb : Scheme.{u}ᵒᵖ) (z : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (pullback q b))).obj ⟨bb⟩),
      ((tZ.app ⟨bb⟩).toFunctor.obj z).fst =
        ((tW.app ⟨bb⟩).toFunctor.obj
          (((ofPresheafHom (yoneda.map (pullback.snd q b))).app ⟨bb⟩).toFunctor.obj z)).fst)
    (htZ_snd : ∀ (bb : Scheme.{u}ᵒᵖ) (z : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (pullback q b))).obj ⟨bb⟩),
      ((tZ.app ⟨bb⟩).toFunctor.obj z).snd =
        ((ofPresheafHom (yoneda.map (pullback.fst q b))).app ⟨bb⟩).toFunctor.obj z)
    (hcompat : ∀ (bb : Scheme.{u}ᵒᵖ)
      (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩)
      (z : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (pullback q b))).obj ⟨bb⟩)
      (φ₁ : (A₀.app ⟨bb⟩).toFunctor.obj d ⟶
        ((tW.app ⟨bb⟩).toFunctor.obj
          (((ofPresheafHom (yoneda.map (pullback.snd q b))).app ⟨bb⟩).toFunctor.obj z)).fst)
      (φ₂ : ((ofPresheafHom (yoneda.map r)).app ⟨bb⟩).toFunctor.obj d ⟶
        ((ofPresheafHom (yoneda.map (pullback.fst q b))).app ⟨bb⟩).toFunctor.obj z)
      (ψ₂ : ((ofPresheafHom (yoneda.map (r ≫ q))).app ⟨bb⟩).toFunctor.obj d ⟶
        ((tW.app ⟨bb⟩).toFunctor.obj
          (((ofPresheafHom (yoneda.map (pullback.snd q b))).app ⟨bb⟩).toFunctor.obj z)).snd),
      ((p.app ⟨bb⟩).toFunctor.map (φ₁ ≫ eqToHom (htZ_fst bb z).symm) ≫
          ((tZ.app ⟨bb⟩).toFunctor.obj z).iso.hom =
        (θZ.hom.as.app ⟨bb⟩).toNatTrans.app d ≫
        (s.app ⟨bb⟩).toFunctor.map (φ₂ ≫ eqToHom (htZ_snd bb z).symm)) ↔
      ((p.app ⟨bb⟩).toFunctor.map φ₁ ≫
          ((tW.app ⟨bb⟩).toFunctor.obj
            (((ofPresheafHom (yoneda.map (pullback.snd q b))).app ⟨bb⟩).toFunctor.obj z)).iso.hom =
        (θ.hom.as.app ⟨bb⟩).toNatTrans.app d ≫ (t.app ⟨bb⟩).toFunctor.map ψ₂))
    (bb : Scheme.{u}ᵒᵖ)
    (x : CategoricalPullback (liftT.app ⟨bb⟩).toFunctor (tW.app ⟨bb⟩).toFunctor) :
    (toZObjIso p t s q A₀ r θZ θ liftT hliftT_fst hliftT_snd hliftT_iso
      liftZ hliftZ_fst hliftZ_snd hliftZ_iso tW b hb tZ htZ_fst htZ_snd hcompat bb x).hom.fst =
      eqToHom (hliftZ_fst bb x.fst) ≫
      eqToHom (hliftT_fst bb x.fst).symm ≫
      x.iso.hom.fst ≫
      eqToHom ((congrArg (fun w => ((tW.app ⟨bb⟩).toFunctor.obj w).fst)
        (hs_pntOfObj q r liftT hliftT_snd tW b hb bb x).symm).trans
        (htZ_fst bb (pntOfObj q r liftT hliftT_snd tW b hb bb x)).symm) :=
  rfl

private lemma toZFunctorMap_w
    {X S : StackInGroupoids.{u}} (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    {T Z D W : Scheme.{u}}
    (t : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T) ⟶ S.toSchPseudofunctor)
    (s : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Z) ⟶ S.toSchPseudofunctor)
    (q : Z ⟶ T)
    (A₀ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D) ⟶ X.toSchPseudofunctor) (r : D ⟶ Z)
    (θZ : A₀ ≫ p ≅ ofPresheafHom (yoneda.map r) ≫ s)
    (θ : A₀ ≫ p ≅ ofPresheafHom (yoneda.map (r ≫ q)) ≫ t)
    (liftT : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p t)
    (hliftT_fst : ∀ (bb : Scheme.{u}ᵒᵖ) (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      ((liftT.app ⟨bb⟩).toFunctor.obj d).fst = (A₀.app ⟨bb⟩).toFunctor.obj d)
    (hliftT_snd : ∀ (bb : Scheme.{u}ᵒᵖ) (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      ((liftT.app ⟨bb⟩).toFunctor.obj d).snd =
        ((ofPresheafHom (yoneda.map (r ≫ q))).app ⟨bb⟩).toFunctor.obj d)
    (hliftT_iso : ∀ (bb : Scheme.{u}ᵒᵖ) (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      ((liftT.app ⟨bb⟩).toFunctor.obj d).iso.hom =
        eqToHom (congrArg (p.app ⟨bb⟩).toFunctor.obj (hliftT_fst bb d)) ≫
        (θ.hom.as.app ⟨bb⟩).toNatTrans.app d ≫
        eqToHom (congrArg (t.app ⟨bb⟩).toFunctor.obj (hliftT_snd bb d)).symm)
    (liftZ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p s)
    (hliftZ_fst : ∀ (bb : Scheme.{u}ᵒᵖ) (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      ((liftZ.app ⟨bb⟩).toFunctor.obj d).fst = (A₀.app ⟨bb⟩).toFunctor.obj d)
    (hliftZ_snd : ∀ (bb : Scheme.{u}ᵒᵖ) (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      ((liftZ.app ⟨bb⟩).toFunctor.obj d).snd =
        ((ofPresheafHom (yoneda.map r)).app ⟨bb⟩).toFunctor.obj d)
    (hliftZ_iso : ∀ (bb : Scheme.{u}ᵒᵖ) (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      ((liftZ.app ⟨bb⟩).toFunctor.obj d).iso.hom =
        eqToHom (congrArg (p.app ⟨bb⟩).toFunctor.obj (hliftZ_fst bb d)) ≫
        (θZ.hom.as.app ⟨bb⟩).toNatTrans.app d ≫
        eqToHom (congrArg (s.app ⟨bb⟩).toFunctor.obj (hliftZ_snd bb d)).symm)
    (tW : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p t)
    (b : W ⟶ T)
    (hb : ofPresheafHom (yoneda.map b) ≅
      tW ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p t)
    (tZ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (pullback q b)) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p s)
    (htZ_fst : ∀ (bb : Scheme.{u}ᵒᵖ) (z : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (pullback q b))).obj ⟨bb⟩),
      ((tZ.app ⟨bb⟩).toFunctor.obj z).fst =
        ((tW.app ⟨bb⟩).toFunctor.obj
          (((ofPresheafHom (yoneda.map (pullback.snd q b))).app ⟨bb⟩).toFunctor.obj z)).fst)
    (htZ_snd : ∀ (bb : Scheme.{u}ᵒᵖ) (z : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (pullback q b))).obj ⟨bb⟩),
      ((tZ.app ⟨bb⟩).toFunctor.obj z).snd =
        ((ofPresheafHom (yoneda.map (pullback.fst q b))).app ⟨bb⟩).toFunctor.obj z)
    (hcompat : ∀ (bb : Scheme.{u}ᵒᵖ)
      (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩)
      (z : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (pullback q b))).obj ⟨bb⟩)
      (φ₁ : (A₀.app ⟨bb⟩).toFunctor.obj d ⟶
        ((tW.app ⟨bb⟩).toFunctor.obj
          (((ofPresheafHom (yoneda.map (pullback.snd q b))).app ⟨bb⟩).toFunctor.obj z)).fst)
      (φ₂ : ((ofPresheafHom (yoneda.map r)).app ⟨bb⟩).toFunctor.obj d ⟶
        ((ofPresheafHom (yoneda.map (pullback.fst q b))).app ⟨bb⟩).toFunctor.obj z)
      (ψ₂ : ((ofPresheafHom (yoneda.map (r ≫ q))).app ⟨bb⟩).toFunctor.obj d ⟶
        ((tW.app ⟨bb⟩).toFunctor.obj
          (((ofPresheafHom (yoneda.map (pullback.snd q b))).app ⟨bb⟩).toFunctor.obj z)).snd),
      ((p.app ⟨bb⟩).toFunctor.map (φ₁ ≫ eqToHom (htZ_fst bb z).symm) ≫
          ((tZ.app ⟨bb⟩).toFunctor.obj z).iso.hom =
        (θZ.hom.as.app ⟨bb⟩).toNatTrans.app d ≫
        (s.app ⟨bb⟩).toFunctor.map (φ₂ ≫ eqToHom (htZ_snd bb z).symm)) ↔
      ((p.app ⟨bb⟩).toFunctor.map φ₁ ≫
          ((tW.app ⟨bb⟩).toFunctor.obj
            (((ofPresheafHom (yoneda.map (pullback.snd q b))).app ⟨bb⟩).toFunctor.obj z)).iso.hom =
        (θ.hom.as.app ⟨bb⟩).toNatTrans.app d ≫ (t.app ⟨bb⟩).toFunctor.map ψ₂))
    (bb : Scheme.{u}ᵒᵖ)
    {x y : CategoricalPullback (liftT.app ⟨bb⟩).toFunctor (tW.app ⟨bb⟩).toFunctor}
    (φ : x ⟶ y)
    (hd : x.fst = y.fst) (hw : x.snd = y.snd)
    (hp : pntOfObj q r liftT hliftT_snd tW b hb bb x =
      pntOfObj q r liftT hliftT_snd tW b hb bb y) :
    (liftZ.app ⟨bb⟩).toFunctor.map φ.fst ≫
      (toZObjIso p t s q A₀ r θZ θ liftT hliftT_fst hliftT_snd hliftT_iso
        liftZ hliftZ_fst hliftZ_snd hliftZ_iso tW b hb tZ htZ_fst htZ_snd hcompat bb y).hom =
    (toZObjIso p t s q A₀ r θZ θ liftT hliftT_fst hliftT_snd hliftT_iso
      liftZ hliftZ_fst hliftZ_snd hliftZ_iso tW b hb tZ htZ_fst htZ_snd hcompat bb x).hom ≫
      (tZ.app ⟨bb⟩).toFunctor.map (eqToHom hp) :=
  set_option backward.isDefEq.respectTransparency false in
  by
  apply CategoricalPullback.hom_ext
  · have hφw :
        ((liftT.app ⟨bb⟩).toFunctor.map φ.fst).fst ≫ y.iso.hom.fst =
        x.iso.hom.fst ≫ ((tW.app ⟨bb⟩).toFunctor.map φ.snd).fst :=
      congrArg CategoricalPullback.Hom.fst φ.w
    have hfstL := lift_map_fst_eq A₀ liftT liftZ bb (hliftT_fst bb) (hliftZ_fst bb) hd φ.fst
    have hsndR :
        ((tZ.app ⟨bb⟩).toFunctor.map (eqToHom hp)).fst =
        eqToHom ((htZ_fst bb (pntOfObj q r liftT hliftT_snd tW b hb bb x)).trans
          (congrArg (fun w => ((tW.app ⟨bb⟩).toFunctor.obj w).fst)
            (hs_pntOfObj q r liftT hliftT_snd tW b hb bb x))) ≫
        ((tW.app ⟨bb⟩).toFunctor.map φ.snd).fst ≫
        eqToHom ((congrArg (fun w => ((tW.app ⟨bb⟩).toFunctor.obj w).fst)
            (hs_pntOfObj q r liftT hliftT_snd tW b hb bb y).symm).trans
          (htZ_fst bb (pntOfObj q r liftT hliftT_snd tW b hb bb y)).symm) := by
      have h2 : φ.snd = eqToHom hw := ofPresheaf_hom_eq _ _
      rw [h2, catPullback_map_eqToHom_fst (tZ.app ⟨bb⟩).toFunctor hp,
        catPullback_map_eqToHom_fst (tW.app ⟨bb⟩).toFunctor hw, eqToHom_trans, eqToHom_trans]
    change ((liftZ.app ⟨bb⟩).toFunctor.map φ.fst).fst ≫
        (toZObjIso p t s q A₀ r θZ θ liftT hliftT_fst hliftT_snd hliftT_iso
          liftZ hliftZ_fst hliftZ_snd hliftZ_iso tW b hb tZ htZ_fst htZ_snd hcompat bb y).hom.fst =
      (toZObjIso p t s q A₀ r θZ θ liftT hliftT_fst hliftT_snd hliftT_iso
        liftZ hliftZ_fst hliftZ_snd hliftZ_iso tW b hb tZ htZ_fst htZ_snd hcompat bb x).hom.fst ≫
        ((tZ.app ⟨bb⟩).toFunctor.map (eqToHom hp)).fst
    rw [toZObjIso_hom_fst, toZObjIso_hom_fst, hfstL, hsndR]
    simp only [Category.assoc]
    refine congrArg (eqToHom (hliftZ_fst bb x.fst) ≫ ·)
      (congrArg (eqToHom (hliftT_fst bb x.fst).symm ≫ ·) ?_)
    rw [eqToHom_cancel4, Stacks.Chow.eqToHom_comp_eqToHom_comp, ← Category.assoc _ y.iso.hom.fst, hφw, Category.assoc]
  · exact ofPresheaf_hom_eq _ _

private noncomputable def toZFunctor
    {X S : StackInGroupoids.{u}} (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    {T Z D W : Scheme.{u}}
    (t : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T) ⟶ S.toSchPseudofunctor)
    (s : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Z) ⟶ S.toSchPseudofunctor)
    (q : Z ⟶ T)
    (A₀ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D) ⟶ X.toSchPseudofunctor) (r : D ⟶ Z)
    (θZ : A₀ ≫ p ≅ ofPresheafHom (yoneda.map r) ≫ s)
    (θ : A₀ ≫ p ≅ ofPresheafHom (yoneda.map (r ≫ q)) ≫ t)
    (liftT : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p t)
    (hliftT_fst : ∀ (bb : Scheme.{u}ᵒᵖ) (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      ((liftT.app ⟨bb⟩).toFunctor.obj d).fst = (A₀.app ⟨bb⟩).toFunctor.obj d)
    (hliftT_snd : ∀ (bb : Scheme.{u}ᵒᵖ) (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      ((liftT.app ⟨bb⟩).toFunctor.obj d).snd =
        ((ofPresheafHom (yoneda.map (r ≫ q))).app ⟨bb⟩).toFunctor.obj d)
    (hliftT_iso : ∀ (bb : Scheme.{u}ᵒᵖ) (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      ((liftT.app ⟨bb⟩).toFunctor.obj d).iso.hom =
        eqToHom (congrArg (p.app ⟨bb⟩).toFunctor.obj (hliftT_fst bb d)) ≫
        (θ.hom.as.app ⟨bb⟩).toNatTrans.app d ≫
        eqToHom (congrArg (t.app ⟨bb⟩).toFunctor.obj (hliftT_snd bb d)).symm)
    (liftZ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p s)
    (hliftZ_fst : ∀ (bb : Scheme.{u}ᵒᵖ) (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      ((liftZ.app ⟨bb⟩).toFunctor.obj d).fst = (A₀.app ⟨bb⟩).toFunctor.obj d)
    (hliftZ_snd : ∀ (bb : Scheme.{u}ᵒᵖ) (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      ((liftZ.app ⟨bb⟩).toFunctor.obj d).snd =
        ((ofPresheafHom (yoneda.map r)).app ⟨bb⟩).toFunctor.obj d)
    (hliftZ_iso : ∀ (bb : Scheme.{u}ᵒᵖ) (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      ((liftZ.app ⟨bb⟩).toFunctor.obj d).iso.hom =
        eqToHom (congrArg (p.app ⟨bb⟩).toFunctor.obj (hliftZ_fst bb d)) ≫
        (θZ.hom.as.app ⟨bb⟩).toNatTrans.app d ≫
        eqToHom (congrArg (s.app ⟨bb⟩).toFunctor.obj (hliftZ_snd bb d)).symm)
    (tW : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p t)
    (b : W ⟶ T)
    (hb : ofPresheafHom (yoneda.map b) ≅
      tW ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p t)
    (tZ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (pullback q b)) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p s)
    (htZ_fst : ∀ (bb : Scheme.{u}ᵒᵖ) (z : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (pullback q b))).obj ⟨bb⟩),
      ((tZ.app ⟨bb⟩).toFunctor.obj z).fst =
        ((tW.app ⟨bb⟩).toFunctor.obj
          (((ofPresheafHom (yoneda.map (pullback.snd q b))).app ⟨bb⟩).toFunctor.obj z)).fst)
    (htZ_snd : ∀ (bb : Scheme.{u}ᵒᵖ) (z : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (pullback q b))).obj ⟨bb⟩),
      ((tZ.app ⟨bb⟩).toFunctor.obj z).snd =
        ((ofPresheafHom (yoneda.map (pullback.fst q b))).app ⟨bb⟩).toFunctor.obj z)
    (hcompat : ∀ (bb : Scheme.{u}ᵒᵖ)
      (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩)
      (z : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (pullback q b))).obj ⟨bb⟩)
      (φ₁ : (A₀.app ⟨bb⟩).toFunctor.obj d ⟶
        ((tW.app ⟨bb⟩).toFunctor.obj
          (((ofPresheafHom (yoneda.map (pullback.snd q b))).app ⟨bb⟩).toFunctor.obj z)).fst)
      (φ₂ : ((ofPresheafHom (yoneda.map r)).app ⟨bb⟩).toFunctor.obj d ⟶
        ((ofPresheafHom (yoneda.map (pullback.fst q b))).app ⟨bb⟩).toFunctor.obj z)
      (ψ₂ : ((ofPresheafHom (yoneda.map (r ≫ q))).app ⟨bb⟩).toFunctor.obj d ⟶
        ((tW.app ⟨bb⟩).toFunctor.obj
          (((ofPresheafHom (yoneda.map (pullback.snd q b))).app ⟨bb⟩).toFunctor.obj z)).snd),
      ((p.app ⟨bb⟩).toFunctor.map (φ₁ ≫ eqToHom (htZ_fst bb z).symm) ≫
          ((tZ.app ⟨bb⟩).toFunctor.obj z).iso.hom =
        (θZ.hom.as.app ⟨bb⟩).toNatTrans.app d ≫
        (s.app ⟨bb⟩).toFunctor.map (φ₂ ≫ eqToHom (htZ_snd bb z).symm)) ↔
      ((p.app ⟨bb⟩).toFunctor.map φ₁ ≫
          ((tW.app ⟨bb⟩).toFunctor.obj
            (((ofPresheafHom (yoneda.map (pullback.snd q b))).app ⟨bb⟩).toFunctor.obj z)).iso.hom =
        (θ.hom.as.app ⟨bb⟩).toNatTrans.app d ≫ (t.app ⟨bb⟩).toFunctor.map ψ₂))
    (bb : Scheme.{u}ᵒᵖ) :
    CategoricalPullback (liftT.app ⟨bb⟩).toFunctor (tW.app ⟨bb⟩).toFunctor ⥤
      CategoricalPullback (liftZ.app ⟨bb⟩).toFunctor (tZ.app ⟨bb⟩).toFunctor :=
  mkCatPullbackFunctor ofPresheaf_hom_eq ofPresheaf_hom_eq
    (fun x => x.fst)
    (pntOfObj q r liftT hliftT_snd tW b hb bb)
    (toZObjIso p t s q A₀ r θZ θ liftT hliftT_fst hliftT_snd hliftT_iso
      liftZ hliftZ_fst hliftZ_snd hliftZ_iso tW b hb tZ htZ_fst htZ_snd hcompat bb)
    (fun φ => φ.fst)
    (fun φ => eqToHom (pntOfObj_eq_of_hom q r liftT hliftT_snd tW b hb bb φ))
    (fun φ => toZFunctorMap_w p t s q A₀ r θZ θ liftT hliftT_fst hliftT_snd hliftT_iso
      liftZ hliftZ_fst hliftZ_snd hliftZ_iso tW b hb tZ htZ_fst htZ_snd hcompat bb φ
      ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj D) bb).injective
        (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj D) φ.fst))
      ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj W) bb).injective
        (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj W) φ.snd))
      (pntOfObj_eq_of_hom q r liftT hliftT_snd tW b hb bb φ))

private lemma toZFunctor_essSurj
    {X S : StackInGroupoids.{u}} (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    {T Z D W : Scheme.{u}}
    (t : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T) ⟶ S.toSchPseudofunctor)
    (s : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Z) ⟶ S.toSchPseudofunctor)
    (q : Z ⟶ T)
    (A₀ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D) ⟶ X.toSchPseudofunctor) (r : D ⟶ Z)
    (θZ : A₀ ≫ p ≅ ofPresheafHom (yoneda.map r) ≫ s)
    (θ : A₀ ≫ p ≅ ofPresheafHom (yoneda.map (r ≫ q)) ≫ t)
    (liftT : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p t)
    (hliftT_fst : ∀ (bb : Scheme.{u}ᵒᵖ) (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      ((liftT.app ⟨bb⟩).toFunctor.obj d).fst = (A₀.app ⟨bb⟩).toFunctor.obj d)
    (hliftT_snd : ∀ (bb : Scheme.{u}ᵒᵖ) (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      ((liftT.app ⟨bb⟩).toFunctor.obj d).snd =
        ((ofPresheafHom (yoneda.map (r ≫ q))).app ⟨bb⟩).toFunctor.obj d)
    (hliftT_iso : ∀ (bb : Scheme.{u}ᵒᵖ) (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      ((liftT.app ⟨bb⟩).toFunctor.obj d).iso.hom =
        eqToHom (congrArg (p.app ⟨bb⟩).toFunctor.obj (hliftT_fst bb d)) ≫
        (θ.hom.as.app ⟨bb⟩).toNatTrans.app d ≫
        eqToHom (congrArg (t.app ⟨bb⟩).toFunctor.obj (hliftT_snd bb d)).symm)
    (liftZ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p s)
    (hliftZ_fst : ∀ (bb : Scheme.{u}ᵒᵖ) (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      ((liftZ.app ⟨bb⟩).toFunctor.obj d).fst = (A₀.app ⟨bb⟩).toFunctor.obj d)
    (hliftZ_snd : ∀ (bb : Scheme.{u}ᵒᵖ) (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      ((liftZ.app ⟨bb⟩).toFunctor.obj d).snd =
        ((ofPresheafHom (yoneda.map r)).app ⟨bb⟩).toFunctor.obj d)
    (hliftZ_iso : ∀ (bb : Scheme.{u}ᵒᵖ) (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      ((liftZ.app ⟨bb⟩).toFunctor.obj d).iso.hom =
        eqToHom (congrArg (p.app ⟨bb⟩).toFunctor.obj (hliftZ_fst bb d)) ≫
        (θZ.hom.as.app ⟨bb⟩).toNatTrans.app d ≫
        eqToHom (congrArg (s.app ⟨bb⟩).toFunctor.obj (hliftZ_snd bb d)).symm)
    (tW : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p t)
    (b : W ⟶ T)
    (hb : ofPresheafHom (yoneda.map b) ≅
      tW ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p t)
    (tZ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (pullback q b)) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p s)
    (htZ_fst : ∀ (bb : Scheme.{u}ᵒᵖ) (z : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (pullback q b))).obj ⟨bb⟩),
      ((tZ.app ⟨bb⟩).toFunctor.obj z).fst =
        ((tW.app ⟨bb⟩).toFunctor.obj
          (((ofPresheafHom (yoneda.map (pullback.snd q b))).app ⟨bb⟩).toFunctor.obj z)).fst)
    (htZ_snd : ∀ (bb : Scheme.{u}ᵒᵖ) (z : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (pullback q b))).obj ⟨bb⟩),
      ((tZ.app ⟨bb⟩).toFunctor.obj z).snd =
        ((ofPresheafHom (yoneda.map (pullback.fst q b))).app ⟨bb⟩).toFunctor.obj z)
    (hcompat : ∀ (bb : Scheme.{u}ᵒᵖ)
      (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩)
      (z : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (pullback q b))).obj ⟨bb⟩)
      (φ₁ : (A₀.app ⟨bb⟩).toFunctor.obj d ⟶
        ((tW.app ⟨bb⟩).toFunctor.obj
          (((ofPresheafHom (yoneda.map (pullback.snd q b))).app ⟨bb⟩).toFunctor.obj z)).fst)
      (φ₂ : ((ofPresheafHom (yoneda.map r)).app ⟨bb⟩).toFunctor.obj d ⟶
        ((ofPresheafHom (yoneda.map (pullback.fst q b))).app ⟨bb⟩).toFunctor.obj z)
      (ψ₂ : ((ofPresheafHom (yoneda.map (r ≫ q))).app ⟨bb⟩).toFunctor.obj d ⟶
        ((tW.app ⟨bb⟩).toFunctor.obj
          (((ofPresheafHom (yoneda.map (pullback.snd q b))).app ⟨bb⟩).toFunctor.obj z)).snd),
      ((p.app ⟨bb⟩).toFunctor.map (φ₁ ≫ eqToHom (htZ_fst bb z).symm) ≫
          ((tZ.app ⟨bb⟩).toFunctor.obj z).iso.hom =
        (θZ.hom.as.app ⟨bb⟩).toNatTrans.app d ≫
        (s.app ⟨bb⟩).toFunctor.map (φ₂ ≫ eqToHom (htZ_snd bb z).symm)) ↔
      ((p.app ⟨bb⟩).toFunctor.map φ₁ ≫
          ((tW.app ⟨bb⟩).toFunctor.obj
            (((ofPresheafHom (yoneda.map (pullback.snd q b))).app ⟨bb⟩).toFunctor.obj z)).iso.hom =
        (θ.hom.as.app ⟨bb⟩).toNatTrans.app d ≫ (t.app ⟨bb⟩).toFunctor.map ψ₂))
    (bb : Scheme.{u}ᵒᵖ) :
    (toZFunctor p t s q A₀ r θZ θ liftT hliftT_fst hliftT_snd hliftT_iso
      liftZ hliftZ_fst hliftZ_snd hliftZ_iso tW b hb tZ htZ_fst htZ_snd hcompat bb).EssSurj :=
  set_option backward.isDefEq.respectTransparency false in
  by
  refine ⟨fun y => ?_⟩
  let w := ((ofPresheafHom (yoneda.map (pullback.snd q b))).app ⟨bb⟩).toFunctor.obj y.snd
  have hT_eq :
      Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) bb
        ((liftT.app ⟨bb⟩).toFunctor.obj y.fst).snd =
      Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) bb
        ((tW.app ⟨bb⟩).toFunctor.obj w).snd := by
    have hz := Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj Z) y.iso.hom.snd
    rw [hliftZ_snd bb y.fst, htZ_snd bb y.snd] at hz
    have hz' : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj D) bb y.fst ≫ r =
        Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (pullback q b)) bb y.snd ≫
          pullback.fst q b := hz
    have hb' : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) bb
          (((ofPresheafHom (yoneda.map b)).app ⟨bb⟩).toFunctor.obj w) =
        Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) bb
          ((tW.app ⟨bb⟩).toFunctor.obj w).snd :=
      Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj T)
        ((hb.hom.as.app ⟨bb⟩).toNatTrans.app w)
    rw [hliftT_snd bb y.fst]
    change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj D) bb y.fst ≫ (r ≫ q) = _
    rw [← hb']
    change _ = (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (pullback q b)) bb y.snd ≫
      pullback.snd q b) ≫ b
    rw [← Category.assoc, hz', Category.assoc, pullback.condition, Category.assoc]
  let x : CategoricalPullback (liftT.app ⟨bb⟩).toFunctor (tW.app ⟨bb⟩).toFunctor :=
    ⟨y.fst, w,
      CategoricalPullback.mkIso
        (eqToIso (hliftT_fst bb y.fst) ≪≫
          (eqToIso (hliftZ_fst bb y.fst)).symm ≪≫
          catPullbackFstIso y.iso ≪≫
          eqToIso (htZ_fst bb y.snd))
        (Pseudofunctor.ofPresheaf.isoMk (P := yoneda.obj T) (X := bb) hT_eq)
        (by
          have hyw := y.iso.hom.w
          rw [hliftZ_iso bb y.fst] at hyw
          have hyw' := congrArg (eqToHom (congrArg (p.app ⟨bb⟩).toFunctor.obj (hliftZ_fst bb y.fst)).symm ≫ ·) hyw
          simp only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp] at hyw'
          have hZ : (p.app ⟨bb⟩).toFunctor.map
                ((eqToHom (hliftZ_fst bb y.fst).symm ≫ y.iso.hom.fst ≫ eqToHom (htZ_fst bb y.snd)) ≫
                  eqToHom (htZ_fst bb y.snd).symm) ≫
              ((tZ.app ⟨bb⟩).toFunctor.obj y.snd).iso.hom =
              (θZ.hom.as.app ⟨bb⟩).toNatTrans.app y.fst ≫
              (s.app ⟨bb⟩).toFunctor.map
                ((eqToHom (hliftZ_snd bb y.fst).symm ≫ y.iso.hom.snd ≫ eqToHom (htZ_snd bb y.snd)) ≫
                  eqToHom (htZ_snd bb y.snd).symm) := by
            simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
              CategoryTheory.Functor.map_comp, eqToHom_map]
            simpa only [Category.assoc] using hyw'
          have hT := (hcompat bb y.fst y.snd _ _
            (eqToHom (hliftT_snd bb y.fst).symm ≫
              (Pseudofunctor.ofPresheaf.isoMk (P := yoneda.obj T) (X := bb) hT_eq).hom)).mp hZ
          rw [hliftT_iso bb y.fst]
          simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv, catPullbackFstIso]
          rw [CategoryTheory.Functor.map_comp (p.app ⟨bb⟩).toFunctor, eqToHom_map, Category.assoc]
          change eqToHom _ ≫
              ((p.app ⟨bb⟩).toFunctor.map
                (eqToHom (hliftZ_fst bb y.fst).symm ≫ y.iso.hom.fst ≫ eqToHom (htZ_fst bb y.snd)) ≫
              ((tW.app ⟨bb⟩).toFunctor.obj
                (((ofPresheafHom (yoneda.map (pullback.snd q b))).app ⟨bb⟩).toFunctor.obj y.snd)).iso.hom) = _
          rw [hT, CategoryTheory.Functor.map_comp (t.app ⟨bb⟩).toFunctor, eqToHom_map]
          simp only [Category.assoc])⟩
  have hp : pntOfObj q r liftT hliftT_snd tW b hb bb x = y.snd := by
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (pullback q b)) bb).injective
    apply pullback.hom_ext
    · change (pullback.lift _ _ _) ≫ pullback.fst q b = _
      rw [pullback.lift_fst]
      have hz := Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj Z) y.iso.hom.snd
      rw [hliftZ_snd bb y.fst, htZ_snd bb y.snd] at hz
      exact hz
    · change (pullback.lift _ _ _) ≫ pullback.snd q b = _
      rw [pullback.lift_snd]
      rfl
  refine ⟨x, ⟨CategoricalPullback.mkIso (Iso.refl _) (eqToIso hp) ?_⟩⟩
  apply CategoricalPullback.hom_ext
  · change ((liftZ.app ⟨bb⟩).toFunctor.map (𝟙 _)).fst ≫ y.iso.hom.fst =
      (toZObjIso p t s q A₀ r θZ θ liftT hliftT_fst hliftT_snd hliftT_iso
        liftZ hliftZ_fst hliftZ_snd hliftZ_iso tW b hb tZ htZ_fst htZ_snd hcompat bb x).hom.fst ≫
        ((tZ.app ⟨bb⟩).toFunctor.map (eqToHom hp)).fst
    rw [CategoryTheory.Functor.map_id, TauCeti.Stack.twoFiberProduct.id_fst', Category.id_comp,
      toZObjIso_hom_fst, catPullback_map_eqToHom_fst (tZ.app ⟨bb⟩).toFunctor hp]
    have hx_fst : x.iso.hom.fst =
        eqToHom (hliftT_fst bb y.fst) ≫
        eqToHom (hliftZ_fst bb y.fst).symm ≫
        y.iso.hom.fst ≫
        eqToHom (htZ_fst bb y.snd) := rfl
    rw [hx_fst]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rw [← Category.assoc (eqToHom (hliftZ_fst bb y.fst)),
      ← Category.assoc (eqToHom (hliftZ_fst bb y.fst) ≫ _),
      ← Category.assoc _ (eqToHom (hliftZ_fst bb y.fst).symm) y.iso.hom.fst]
    have hLcancel' :
        ((eqToHom (hliftZ_fst bb y.fst) ≫ eqToHom (hliftT_fst bb y.fst).symm) ≫
          eqToHom (hliftT_fst bb y.fst)) ≫ eqToHom (hliftZ_fst bb y.fst).symm = 𝟙 _ := by
      simp only [eqToHom_trans, eqToHom_refl]
    rw [hLcancel', Category.id_comp]
  · exact ofPresheaf_hom_eq _ _

private lemma toZFunctor_isEquivalence
    {X S : StackInGroupoids.{u}} (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    {T Z D W : Scheme.{u}}
    (t : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T) ⟶ S.toSchPseudofunctor)
    (s : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Z) ⟶ S.toSchPseudofunctor)
    (q : Z ⟶ T)
    (A₀ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D) ⟶ X.toSchPseudofunctor) (r : D ⟶ Z)
    (θZ : A₀ ≫ p ≅ ofPresheafHom (yoneda.map r) ≫ s)
    (θ : A₀ ≫ p ≅ ofPresheafHom (yoneda.map (r ≫ q)) ≫ t)
    (liftT : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p t)
    (hliftT_fst : ∀ (bb : Scheme.{u}ᵒᵖ) (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      ((liftT.app ⟨bb⟩).toFunctor.obj d).fst = (A₀.app ⟨bb⟩).toFunctor.obj d)
    (hliftT_snd : ∀ (bb : Scheme.{u}ᵒᵖ) (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      ((liftT.app ⟨bb⟩).toFunctor.obj d).snd =
        ((ofPresheafHom (yoneda.map (r ≫ q))).app ⟨bb⟩).toFunctor.obj d)
    (hliftT_iso : ∀ (bb : Scheme.{u}ᵒᵖ) (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      ((liftT.app ⟨bb⟩).toFunctor.obj d).iso.hom =
        eqToHom (congrArg (p.app ⟨bb⟩).toFunctor.obj (hliftT_fst bb d)) ≫
        (θ.hom.as.app ⟨bb⟩).toNatTrans.app d ≫
        eqToHom (congrArg (t.app ⟨bb⟩).toFunctor.obj (hliftT_snd bb d)).symm)
    (liftZ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p s)
    (hliftZ_fst : ∀ (bb : Scheme.{u}ᵒᵖ) (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      ((liftZ.app ⟨bb⟩).toFunctor.obj d).fst = (A₀.app ⟨bb⟩).toFunctor.obj d)
    (hliftZ_snd : ∀ (bb : Scheme.{u}ᵒᵖ) (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      ((liftZ.app ⟨bb⟩).toFunctor.obj d).snd =
        ((ofPresheafHom (yoneda.map r)).app ⟨bb⟩).toFunctor.obj d)
    (hliftZ_iso : ∀ (bb : Scheme.{u}ᵒᵖ) (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      ((liftZ.app ⟨bb⟩).toFunctor.obj d).iso.hom =
        eqToHom (congrArg (p.app ⟨bb⟩).toFunctor.obj (hliftZ_fst bb d)) ≫
        (θZ.hom.as.app ⟨bb⟩).toNatTrans.app d ≫
        eqToHom (congrArg (s.app ⟨bb⟩).toFunctor.obj (hliftZ_snd bb d)).symm)
    (tW : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p t)
    (b : W ⟶ T)
    (hb : ofPresheafHom (yoneda.map b) ≅
      tW ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p t)
    (tZ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (pullback q b)) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p s)
    (htZ_fst : ∀ (bb : Scheme.{u}ᵒᵖ) (z : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (pullback q b))).obj ⟨bb⟩),
      ((tZ.app ⟨bb⟩).toFunctor.obj z).fst =
        ((tW.app ⟨bb⟩).toFunctor.obj
          (((ofPresheafHom (yoneda.map (pullback.snd q b))).app ⟨bb⟩).toFunctor.obj z)).fst)
    (htZ_snd : ∀ (bb : Scheme.{u}ᵒᵖ) (z : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (pullback q b))).obj ⟨bb⟩),
      ((tZ.app ⟨bb⟩).toFunctor.obj z).snd =
        ((ofPresheafHom (yoneda.map (pullback.fst q b))).app ⟨bb⟩).toFunctor.obj z)
    (hcompat : ∀ (bb : Scheme.{u}ᵒᵖ)
      (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩)
      (z : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (pullback q b))).obj ⟨bb⟩)
      (φ₁ : (A₀.app ⟨bb⟩).toFunctor.obj d ⟶
        ((tW.app ⟨bb⟩).toFunctor.obj
          (((ofPresheafHom (yoneda.map (pullback.snd q b))).app ⟨bb⟩).toFunctor.obj z)).fst)
      (φ₂ : ((ofPresheafHom (yoneda.map r)).app ⟨bb⟩).toFunctor.obj d ⟶
        ((ofPresheafHom (yoneda.map (pullback.fst q b))).app ⟨bb⟩).toFunctor.obj z)
      (ψ₂ : ((ofPresheafHom (yoneda.map (r ≫ q))).app ⟨bb⟩).toFunctor.obj d ⟶
        ((tW.app ⟨bb⟩).toFunctor.obj
          (((ofPresheafHom (yoneda.map (pullback.snd q b))).app ⟨bb⟩).toFunctor.obj z)).snd),
      ((p.app ⟨bb⟩).toFunctor.map (φ₁ ≫ eqToHom (htZ_fst bb z).symm) ≫
          ((tZ.app ⟨bb⟩).toFunctor.obj z).iso.hom =
        (θZ.hom.as.app ⟨bb⟩).toNatTrans.app d ≫
        (s.app ⟨bb⟩).toFunctor.map (φ₂ ≫ eqToHom (htZ_snd bb z).symm)) ↔
      ((p.app ⟨bb⟩).toFunctor.map φ₁ ≫
          ((tW.app ⟨bb⟩).toFunctor.obj
            (((ofPresheafHom (yoneda.map (pullback.snd q b))).app ⟨bb⟩).toFunctor.obj z)).iso.hom =
        (θ.hom.as.app ⟨bb⟩).toNatTrans.app d ≫ (t.app ⟨bb⟩).toFunctor.map ψ₂))
    (bb : Scheme.{u}ᵒᵖ) :
    (toZFunctor p t s q A₀ r θZ θ liftT hliftT_fst hliftT_snd hliftT_iso
      liftZ hliftZ_fst hliftZ_snd hliftZ_iso tW b hb tZ htZ_fst htZ_snd hcompat bb).IsEquivalence :=
  set_option backward.isDefEq.respectTransparency false in
  by
  have : (toZFunctor p t s q A₀ r θZ θ liftT hliftT_fst hliftT_snd hliftT_iso
      liftZ hliftZ_fst hliftZ_snd hliftZ_iso tW b hb tZ htZ_fst htZ_snd hcompat bb).Faithful :=
    ⟨fun _ => CategoricalPullback.hom_ext (ofPresheaf_hom_eq _ _) (ofPresheaf_hom_eq _ _)⟩
  have : (toZFunctor p t s q A₀ r θZ θ liftT hliftT_fst hliftT_snd hliftT_iso
      liftZ hliftZ_fst hliftZ_snd hliftZ_iso tW b hb tZ htZ_fst htZ_snd hcompat bb).Full :=
    { map_surjective := by
        intro x y ψ
        have hd : x.fst = y.fst :=
          (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj D) bb).injective
            (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj D) ψ.fst)
        have hp : pntOfObj q r liftT hliftT_snd tW b hb bb x =
            pntOfObj q r liftT hliftT_snd tW b hb bb y :=
          (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (pullback q b)) bb).injective
            (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj (pullback q b)) ψ.snd)
        have hw : x.snd = y.snd := by
          rw [← hs_pntOfObj q r liftT hliftT_snd tW b hb bb x,
            ← hs_pntOfObj q r liftT hliftT_snd tW b hb bb y, hp]
        refine ⟨⟨ψ.fst, eqToHom hw, ?_⟩,
          CategoricalPullback.hom_ext (ofPresheaf_hom_eq _ _) (ofPresheaf_hom_eq _ _)⟩
        apply CategoricalPullback.hom_ext
        · have hψw :
              ((liftZ.app ⟨bb⟩).toFunctor.map ψ.fst).fst ≫
                (toZObjIso p t s q A₀ r θZ θ liftT hliftT_fst hliftT_snd hliftT_iso
                  liftZ hliftZ_fst hliftZ_snd hliftZ_iso tW b hb tZ htZ_fst htZ_snd hcompat bb y).hom.fst =
              (toZObjIso p t s q A₀ r θZ θ liftT hliftT_fst hliftT_snd hliftT_iso
                liftZ hliftZ_fst hliftZ_snd hliftZ_iso tW b hb tZ htZ_fst htZ_snd hcompat bb x).hom.fst ≫
                ((tZ.app ⟨bb⟩).toFunctor.map ψ.snd).fst :=
            congrArg CategoricalPullback.Hom.fst ψ.w
          have hfstL := lift_map_fst_eq A₀ liftZ liftT bb (hliftZ_fst bb) (hliftT_fst bb) hd ψ.fst
          have hψsnd : ψ.snd = eqToHom hp := ofPresheaf_hom_eq _ _
          have hsndZ :
              ((tZ.app ⟨bb⟩).toFunctor.map ψ.snd).fst =
              eqToHom ((htZ_fst bb (pntOfObj q r liftT hliftT_snd tW b hb bb x)).trans
                (congrArg (fun w => ((tW.app ⟨bb⟩).toFunctor.obj w).fst)
                  (hs_pntOfObj q r liftT hliftT_snd tW b hb bb x))) ≫
              ((tW.app ⟨bb⟩).toFunctor.map (eqToHom hw)).fst ≫
              eqToHom ((congrArg (fun w => ((tW.app ⟨bb⟩).toFunctor.obj w).fst)
                  (hs_pntOfObj q r liftT hliftT_snd tW b hb bb y).symm).trans
                (htZ_fst bb (pntOfObj q r liftT hliftT_snd tW b hb bb y)).symm) := by
            rw [hψsnd, catPullback_map_eqToHom_fst (tZ.app ⟨bb⟩).toFunctor hp,
              catPullback_map_eqToHom_fst (tW.app ⟨bb⟩).toFunctor hw, eqToHom_trans, eqToHom_trans]
          rw [toZObjIso_hom_fst, toZObjIso_hom_fst, hsndZ] at hψw
          have hψw' := congrArg (fun m =>
            eqToHom (hliftT_fst bb x.fst) ≫ eqToHom (hliftZ_fst bb x.fst).symm ≫ m ≫
            eqToHom ((htZ_fst bb (pntOfObj q r liftT hliftT_snd tW b hb bb y)).trans
              (congrArg (fun w => ((tW.app ⟨bb⟩).toFunctor.obj w).fst)
                (hs_pntOfObj q r liftT hliftT_snd tW b hb bb y)))) hψw
          simp only [Category.assoc] at hψw'
          have hrc :
              eqToHom ((congrArg (fun w => ((tW.app ⟨bb⟩).toFunctor.obj w).fst)
                  (hs_pntOfObj q r liftT hliftT_snd tW b hb bb y).symm).trans
                (htZ_fst bb (pntOfObj q r liftT hliftT_snd tW b hb bb y)).symm) ≫
              eqToHom ((htZ_fst bb (pntOfObj q r liftT hliftT_snd tW b hb bb y)).trans
                (congrArg (fun w => ((tW.app ⟨bb⟩).toFunctor.obj w).fst)
                  (hs_pntOfObj q r liftT hliftT_snd tW b hb bb y))) = 𝟙 _ := by
            simp only [eqToHom_trans, eqToHom_refl]
          rw [hrc, Category.comp_id, Category.comp_id, eqToHom_cancel4, Stacks.Chow.eqToHom_comp_eqToHom_comp] at hψw'
          change ((liftT.app ⟨bb⟩).toFunctor.map ψ.fst).fst ≫ y.iso.hom.fst =
            x.iso.hom.fst ≫ ((tW.app ⟨bb⟩).toFunctor.map (eqToHom hw)).fst
          rw [hfstL]
          simpa only [Category.assoc] using hψw'
        · exact ofPresheaf_hom_eq _ _ }
  have : (toZFunctor p t s q A₀ r θZ θ liftT hliftT_fst hliftT_snd hliftT_iso
      liftZ hliftZ_fst hliftZ_snd hliftZ_iso tW b hb tZ htZ_fst htZ_snd hcompat bb).EssSurj :=
    toZFunctor_essSurj p t s q A₀ r θZ θ liftT hliftT_fst hliftT_snd hliftT_iso
      liftZ hliftZ_fst hliftZ_snd hliftZ_iso tW b hb tZ htZ_fst htZ_snd hcompat bb
  exact {}

private lemma toZFunctor_naturality
    {X S : StackInGroupoids.{u}} (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    {T Z D W : Scheme.{u}}
    (t : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T) ⟶ S.toSchPseudofunctor)
    (s : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Z) ⟶ S.toSchPseudofunctor)
    (q : Z ⟶ T)
    (A₀ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D) ⟶ X.toSchPseudofunctor) (r : D ⟶ Z)
    (θZ : A₀ ≫ p ≅ ofPresheafHom (yoneda.map r) ≫ s)
    (θ : A₀ ≫ p ≅ ofPresheafHom (yoneda.map (r ≫ q)) ≫ t)
    (liftT : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p t)
    (hliftT_fst : ∀ (bb : Scheme.{u}ᵒᵖ) (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      ((liftT.app ⟨bb⟩).toFunctor.obj d).fst = (A₀.app ⟨bb⟩).toFunctor.obj d)
    (hliftT_snd : ∀ (bb : Scheme.{u}ᵒᵖ) (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      ((liftT.app ⟨bb⟩).toFunctor.obj d).snd =
        ((ofPresheafHom (yoneda.map (r ≫ q))).app ⟨bb⟩).toFunctor.obj d)
    (hliftT_iso : ∀ (bb : Scheme.{u}ᵒᵖ) (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      ((liftT.app ⟨bb⟩).toFunctor.obj d).iso.hom =
        eqToHom (congrArg (p.app ⟨bb⟩).toFunctor.obj (hliftT_fst bb d)) ≫
        (θ.hom.as.app ⟨bb⟩).toNatTrans.app d ≫
        eqToHom (congrArg (t.app ⟨bb⟩).toFunctor.obj (hliftT_snd bb d)).symm)
    (liftZ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p s)
    (hliftZ_fst : ∀ (bb : Scheme.{u}ᵒᵖ) (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      ((liftZ.app ⟨bb⟩).toFunctor.obj d).fst = (A₀.app ⟨bb⟩).toFunctor.obj d)
    (hliftZ_snd : ∀ (bb : Scheme.{u}ᵒᵖ) (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      ((liftZ.app ⟨bb⟩).toFunctor.obj d).snd =
        ((ofPresheafHom (yoneda.map r)).app ⟨bb⟩).toFunctor.obj d)
    (hliftZ_iso : ∀ (bb : Scheme.{u}ᵒᵖ) (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      ((liftZ.app ⟨bb⟩).toFunctor.obj d).iso.hom =
        eqToHom (congrArg (p.app ⟨bb⟩).toFunctor.obj (hliftZ_fst bb d)) ≫
        (θZ.hom.as.app ⟨bb⟩).toNatTrans.app d ≫
        eqToHom (congrArg (s.app ⟨bb⟩).toFunctor.obj (hliftZ_snd bb d)).symm)
    (tW : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p t)
    (b : W ⟶ T)
    (hb : ofPresheafHom (yoneda.map b) ≅
      tW ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p t)
    (tZ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (pullback q b)) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p s)
    (htZ_fst : ∀ (bb : Scheme.{u}ᵒᵖ) (z : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (pullback q b))).obj ⟨bb⟩),
      ((tZ.app ⟨bb⟩).toFunctor.obj z).fst =
        ((tW.app ⟨bb⟩).toFunctor.obj
          (((ofPresheafHom (yoneda.map (pullback.snd q b))).app ⟨bb⟩).toFunctor.obj z)).fst)
    (htZ_snd : ∀ (bb : Scheme.{u}ᵒᵖ) (z : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (pullback q b))).obj ⟨bb⟩),
      ((tZ.app ⟨bb⟩).toFunctor.obj z).snd =
        ((ofPresheafHom (yoneda.map (pullback.fst q b))).app ⟨bb⟩).toFunctor.obj z)
    (hcompat : ∀ (bb : Scheme.{u}ᵒᵖ)
      (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩)
      (z : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (pullback q b))).obj ⟨bb⟩)
      (φ₁ : (A₀.app ⟨bb⟩).toFunctor.obj d ⟶
        ((tW.app ⟨bb⟩).toFunctor.obj
          (((ofPresheafHom (yoneda.map (pullback.snd q b))).app ⟨bb⟩).toFunctor.obj z)).fst)
      (φ₂ : ((ofPresheafHom (yoneda.map r)).app ⟨bb⟩).toFunctor.obj d ⟶
        ((ofPresheafHom (yoneda.map (pullback.fst q b))).app ⟨bb⟩).toFunctor.obj z)
      (ψ₂ : ((ofPresheafHom (yoneda.map (r ≫ q))).app ⟨bb⟩).toFunctor.obj d ⟶
        ((tW.app ⟨bb⟩).toFunctor.obj
          (((ofPresheafHom (yoneda.map (pullback.snd q b))).app ⟨bb⟩).toFunctor.obj z)).snd),
      ((p.app ⟨bb⟩).toFunctor.map (φ₁ ≫ eqToHom (htZ_fst bb z).symm) ≫
          ((tZ.app ⟨bb⟩).toFunctor.obj z).iso.hom =
        (θZ.hom.as.app ⟨bb⟩).toNatTrans.app d ≫
        (s.app ⟨bb⟩).toFunctor.map (φ₂ ≫ eqToHom (htZ_snd bb z).symm)) ↔
      ((p.app ⟨bb⟩).toFunctor.map φ₁ ≫
          ((tW.app ⟨bb⟩).toFunctor.obj
            (((ofPresheafHom (yoneda.map (pullback.snd q b))).app ⟨bb⟩).toFunctor.obj z)).iso.hom =
        (θ.hom.as.app ⟨bb⟩).toNatTrans.app d ≫ (t.app ⟨bb⟩).toFunctor.map ψ₂))
    {bb bb' : Scheme.{u}ᵒᵖ} (u : bb ⟶ bb')
    (hliftT_nat : ∀ (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      ((liftT.naturality u.toLoc).hom.toNatTrans.app d).fst =
        eqToHom (hliftT_fst bb' (((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).map u.toLoc).toFunctor.obj d)) ≫
        (A₀.naturality u.toLoc).hom.toNatTrans.app d ≫
        eqToHom (congrArg (X.toSchPseudofunctor.map u.toLoc).toFunctor.obj (hliftT_fst bb d)).symm)
    (hliftZ_nat : ∀ (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      ((liftZ.naturality u.toLoc).hom.toNatTrans.app d).fst =
        eqToHom (hliftZ_fst bb' (((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).map u.toLoc).toFunctor.obj d)) ≫
        (A₀.naturality u.toLoc).hom.toNatTrans.app d ≫
        eqToHom (congrArg (X.toSchPseudofunctor.map u.toLoc).toFunctor.obj (hliftZ_fst bb d)).symm)
    (htZ_nat : ∀ (z : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (pullback q b))).obj ⟨bb⟩)
      (w : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W)).obj ⟨bb⟩)
      (hw : ((ofPresheafHom (yoneda.map (pullback.snd q b))).app ⟨bb⟩).toFunctor.obj z = w)
      (z' : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (pullback q b))).obj ⟨bb'⟩)
      (hz' : z' = ((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (pullback q b))).map u.toLoc).toFunctor.obj z)
      (hw' : ((ofPresheafHom (yoneda.map (pullback.snd q b))).app ⟨bb'⟩).toFunctor.obj z' =
        ((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W)).map u.toLoc).toFunctor.obj w),
      (X.toSchPseudofunctor.map u.toLoc).toFunctor.map
          (eqToHom ((congrArg (fun w₀ => ((tW.app ⟨bb⟩).toFunctor.obj w₀).fst) hw.symm).trans
            (htZ_fst bb z).symm)) ≫
        ((tZ.naturality u.toLoc).inv.toNatTrans.app z).fst =
      ((tW.naturality u.toLoc).inv.toNatTrans.app w).fst ≫
        eqToHom ((congrArg (fun w₀ => ((tW.app ⟨bb'⟩).toFunctor.obj w₀).fst) hw'.symm).trans
          (htZ_fst bb' z').symm) ≫
        (((tZ.app ⟨bb'⟩).toFunctor.map (eqToHom hz')).fst)) :
    Nonempty (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} liftT tW u ⋙
        toZFunctor p t s q A₀ r θZ θ liftT hliftT_fst hliftT_snd hliftT_iso
          liftZ hliftZ_fst hliftZ_snd hliftZ_iso tW b hb tZ htZ_fst htZ_snd hcompat bb' ≅
      toZFunctor p t s q A₀ r θZ θ liftT hliftT_fst hliftT_snd hliftT_iso
        liftZ hliftZ_fst hliftZ_snd hliftZ_iso tW b hb tZ htZ_fst htZ_snd hcompat bb ⋙
        TauCeti.Stack.twoFiberProduct.map.{u + 1, u} liftZ tZ u) :=
  set_option backward.isDefEq.respectTransparency false in
  by
  refine ⟨mkCatPullbackNatIso _ _ ofPresheaf_hom_eq ofPresheaf_hom_eq (fun x => ?_)⟩
  let x' := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} liftT tW u).obj x
  have hp : pntOfObj q r liftT hliftT_snd tW b hb bb' x' =
      ((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (pullback q b))).map u.toLoc).toFunctor.obj
        (pntOfObj q r liftT hliftT_snd tW b hb bb x) := by
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (pullback q b)) bb').injective
    rw [Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj (P := yoneda.obj (pullback q b)) u.toLoc]
    apply pullback.hom_ext
    · change (pullback.lift _ _ _) ≫ pullback.fst q b =
        (u.unop ≫ pullback.lift _ _ _) ≫ pullback.fst q b
      rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, ← Category.assoc]
      have hfst : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj D) bb' x'.fst =
          u.unop ≫ Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj D) bb x.fst :=
        Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj (P := yoneda.obj D) u.toLoc x.fst
      rw [hfst]
    · change (pullback.lift _ _ _) ≫ pullback.snd q b =
        (u.unop ≫ pullback.lift _ _ _) ≫ pullback.snd q b
      rw [pullback.lift_snd, Category.assoc, pullback.lift_snd]
      exact Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj (P := yoneda.obj W) u.toLoc x.snd
  refine CategoricalPullback.mkIso (Iso.refl _) (eqToIso hp) ?_
  apply CategoricalPullback.hom_ext
  · have hRHS_iso : (x'.iso.hom).fst =
        ((liftT.naturality u.toLoc).hom.toNatTrans.app x.fst).fst ≫
        (X.toSchPseudofunctor.map u.toLoc).toFunctor.map x.iso.hom.fst ≫
        ((tW.naturality u.toLoc).inv.toNatTrans.app x.snd).fst := by
      have h := congrArg CategoricalPullback.Hom.fst
        (TauCeti.Stack.twoFiberProduct.mapIso_hom.{u + 1, u} liftT tW u x)
      change x'.iso.hom.fst =
        ((liftT.naturality u.toLoc).hom.toNatTrans.app x.fst).fst ≫
        (((TauCeti.Stack.twoFiberProduct.{u + 1, u} p t).map u.toLoc).toFunctor.map x.iso.hom).fst ≫
        ((tW.naturality u.toLoc).inv.toNatTrans.app x.snd).fst at h
      rw [TauCeti.Stack.twoFiberProduct.map_map_fst'] at h
      exact h
    have hLHS_iso : (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} liftZ tZ u).obj
        ((toZFunctor p t s q A₀ r θZ θ liftT hliftT_fst hliftT_snd hliftT_iso
          liftZ hliftZ_fst hliftZ_snd hliftZ_iso tW b hb tZ htZ_fst htZ_snd hcompat bb).obj x)).iso.hom).fst =
        ((liftZ.naturality u.toLoc).hom.toNatTrans.app x.fst).fst ≫
        (X.toSchPseudofunctor.map u.toLoc).toFunctor.map
          (toZObjIso p t s q A₀ r θZ θ liftT hliftT_fst hliftT_snd hliftT_iso
            liftZ hliftZ_fst hliftZ_snd hliftZ_iso tW b hb tZ htZ_fst htZ_snd hcompat bb x).hom.fst ≫
        ((tZ.naturality u.toLoc).inv.toNatTrans.app
          (pntOfObj q r liftT hliftT_snd tW b hb bb x)).fst := by
      have h := congrArg CategoricalPullback.Hom.fst
        (TauCeti.Stack.twoFiberProduct.mapIso_hom.{u + 1, u} liftZ tZ u
          ((toZFunctor p t s q A₀ r θZ θ liftT hliftT_fst hliftT_snd hliftT_iso
            liftZ hliftZ_fst hliftZ_snd hliftZ_iso tW b hb tZ htZ_fst htZ_snd hcompat bb).obj x))
      change (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} liftZ tZ u).obj
          ((toZFunctor p t s q A₀ r θZ θ liftT hliftT_fst hliftT_snd hliftT_iso
            liftZ hliftZ_fst hliftZ_snd hliftZ_iso tW b hb tZ htZ_fst htZ_snd hcompat bb).obj x)).iso.hom).fst =
        ((liftZ.naturality u.toLoc).hom.toNatTrans.app x.fst).fst ≫
        (((TauCeti.Stack.twoFiberProduct.{u + 1, u} p s).map u.toLoc).toFunctor.map
          (toZObjIso p t s q A₀ r θZ θ liftT hliftT_fst hliftT_snd hliftT_iso
            liftZ hliftZ_fst hliftZ_snd hliftZ_iso tW b hb tZ htZ_fst htZ_snd hcompat bb x).hom).fst ≫
        ((tZ.naturality u.toLoc).inv.toNatTrans.app
          (pntOfObj q r liftT hliftT_snd tW b hb bb x)).fst at h
      rw [TauCeti.Stack.twoFiberProduct.map_map_fst'] at h
      exact h
    change ((liftZ.app ⟨bb'⟩).toFunctor.map (𝟙 _)).fst ≫
        (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} liftZ tZ u).obj
          ((toZFunctor p t s q A₀ r θZ θ liftT hliftT_fst hliftT_snd hliftT_iso
            liftZ hliftZ_fst hliftZ_snd hliftZ_iso tW b hb tZ htZ_fst htZ_snd hcompat bb).obj x)).iso.hom).fst =
      (toZObjIso p t s q A₀ r θZ θ liftT hliftT_fst hliftT_snd hliftT_iso
        liftZ hliftZ_fst hliftZ_snd hliftZ_iso tW b hb tZ htZ_fst htZ_snd hcompat bb' x').hom.fst ≫
        (((tZ.app ⟨bb'⟩).toFunctor.map (eqToHom hp)).fst)
    rw [CategoryTheory.Functor.map_id, TauCeti.Stack.twoFiberProduct.id_fst', Category.id_comp,
      hLHS_iso, toZObjIso_hom_fst, toZObjIso_hom_fst, hRHS_iso, hliftZ_nat x.fst, hliftT_nat x.fst]
    simp only [CategoryTheory.Functor.map_comp, Category.assoc]
    rw [eqToHom_map (X.toSchPseudofunctor.map u.toLoc).toFunctor (hliftZ_fst bb x.fst),
      eqToHom_map (X.toSchPseudofunctor.map u.toLoc).toFunctor (hliftT_fst bb x.fst).symm]
    rw [Stacks.Chow.eqToHom_comp_eqToHom_comp, Stacks.Chow.eqToHom_comp_eqToHom_comp]
    refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)))
    exact htZ_nat (pntOfObj q r liftT hliftT_snd tW b hb bb x) x.snd
      (hs_pntOfObj q r liftT hliftT_snd tW b hb bb x)
      (pntOfObj q r liftT hliftT_snd tW b hb bb' x') hp
      (hs_pntOfObj q r liftT hliftT_snd tW b hb bb' x')
  · exact ofPresheaf_hom_eq _ _

private lemma mkComparisonSpaceRep
    {X S : StackInGroupoids.{u}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {T Z D W : Scheme.{u}}
    {t : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T) ⟶ S.toSchPseudofunctor}
    {s : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Z) ⟶ S.toSchPseudofunctor}
    (q : Z ⟶ T) (r : D ⟶ Z)
    (liftT : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p t)
    (hliftT_snd : ∀ (bb : Scheme.{u}ᵒᵖ) (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      ((liftT.app ⟨bb⟩).toFunctor.obj d).snd =
        ((ofPresheafHom (yoneda.map (r ≫ q))).app ⟨bb⟩).toFunctor.obj d)
    (liftZ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p s)
    (tW : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p t)
    (b : W ⟶ T)
    (hb : ofPresheafHom (yoneda.map b) ≅
      tW ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p t)
    (tZ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (pullback q b)) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p s)
    (R : SpaceRep liftT tW)
    (F : ∀ bb : Scheme.{u}ᵒᵖ,
      CategoricalPullback (liftT.app ⟨bb⟩).toFunctor (tW.app ⟨bb⟩).toFunctor ⥤
        CategoricalPullback (liftZ.app ⟨bb⟩).toFunctor (tZ.app ⟨bb⟩).toFunctor)
    (hF_snd : ∀ (bb : Scheme.{u}ᵒᵖ)
      (x : CategoricalPullback (liftT.app ⟨bb⟩).toFunctor (tW.app ⟨bb⟩).toFunctor),
      ((F bb).obj x).snd = pntOfObj q r liftT hliftT_snd tW b hb bb x)
    (hEquiv : ∀ bb : Scheme.{u}ᵒᵖ, (F bb).IsEquivalence)
    (hNat : ∀ {bb bb' : Scheme.{u}ᵒᵖ} (u : bb ⟶ bb'),
      Nonempty (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} liftT tW u ⋙ F bb' ≅
        F bb ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} liftZ tZ u)) :
    ∃ (RZ : SpaceRep liftZ tZ) (i : RZ.space ≅ R.space),
      i.hom ≫ R.toBase = RZ.toBase ≫ yoneda.map (pullback.snd q b) :=
  set_option backward.isDefEq.respectTransparency false in
  by
    let RZ : SpaceRep liftZ tZ :=
      { space := R.space
        isAlgebraicSpace := R.isAlgebraicSpace
        equiv := fun bb => R.equiv bb ⋙ F bb
        isEquivalence := fun bb => by
          have := R.isEquivalence bb
          have := hEquiv bb
          infer_instance
        naturality := fun u =>
          Functor.isoWhiskerRight (R.naturality u) (F _) ≪≫ Functor.associator _ _ _ ≪≫
            Functor.isoWhiskerLeft (R.equiv _) (Classical.choice (hNat u)) ≪≫
            (Functor.associator _ _ _).symm }
    refine ⟨RZ, Iso.refl _, ?_⟩
    rw [Iso.refl_hom, Category.id_comp]
    ext bb x
    change R.toBase.app bb x = (RZ.toBase.app bb x) ≫ pullback.snd q b
    rw [SpaceRep.toBase_app R, SpaceRep.toBase_app RZ, SpaceRep.objOf_eq R, SpaceRep.objOf_eq RZ]
    change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj W) bb ((R.equiv bb).obj ⟨⟨x⟩⟩).snd =
      Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (pullback q b)) bb
        ((F bb).obj ((R.equiv bb).obj ⟨⟨x⟩⟩)).snd ≫ pullback.snd q b
    rw [hF_snd bb ((R.equiv bb).obj ⟨⟨x⟩⟩)]
    change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj W) bb ((R.equiv bb).obj ⟨⟨x⟩⟩).snd =
      (pullback.lift _ (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj W) bb
        ((R.equiv bb).obj ⟨⟨x⟩⟩).snd) _) ≫ pullback.snd q b
    exact (pullback.lift_snd _ _ _).symm

/-- A chart over a scheme mapping to the base refines each test scheme by an ordinary
scheme pullback while preserving the representing space of the test fibre. -/
@[blueprint "chart_fibre_change_of_base_space_comparison"]
theorem chart_fibre_change_of_base_space_comparison
    {X S : StackInGroupoids.{u}} (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    {T Z D W : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (s : (schemeStack Z).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (q : Z ⟶ T) (η : s ≅ ofPresheafHom (yoneda.map q) ≫ t)
    (A₀ : (schemeStack D).toSchPseudofunctor ⟶ X.toSchPseudofunctor) (r : D ⟶ Z)
    (θZ : A₀ ≫ p ≅ ofPresheafHom (yoneda.map r) ≫ s)
    (B₀ : (schemeStack D).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor)
    (hB₀ : B₀ = ofPresheafHom (yoneda.map (r ≫ q)))
    (hRq : ofPresheafHom (yoneda.map r) ≫ ofPresheafHom (yoneda.map q) ≅
      ofPresheafHom (yoneda.map (r ≫ q)))
    (θ : A₀ ≫ p ≅ B₀ ≫ t)
    (hθ : θ = (by
      let ofR : (schemeStack D).toSchPseudofunctor ⟶
          (schemeStack Z).toSchPseudofunctor := ofPresheafHom (yoneda.map r)
      let ofQ : (schemeStack Z).toSchPseudofunctor ⟶
          (schemeStack T).toSchPseudofunctor := ofPresheafHom (yoneda.map q)
      calc A₀ ≫ p
          ≅ ofR ≫ s := θZ
        _ ≅ ofR ≫ (ofQ ≫ t) := whiskerLeftIso ofR η
        _ ≅ (ofR ≫ ofQ) ≫ t := (α_ ofR ofQ t).symm
        _ ≅ ofPresheafHom (yoneda.map (r ≫ q)) ≫ t := whiskerRightIso hRq t
        _ ≅ B₀ ≫ t := (eqToIso (congrArg (· ≫ t) hB₀)).symm))
    (tW : (schemeStack W).toSchPseudofunctor ⟶ (twoFibreProductStack p t).toSchPseudofunctor)
    (b : W ⟶ T)
    (hb : ofPresheafHom (yoneda.map b) ≅
      tW ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p t)
    (R : SpaceRep (twoFibreProductLift p t A₀ B₀ θ) tW) :
    ∃ (tZ : (schemeStack (pullback q b)).toSchPseudofunctor ⟶
      (twoFibreProductStack p s).toSchPseudofunctor)
      (RZ : SpaceRep (twoFibreProductLift p s A₀ (ofPresheafHom (yoneda.map r)) θZ) tZ)
      (i : RZ.space ≅ R.space),
      i.hom ≫ R.toBase = RZ.toBase ≫ yoneda.map (pullback.snd q b) := by
  subst hB₀
  have hθcomp : ∀ (bb : Scheme.{u}ᵒᵖ) (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      (θ.hom.as.app ⟨bb⟩).toNatTrans.app d =
        (θZ.hom.as.app ⟨bb⟩).toNatTrans.app d ≫
        (η.hom.as.app ⟨bb⟩).toNatTrans.app
          (((ofPresheafHom (yoneda.map r)).app ⟨bb⟩).toFunctor.obj d) ≫
        (t.app ⟨bb⟩).toFunctor.map ((hRq.hom.as.app ⟨bb⟩).toNatTrans.app d) := by
    intro bb d
    have h1 := congrArg (fun ξ => (ξ.hom.as.app ⟨bb⟩).toNatTrans.app d) hθ
    rw [h1]
    set_option backward.isDefEq.respectTransparency false in
    simp only [Trans.trans, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
        Bicategory.whiskerRightIso_hom, Pseudofunctor.StrongTrans.homCategory_comp_as_app,
        Pseudofunctor.StrongTrans.whiskerLeft_as_app,
        Pseudofunctor.StrongTrans.whiskerRight_as_app,
        Pseudofunctor.StrongTrans.associator_inv_as_app,
        Cat.Hom.toNatTrans_comp, NatTrans.comp_app, Cat.whiskerLeft_app,
        Cat.whiskerRight_app, Cat.associator_inv_app,
        Category.assoc, eqToIso, eqToHom_refl, Category.comp_id]
    erw [Category.id_comp]
  let liftT := twoFibreProductLift.{u, u + 1} p t A₀ (ofPresheafHom (yoneda.map (r ≫ q))) θ
  let liftZ := twoFibreProductLift.{u, u + 1} p s A₀ (ofPresheafHom (yoneda.map r)) θZ
  let tZ : (schemeStack (pullback q b)).toSchPseudofunctor ⟶
      (twoFibreProductStack p s).toSchPseudofunctor :=
    tZMap p t s q η tW b hb
  have hliftT_fst : ∀ (bb : Scheme.{u}ᵒᵖ) (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      ((liftT.app ⟨bb⟩).toFunctor.obj d).fst = (A₀.app ⟨bb⟩).toFunctor.obj d :=
    fun bb d => twoFibreProductLift_app_obj_fst.{u, u + 1} p t A₀ (ofPresheafHom (yoneda.map (r ≫ q))) θ ⟨bb⟩ d
  have hliftT_snd : ∀ (bb : Scheme.{u}ᵒᵖ) (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      ((liftT.app ⟨bb⟩).toFunctor.obj d).snd =
        ((ofPresheafHom (yoneda.map (r ≫ q))).app ⟨bb⟩).toFunctor.obj d :=
    fun bb d => twoFibreProductLift_app_obj_snd.{u, u + 1} p t A₀ (ofPresheafHom (yoneda.map (r ≫ q))) θ ⟨bb⟩ d
  have hliftT_iso : ∀ (bb : Scheme.{u}ᵒᵖ) (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      ((liftT.app ⟨bb⟩).toFunctor.obj d).iso.hom =
        eqToHom (congrArg (p.app ⟨bb⟩).toFunctor.obj (hliftT_fst bb d)) ≫
        (θ.hom.as.app ⟨bb⟩).toNatTrans.app d ≫
        eqToHom (congrArg (t.app ⟨bb⟩).toFunctor.obj (hliftT_snd bb d)).symm :=
    fun bb d => twoFibreProductLift_app_obj_iso_hom.{u, u + 1} p t A₀ (ofPresheafHom (yoneda.map (r ≫ q))) θ ⟨bb⟩ d
  have hliftZ_fst : ∀ (bb : Scheme.{u}ᵒᵖ) (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      ((liftZ.app ⟨bb⟩).toFunctor.obj d).fst = (A₀.app ⟨bb⟩).toFunctor.obj d :=
    fun bb d => twoFibreProductLift_app_obj_fst.{u, u + 1} p s A₀ (ofPresheafHom (yoneda.map r)) θZ ⟨bb⟩ d
  have hliftZ_snd : ∀ (bb : Scheme.{u}ᵒᵖ) (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      ((liftZ.app ⟨bb⟩).toFunctor.obj d).snd =
        ((ofPresheafHom (yoneda.map r)).app ⟨bb⟩).toFunctor.obj d :=
    fun bb d => twoFibreProductLift_app_obj_snd.{u, u + 1} p s A₀ (ofPresheafHom (yoneda.map r)) θZ ⟨bb⟩ d
  have hliftZ_iso : ∀ (bb : Scheme.{u}ᵒᵖ) (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩),
      ((liftZ.app ⟨bb⟩).toFunctor.obj d).iso.hom =
        eqToHom (congrArg (p.app ⟨bb⟩).toFunctor.obj (hliftZ_fst bb d)) ≫
        (θZ.hom.as.app ⟨bb⟩).toNatTrans.app d ≫
        eqToHom (congrArg (s.app ⟨bb⟩).toFunctor.obj (hliftZ_snd bb d)).symm :=
    fun bb d => twoFibreProductLift_app_obj_iso_hom.{u, u + 1} p s A₀ (ofPresheafHom (yoneda.map r)) θZ ⟨bb⟩ d
  have htZ_fst := tZMap_app_obj_fst p t s q η tW b hb
  have htZ_snd := tZMap_app_obj_snd p t s q η tW b hb
  have hcompat : ∀ (bb : Scheme.{u}ᵒᵖ)
      (d : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj ⟨bb⟩)
      (z : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (pullback q b))).obj ⟨bb⟩)
      (φ₁ : (A₀.app ⟨bb⟩).toFunctor.obj d ⟶
        ((tW.app ⟨bb⟩).toFunctor.obj
          (((ofPresheafHom (yoneda.map (pullback.snd q b))).app ⟨bb⟩).toFunctor.obj z)).fst)
      (φ₂ : ((ofPresheafHom (yoneda.map r)).app ⟨bb⟩).toFunctor.obj d ⟶
        ((ofPresheafHom (yoneda.map (pullback.fst q b))).app ⟨bb⟩).toFunctor.obj z)
      (ψ₂ : ((ofPresheafHom (yoneda.map (r ≫ q))).app ⟨bb⟩).toFunctor.obj d ⟶
        ((tW.app ⟨bb⟩).toFunctor.obj
          (((ofPresheafHom (yoneda.map (pullback.snd q b))).app ⟨bb⟩).toFunctor.obj z)).snd),
      ((p.app ⟨bb⟩).toFunctor.map (φ₁ ≫ eqToHom (htZ_fst bb z).symm) ≫
          ((tZ.app ⟨bb⟩).toFunctor.obj z).iso.hom =
        (θZ.hom.as.app ⟨bb⟩).toNatTrans.app d ≫
        (s.app ⟨bb⟩).toFunctor.map (φ₂ ≫ eqToHom (htZ_snd bb z).symm)) ↔
      ((p.app ⟨bb⟩).toFunctor.map φ₁ ≫
          ((tW.app ⟨bb⟩).toFunctor.obj
            (((ofPresheafHom (yoneda.map (pullback.snd q b))).app ⟨bb⟩).toFunctor.obj z)).iso.hom =
        (θ.hom.as.app ⟨bb⟩).toNatTrans.app d ≫ (t.app ⟨bb⟩).toFunctor.map ψ₂) :=
    set_option backward.isDefEq.respectTransparency false in
    by
      intro bb d z φ₁ φ₂ ψ₂
      change (p.app ⟨bb⟩).toFunctor.map (φ₁ ≫ 𝟙 _) ≫
          (((tZMap p t s q η tW b hb).app ⟨bb⟩).toFunctor.obj z).iso.hom =
        (θZ.hom.as.app ⟨bb⟩).toNatTrans.app d ≫ (s.app ⟨bb⟩).toFunctor.map (φ₂ ≫ 𝟙 _) ↔ _
      rw [Category.comp_id, Category.comp_id]
      exact compat_iff p t s q η A₀ r θZ hRq θ hθcomp tW b hb bb d z φ₁ φ₂ ψ₂
  exact ⟨tZ, mkComparisonSpaceRep q r liftT hliftT_snd liftZ tW b hb tZ R
    (toZFunctor p t s q A₀ r θZ θ liftT hliftT_fst hliftT_snd hliftT_iso
      liftZ hliftZ_fst hliftZ_snd hliftZ_iso tW b hb tZ htZ_fst htZ_snd hcompat)
    (fun _ _ => rfl)
    (toZFunctor_isEquivalence p t s q A₀ r θZ θ liftT hliftT_fst hliftT_snd hliftT_iso
      liftZ hliftZ_fst hliftZ_snd hliftZ_iso tW b hb tZ htZ_fst htZ_snd hcompat)
    (fun u => toZFunctor_naturality p t s q A₀ r θZ θ liftT hliftT_fst hliftT_snd hliftT_iso
      liftZ hliftZ_fst hliftZ_snd hliftZ_iso tW b hb tZ htZ_fst htZ_snd hcompat u
      (fun d =>
        set_option backward.isDefEq.respectTransparency false in
        by
          change ((liftT.naturality u.toLoc).hom.toNatTrans.app d).fst =
            𝟙 _ ≫ (A₀.naturality u.toLoc).hom.toNatTrans.app d ≫ 𝟙 _
          rw [Category.id_comp, Category.comp_id]
          exact TauCeti.Stack.twoFiberProduct.liftNaturality_hom_app_fst.{u + 1, u} p t A₀
            (ofPresheafHom (yoneda.map (r ≫ q))) θ u.toLoc d)
      (fun d =>
        set_option backward.isDefEq.respectTransparency false in
        by
          change ((liftZ.naturality u.toLoc).hom.toNatTrans.app d).fst =
            𝟙 _ ≫ (A₀.naturality u.toLoc).hom.toNatTrans.app d ≫ 𝟙 _
          rw [Category.id_comp, Category.comp_id]
          exact TauCeti.Stack.twoFiberProduct.liftNaturality_hom_app_fst.{u + 1, u} p s A₀
            (ofPresheafHom (yoneda.map r)) θZ u.toLoc d)
      (fun z w hw z' hz' hw' => tZMap_naturality_inv_fst p t s q η tW b hb u z w hw z' hz' hw'))⟩

end HodgeAtoms.Stack
