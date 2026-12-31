module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.diagonal_and_marked_atlas.prestable_marked_isom_lfp
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullObj_g
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.g_eq_of_hom
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import TauCeti.CategoryTheory.Sites.Descent.Yoneda
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack
import HodgeAtoms.Nodes.Stack.transport
import StacksFrontier.AlgebraicGeometry.Descent.QuasiCoherent.SpecSingletonCocycle

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] CategoryTheory.uliftCategory

namespace HodgeAtoms.Stack

universe u

private theorem prestable_mapComp_eq (S : Scheme.{u})
    (P : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    {A B' C' : Over S} (f : B' ⟶ A) (g : C' ⟶ B') (fg : C' ⟶ A)
    (hfg : g ≫ f = fg) :
    ((Over.forget S).op.toPseudofunctor.comp P).mapComp' f.op.toLoc g.op.toLoc fg.op.toLoc
      (by change (g ≫ f).op.toLoc = fg.op.toLoc; rw [hfg]) =
    P.mapComp' f.left.op.toLoc g.left.op.toLoc fg.left.op.toLoc
      (by change (g.left ≫ f.left).op.toLoc = fg.left.op.toLoc; rw [← Over.comp_left, hfg]) := by
  subst hfg
  apply Iso.ext
  change P.map₂ _ ≫ P.map₂ _ ≫ (P.mapComp _ _).hom = P.map₂ _ ≫ (P.mapComp _ _).hom
  rw [← P.map₂_comp_assoc]
  congr 2

private def prestable_transport_spaceRep {X : StackInGroupoids.{u}}
    {M₀ T₀ : Scheme.{u}}
    {a' q : (schemeStack M₀).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {t : StackInGroupoids.Hom (schemeStack T₀) X}
    (ea : a' ≅ q) (R' : SpaceRep a' t) : SpaceRep q t :=
  spaceRep_transport (k := 𝟙 (X.toSchPseudofunctor))
    ((Pseudofunctor.StrongTrans.rightUnitor a') ≪≫ ea)
    (Pseudofunctor.StrongTrans.rightUnitor t)
    (fun b =>
      (Cat.Hom.id_toFunctor (C := X.toSchPseudofunctor.obj ⟨b⟩)).symm ▸
        Functor.FullyFaithful.id _)
    R'

private theorem prestable_transport_spaceRep_toBase {X : StackInGroupoids.{u}}
    {M₀ T₀ : Scheme.{u}}
    {a' q : (schemeStack M₀).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {t : StackInGroupoids.Hom (schemeStack T₀) X}
    (ea : a' ≅ q) (R' : SpaceRep a' t) :
    (prestable_transport_spaceRep ea R').toBase = R'.toBase := by
  ext W s
  exact (SpaceRep.toBase_app (prestable_transport_spaceRep ea R') W s).trans
    (SpaceRep.toBase_app R' W s).symm

section AbstractCore

variable {S : Scheme.{u}} (P : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
variable {M₀ T₀ : Scheme.{u}} (g₁ : M₀ ⟶ S) (g₂ : T₀ ⟶ S)
variable (x₁ : P.obj ⟨op M₀⟩) (x₂ : P.obj ⟨op T₀⟩)
variable {X : SchemePresheaf.{u}} (p : X ⟶ yoneda.obj (Limits.pullback g₁ g₂))

private abbrev coreXP : P.obj ⟨op (Limits.pullback g₁ g₂)⟩ :=
  (P.map (Limits.pullback.fst g₁ g₂).op.toLoc).toFunctor.obj x₁
private abbrev coreYP : P.obj ⟨op (Limits.pullback g₁ g₂)⟩ :=
  (P.map (Limits.pullback.snd g₁ g₂).op.toLoc).toFunctor.obj x₂

private abbrev CoreIso :=
  (((Over.forget (Limits.pullback g₁ g₂)).toCostructuredArrow yoneda
      (yoneda.obj (Limits.pullback g₁ g₂))
      (fun V => yoneda.map V.hom) (fun g => by
        rw [← yoneda.map_comp]
        exact congrArg (fun h => yoneda.map h) (Over.w g))).op ⋙
    (overEquivPresheafCostructuredArrow (yoneda.obj (Limits.pullback g₁ g₂))).functor.obj (Over.mk p)) ≅
    P.presheafHom (coreXP P g₁ g₂ x₁) (coreYP P g₁ g₂ x₂)

private def coreToOverP {W : Scheme.{u}} (f : X.obj (op W)) :
    OverPresheafAux.OverArrows p (yoneda.map (p.app (op W) f)) :=
  ⟨f, ⟨(yonedaEquiv_yoneda_map (p.app (op W) f)).symm⟩⟩

private theorem coreHwOf {W : Scheme.{u}} (f : X.obj (op W)) :
    (p.app (op W) f ≫ Limits.pullback.snd g₁ g₂) ≫ g₂ =
      (p.app (op W) f ≫ Limits.pullback.fst g₁ g₂) ≫ g₁ := by
  rw [Category.assoc, Category.assoc, pullback.condition]

private def prestable_sliceToDelta
    (eIso : CoreIso P g₁ g₂ x₁ x₂ p) {W : Scheme.{u}} (f : X.obj (op W)) :
    (P.map (p.app (op W) f ≫ Limits.pullback.fst g₁ g₂).op.toLoc).toFunctor.obj x₁ ⟶
    (P.map (p.app (op W) f ≫ Limits.pullback.snd g₁ g₂).op.toLoc).toFunctor.obj x₂ :=
  let w : W ⟶ Limits.pullback g₁ g₂ := p.app (op W) f
  let γ := eIso.hom.app (op (Over.mk w)) (coreToOverP g₁ g₂ p f)
  let c₁ := (P.mapComp' (Limits.pullback.fst g₁ g₂).op.toLoc w.op.toLoc
    (w ≫ Limits.pullback.fst g₁ g₂).op.toLoc rfl).hom.toNatTrans.app x₁
  let c₂ := (P.mapComp' (Limits.pullback.snd g₁ g₂).op.toLoc w.op.toLoc
    (w ≫ Limits.pullback.snd g₁ g₂).op.toLoc rfl).inv.toNatTrans.app x₂
  c₁ ≫ γ ≫ c₂

private theorem prestable_sliceToDelta_pull
    (eIso : CoreIso P g₁ g₂ x₁ x₂ p) {W W' : Scheme.{u}} (f : X.obj (op W)) (h : W' ⟶ W) :
    let p₁ := Limits.pullback.fst g₁ g₂
    let p₂ := Limits.pullback.snd g₁ g₂
    let w := p.app (op W) f
    let f' := X.map h.op f
    let w' := p.app (op W') f'
    have hhw : h ≫ w = w' := (ConcreteCategory.congr_hom (p.naturality h.op) f).symm
    have hhu : h ≫ (w ≫ p₁) = w' ≫ p₁ := by rw [← Category.assoc, hhw]
    have hhv : h ≫ (w ≫ p₂) = w' ≫ p₂ := by rw [← Category.assoc, hhw]
    prestable_sliceToDelta P g₁ g₂ x₁ x₂ p eIso f' =
      Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := P)
        (prestable_sliceToDelta P g₁ g₂ x₁ x₂ p eIso f) h (w' ≫ p₁) (w' ≫ p₂) hhu hhv := by
  intro p₁ p₂ w f' w' hhw hhu hhv
  let h_Z : Over.mk w' ⟶ Over.mk w := Over.homMk h hhw
  have hwt : w.op.toLoc ≫ h.op.toLoc = w'.op.toLoc := by
    change (h ≫ w).op.toLoc = w'.op.toLoc; rw [hhw]
  have hut : (w ≫ p₁).op.toLoc ≫ h.op.toLoc = (w' ≫ p₁).op.toLoc := by
    change (h ≫ (w ≫ p₁)).op.toLoc = (w' ≫ p₁).op.toLoc; rw [hhu]
  have hvt : (w ≫ p₂).op.toLoc ≫ h.op.toLoc = (w' ≫ p₂).op.toLoc := by
    change (h ≫ (w ≫ p₂)).op.toLoc = (w' ≫ p₂).op.toLoc; rw [hhv]
  have hγ_pull :
      eIso.hom.app (op (Over.mk w')) (coreToOverP g₁ g₂ p f') =
      (P.mapComp' w.op.toLoc h.op.toLoc w'.op.toLoc hwt).hom.toNatTrans.app
          (coreXP P g₁ g₂ x₁) ≫
        (P.map h.op.toLoc).toFunctor.map
          (eIso.hom.app (op (Over.mk w)) (coreToOverP g₁ g₂ p f)) ≫
        (P.mapComp' w.op.toLoc h.op.toLoc w'.op.toLoc hwt).inv.toNatTrans.app
          (coreYP P g₁ g₂ x₂) := by
    have hnat_e := ConcreteCategory.congr_hom (eIso.hom.naturality h_Z.op) (coreToOverP g₁ g₂ p f)
    have htoOverP :
        ((((Over.forget (Limits.pullback g₁ g₂)).toCostructuredArrow yoneda
            (yoneda.obj (Limits.pullback g₁ g₂))
            (fun V => yoneda.map V.hom) (fun g => by
              rw [← yoneda.map_comp]
              exact congrArg (fun h => yoneda.map h) (Over.w g))).op ⋙
          (overEquivPresheafCostructuredArrow (yoneda.obj (Limits.pullback g₁ g₂))).functor.obj
            (Over.mk p)).map h_Z.op) (coreToOverP g₁ g₂ p f) = coreToOverP g₁ g₂ p f' :=
      Subtype.ext rfl
    exact (congrArg (eIso.hom.app (op (Over.mk w'))) htoOverP.symm).trans hnat_e
  have hL := P.mapComp'₀₁₃_inv_comp_mapComp'₀₂₃_hom_app
    p₁.op.toLoc w.op.toLoc h.op.toLoc (w ≫ p₁).op.toLoc w'.op.toLoc (w' ≫ p₁).op.toLoc
    rfl hwt rfl x₁
  have hR := P.mapComp'₀₂₃_inv_comp_mapComp'₀₁₃_hom_app
    p₂.op.toLoc w.op.toLoc h.op.toLoc (w ≫ p₂).op.toLoc w'.op.toLoc (w' ≫ p₂).op.toLoc
    rfl hwt hvt x₂
  have hL' :
      (P.mapComp' p₁.op.toLoc w'.op.toLoc (w' ≫ p₁).op.toLoc rfl).hom.toNatTrans.app x₁ ≫
      (P.mapComp' w.op.toLoc h.op.toLoc w'.op.toLoc hwt).hom.toNatTrans.app
        (coreXP P g₁ g₂ x₁) =
      (P.mapComp' (w ≫ p₁).op.toLoc h.op.toLoc (w' ≫ p₁).op.toLoc hut).hom.toNatTrans.app x₁ ≫
      (P.map h.op.toLoc).toFunctor.map
        ((P.mapComp' p₁.op.toLoc w.op.toLoc (w ≫ p₁).op.toLoc rfl).hom.toNatTrans.app x₁) := by
    calc (P.mapComp' p₁.op.toLoc w'.op.toLoc (w' ≫ p₁).op.toLoc rfl).hom.toNatTrans.app x₁ ≫
          (P.mapComp' w.op.toLoc h.op.toLoc w'.op.toLoc hwt).hom.toNatTrans.app
            (coreXP P g₁ g₂ x₁)
        = (P.mapComp' p₁.op.toLoc w'.op.toLoc (w' ≫ p₁).op.toLoc rfl).hom.toNatTrans.app x₁ ≫
            ((P.mapComp' w.op.toLoc h.op.toLoc w'.op.toLoc hwt).hom.toNatTrans.app
              (coreXP P g₁ g₂ x₁) ≫
              (P.map h.op.toLoc).toFunctor.map
                ((P.mapComp' p₁.op.toLoc w.op.toLoc (w ≫ p₁).op.toLoc rfl).inv.toNatTrans.app x₁)) ≫
            (P.map h.op.toLoc).toFunctor.map
              ((P.mapComp' p₁.op.toLoc w.op.toLoc (w ≫ p₁).op.toLoc rfl).hom.toNatTrans.app x₁) := by
          rw [Category.assoc, ← CategoryTheory.Functor.map_comp, Cat.Hom.inv_hom_id_toNatTrans_app]
          erw [CategoryTheory.Functor.map_id, Category.comp_id]
      _ = ((P.mapComp' p₁.op.toLoc w'.op.toLoc (w' ≫ p₁).op.toLoc rfl).hom.toNatTrans.app x₁ ≫
            (P.mapComp' p₁.op.toLoc w'.op.toLoc (w' ≫ p₁).op.toLoc rfl).inv.toNatTrans.app x₁) ≫
            (P.mapComp' (w ≫ p₁).op.toLoc h.op.toLoc (w' ≫ p₁).op.toLoc hut).hom.toNatTrans.app x₁ ≫
            (P.map h.op.toLoc).toFunctor.map
              ((P.mapComp' p₁.op.toLoc w.op.toLoc (w ≫ p₁).op.toLoc rfl).hom.toNatTrans.app x₁) := by
          rw [← hL, Category.assoc, Category.assoc]
      _ = _ := by
          rw [Cat.Hom.hom_inv_id_toNatTrans_app, Category.id_comp]
  have hR' :
      (P.mapComp' w.op.toLoc h.op.toLoc w'.op.toLoc hwt).inv.toNatTrans.app
        (coreYP P g₁ g₂ x₂) ≫
      (P.mapComp' p₂.op.toLoc w'.op.toLoc (w' ≫ p₂).op.toLoc rfl).inv.toNatTrans.app x₂ =
      (P.map h.op.toLoc).toFunctor.map
        ((P.mapComp' p₂.op.toLoc w.op.toLoc (w ≫ p₂).op.toLoc rfl).inv.toNatTrans.app x₂) ≫
      (P.mapComp' (w ≫ p₂).op.toLoc h.op.toLoc (w' ≫ p₂).op.toLoc hvt).inv.toNatTrans.app x₂ := by
    calc (P.mapComp' w.op.toLoc h.op.toLoc w'.op.toLoc hwt).inv.toNatTrans.app
            (coreYP P g₁ g₂ x₂) ≫
          (P.mapComp' p₂.op.toLoc w'.op.toLoc (w' ≫ p₂).op.toLoc rfl).inv.toNatTrans.app x₂
        = (P.map h.op.toLoc).toFunctor.map
            ((P.mapComp' p₂.op.toLoc w.op.toLoc (w ≫ p₂).op.toLoc rfl).inv.toNatTrans.app x₂) ≫
            ((P.map h.op.toLoc).toFunctor.map
              ((P.mapComp' p₂.op.toLoc w.op.toLoc (w ≫ p₂).op.toLoc rfl).hom.toNatTrans.app x₂) ≫
            (P.mapComp' w.op.toLoc h.op.toLoc w'.op.toLoc hwt).inv.toNatTrans.app
              (coreYP P g₁ g₂ x₂)) ≫
            (P.mapComp' p₂.op.toLoc w'.op.toLoc (w' ≫ p₂).op.toLoc rfl).inv.toNatTrans.app x₂ := by
          rw [← Category.assoc, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
            Cat.Hom.inv_hom_id_toNatTrans_app]
          erw [CategoryTheory.Functor.map_id, Category.id_comp]
      _ = (P.map h.op.toLoc).toFunctor.map
            ((P.mapComp' p₂.op.toLoc w.op.toLoc (w ≫ p₂).op.toLoc rfl).inv.toNatTrans.app x₂) ≫
            (P.mapComp' (w ≫ p₂).op.toLoc h.op.toLoc (w' ≫ p₂).op.toLoc hvt).inv.toNatTrans.app x₂ ≫
            ((P.mapComp' p₂.op.toLoc w'.op.toLoc (w' ≫ p₂).op.toLoc rfl).hom.toNatTrans.app x₂ ≫
            (P.mapComp' p₂.op.toLoc w'.op.toLoc (w' ≫ p₂).op.toLoc rfl).inv.toNatTrans.app x₂) := by
          rw [← hR, Category.assoc]
      _ = _ := by
          rw [Cat.Hom.hom_inv_id_toNatTrans_app]
          erw [Category.comp_id]
  dsimp only [prestable_sliceToDelta, Pseudofunctor.LocallyDiscreteOpToCat.pullHom]
  calc (P.mapComp' p₁.op.toLoc w'.op.toLoc (w' ≫ p₁).op.toLoc rfl).hom.toNatTrans.app x₁ ≫
        eIso.hom.app (op (Over.mk w')) (coreToOverP g₁ g₂ p f') ≫
        (P.mapComp' p₂.op.toLoc w'.op.toLoc (w' ≫ p₂).op.toLoc rfl).inv.toNatTrans.app x₂
      = ((P.mapComp' p₁.op.toLoc w'.op.toLoc (w' ≫ p₁).op.toLoc rfl).hom.toNatTrans.app x₁ ≫
          (P.mapComp' w.op.toLoc h.op.toLoc w'.op.toLoc hwt).hom.toNatTrans.app
            (coreXP P g₁ g₂ x₁)) ≫
        (P.map h.op.toLoc).toFunctor.map
          (eIso.hom.app (op (Over.mk w)) (coreToOverP g₁ g₂ p f)) ≫
        ((P.mapComp' w.op.toLoc h.op.toLoc w'.op.toLoc hwt).inv.toNatTrans.app
            (coreYP P g₁ g₂ x₂) ≫
          (P.mapComp' p₂.op.toLoc w'.op.toLoc (w' ≫ p₂).op.toLoc rfl).inv.toNatTrans.app x₂) := by
        rw [hγ_pull]; simp only [Category.assoc]
    _ = _ := by
        rw [hL', hR']
        simp only [CategoryTheory.Functor.map_comp, Category.assoc]
        rfl

private abbrev schemeYonedaPullback (Q : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (M₀ : Scheme.{u}) (y : Q.obj ⟨op M₀⟩) : (schemeStack M₀).toSchPseudofunctor ⟶ Q :=
  Pseudofunctor.yonedaPullbackObj.{u + 1} Q M₀ y

private lemma yonedaPullback_nat_hom (Q : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    {M₀ W W' : Scheme.{u}} (y : Q.obj ⟨op M₀⟩) (u : W ⟶ M₀) (h : W' ⟶ W) :
    ((schemeYonedaPullback Q M₀ y).naturality h.op.toLoc).hom.toNatTrans.app ⟨⟨u⟩⟩ =
      (Q.mapComp' u.op.toLoc h.op.toLoc (h ≫ u).op.toLoc rfl).hom.toNatTrans.app y :=
  Pseudofunctor.yonedaPullbackNaturality_hom_toNatTrans_app.{u + 1} Q M₀ y h.op.toLoc ⟨⟨u⟩⟩

private lemma yonedaPullback_nat_inv (Q : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    {M₀ W W' : Scheme.{u}} (y : Q.obj ⟨op M₀⟩) (u : W ⟶ M₀) (h : W' ⟶ W) :
    ((schemeYonedaPullback Q M₀ y).naturality h.op.toLoc).inv.toNatTrans.app ⟨⟨u⟩⟩ =
      (Q.mapComp' u.op.toLoc h.op.toLoc (h ≫ u).op.toLoc rfl).inv.toNatTrans.app y :=
  Pseudofunctor.yonedaPullbackNaturality_inv_toNatTrans_app.{u + 1} Q M₀ y h.op.toLoc ⟨⟨u⟩⟩

private lemma twoFiberProduct_map_yonedaPullback_iso_hom
    (Q : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    {M₀ T₀ W W' : Scheme.{u}} (y₁ : Q.obj ⟨op M₀⟩) (y₂ : Q.obj ⟨op T₀⟩)
    (u : W ⟶ M₀) (v : W ⟶ T₀) (h : W' ⟶ W)
    (e : ((schemeYonedaPullback Q M₀ y₁).app ⟨op W⟩).toFunctor.obj ⟨⟨u⟩⟩ ≅
      ((schemeYonedaPullback Q T₀ y₂).app ⟨op W⟩).toFunctor.obj ⟨⟨v⟩⟩) :
    ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u}
        (schemeYonedaPullback Q M₀ y₁) (schemeYonedaPullback Q T₀ y₂) h.op).obj
        ⟨⟨⟨u⟩⟩, ⟨⟨v⟩⟩, e⟩).iso.hom =
      Pseudofunctor.LocallyDiscreteOpToCat.pullHom
        (F := Q) e.hom h (h ≫ u) (h ≫ v) rfl rfl := by
  rw [TauCeti.Stack.twoFiberProduct.map_obj_iso, TauCeti.Stack.twoFiberProduct.mapIso_hom]
  dsimp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom]
  rw [yonedaPullback_nat_hom Q y₁ u h, yonedaPullback_nat_inv Q y₂ v h]
  rfl

private lemma cp_mk_eq {A B C : Type*} [Category A] [Category B] [Category C]
    {L : A ⥤ C} {R : B ⥤ C} {x₀ : A} {y₀ : B} {i₁ i₂ : L.obj x₀ ≅ R.obj y₀}
    (hEq : i₁.hom = i₂.hom) :
    (⟨x₀, y₀, i₁⟩ : CategoricalPullback L R) = ⟨x₀, y₀, i₂⟩ := by
  cases Iso.ext hEq; rfl

private lemma twoFiberProduct_map_yonedaPullback_obj_eq
    (Q : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    {M₀ T₀ W W' : Scheme.{u}} (y₁ : Q.obj ⟨op M₀⟩) (y₂ : Q.obj ⟨op T₀⟩)
    (h : W' ⟶ W)
    (hGrpW' : IsGroupoid (Q.obj ⟨op W'⟩))
    (c : CategoricalPullback
      ((schemeYonedaPullback Q M₀ y₁).app ⟨op W⟩).toFunctor
      ((schemeYonedaPullback Q T₀ y₂).app ⟨op W⟩).toFunctor) :
    (⟨⟨⟨h ≫ c.fst.down.as⟩⟩, ⟨⟨h ≫ c.snd.down.as⟩⟩,
      @asIso _ _ _ _ (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := Q) c.iso.hom h
          (h ≫ c.fst.down.as) (h ≫ c.snd.down.as) rfl rfl)
        (@IsGroupoid.all_isIso _ _ hGrpW' _ _ _)⟩ :
      CategoricalPullback
        ((schemeYonedaPullback Q M₀ y₁).app ⟨op W'⟩).toFunctor
        ((schemeYonedaPullback Q T₀ y₂).app ⟨op W'⟩).toFunctor) =
    (TauCeti.Stack.twoFiberProduct.map.{u + 1, u}
      (schemeYonedaPullback Q M₀ y₁) (schemeYonedaPullback Q T₀ y₂) h.op).obj c := by
  obtain ⟨⟨⟨u⟩⟩, ⟨⟨v⟩⟩, e⟩ := c
  apply cp_mk_eq
  dsimp only [asIso]
  exact (twoFiberProduct_map_yonedaPullback_iso_hom Q y₁ y₂ u v h e).symm

private lemma yonedaPullback_id_iso (Q : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (T₀ : Scheme.{u}) (yT : Q.obj ⟨op T₀⟩) :
    Nonempty (((Pseudofunctor.yonedaPullbackObj.{u + 1} Q T₀ yT).app ⟨op T₀⟩).toFunctor.obj
      ⟨⟨𝟙 T₀⟩⟩ ≅ yT) := by
  have hpull :
      ((Pseudofunctor.yonedaPullbackObj.{u + 1} Q T₀ yT).app ⟨op T₀⟩).toFunctor.obj ⟨⟨𝟙 T₀⟩⟩ =
        (Q.map (𝟙 T₀).op.toLoc).toFunctor.obj yT :=
    Pseudofunctor.yonedaPullbackApp_toFunctor_obj.{u + 1} Q T₀ yT ⟨op T₀⟩ ⟨⟨𝟙 T₀⟩⟩
  have hid : (𝟙 T₀).op.toLoc = 𝟙 (⟨op T₀⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ) := by
    rw [op_id]
    exact Quiver.Hom.id_toLoc (op T₀)
  exact ⟨eqToIso (hpull.trans (congrArg (fun φ => (Q.map φ).toFunctor.obj yT) hid)) ≪≫
    (Cat.Hom.toNatIso (Q.mapId ⟨op T₀⟩)).app yT⟩

private def prestable_equivFun
    (hGrp : ∀ W₀ : Scheme.{u}ᵒᵖ,
      IsGroupoid ((sliceExtension ((Over.forget S).op.toPseudofunctor.comp P)).obj ⟨W₀⟩))
    (eIso : CoreIso P g₁ g₂ x₁ x₂ p) (W : Scheme.{u}ᵒᵖ) :
    (Pseudofunctor.ofPresheaf.{u + 1} X).obj ⟨W⟩ ⥤
      CategoricalPullback
        ((schemeYonedaPullback (sliceExtension ((Over.forget S).op.toPseudofunctor.comp P)) M₀
            (SliceExtension.mk (F := (Over.forget S).op.toPseudofunctor.comp P) g₁ x₁)).app ⟨W⟩).toFunctor
        ((schemeYonedaPullback (sliceExtension ((Over.forget S).op.toPseudofunctor.comp P)) T₀
            (SliceExtension.mk (F := (Over.forget S).op.toPseudofunctor.comp P) g₂ x₂)).app ⟨W⟩).toFunctor :=
  let F := (Over.forget S).op.toPseudofunctor.comp P
  let p₁ := Limits.pullback.fst g₁ g₂
  let p₂ := Limits.pullback.snd g₁ g₂
  { obj := fun s =>
      let f : X.obj W := s.down.as
      ⟨⟨⟨p.app W f ≫ p₁⟩⟩, ⟨⟨p.app W f ≫ p₂⟩⟩,
        @asIso _ _ _ _ (lam (F := F)
          (Over.homMk (U := Over.mk ((p.app W f ≫ p₁) ≫ g₁)) (V := Over.mk g₁)
            (p.app W f ≫ p₁) rfl)
          (Over.homMk (U := Over.mk ((p.app W f ≫ p₁) ≫ g₁)) (V := Over.mk g₂)
            (p.app W f ≫ p₂) (coreHwOf g₁ g₂ p f))
          (prestable_sliceToDelta P g₁ g₂ x₁ x₂ p eIso f))
          (@IsGroupoid.all_isIso _ _ (hGrp W) _ _ _)⟩
    map := fun {s₁ s₂} φ => eqToHom (by obtain rfl := IsDiscrete.eq_of_hom φ; rfl)
    map_id := fun _ => by simp
    map_comp := fun {s₁ s₂ s₃} φ ψ => by
      obtain rfl := IsDiscrete.eq_of_hom φ
      obtain rfl := IsDiscrete.eq_of_hom ψ
      simp }

private theorem prestable_equivFun_isEquivalence
    (hGrp : ∀ W₀ : Scheme.{u}ᵒᵖ,
      IsGroupoid ((sliceExtension ((Over.forget S).op.toPseudofunctor.comp P)).obj ⟨W₀⟩))
    (eIso : CoreIso P g₁ g₂ x₁ x₂ p) (W : Scheme.{u}ᵒᵖ) :
    (prestable_equivFun P g₁ g₂ x₁ x₂ p hGrp eIso W).IsEquivalence := by
  let F := (Over.forget S).op.toPseudofunctor.comp P
  let a₁ : (schemeStack M₀).toSchPseudofunctor ⟶ sliceExtension F :=
    Pseudofunctor.yonedaPullbackObj.{u + 1} (sliceExtension F) M₀
      (SliceExtension.mk (F := F) g₁ x₁)
  let t : (schemeStack T₀).toSchPseudofunctor ⟶ sliceExtension F :=
    Pseudofunctor.yonedaPullbackObj.{u + 1} (sliceExtension F) T₀
      (SliceExtension.mk (F := F) g₂ x₂)
  let Z := Limits.pullback g₁ g₂
  let p₁ := Limits.pullback.fst g₁ g₂
  let p₂ := Limits.pullback.snd g₁ g₂
  let equivFun := prestable_equivFun P g₁ g₂ x₁ x₂ p hGrp eIso
  let invObjAux (W₀ : Scheme.{u}) (u : W₀ ⟶ M₀) (v : W₀ ⟶ T₀)
      (hv_eq : v ≫ g₂ = u ≫ g₁)
      (α : (a₁.app ⟨op W₀⟩).toFunctor.obj ⟨⟨u⟩⟩ ⟶ (t.app ⟨op W₀⟩).toFunctor.obj ⟨⟨v⟩⟩) : X.obj (op W₀) :=
    let w : W₀ ⟶ Z := pullback.lift u v hv_eq.symm
    let W_S : Over S := Over.mk (u ≫ g₁)
    let u_S : W_S ⟶ Over.mk g₁ := Over.homMk u rfl
    let v_S : W_S ⟶ Over.mk g₂ := Over.homMk v hv_eq
    have hq₁ : p₁.op.toLoc ≫ w.op.toLoc = u.op.toLoc := by
      change (w ≫ p₁).op.toLoc = u.op.toLoc; rw [pullback.lift_fst]
    have hq₂ : p₂.op.toLoc ≫ w.op.toLoc = v.op.toLoc := by
      change (w ≫ p₂).op.toLoc = v.op.toLoc; rw [pullback.lift_snd]
    let δ : (P.map u.op.toLoc).toFunctor.obj x₁ ⟶ (P.map v.op.toLoc).toFunctor.obj x₂ :=
      (CategoryTheory.Functor.FullyFaithful.ofFullyFaithful
        (inclFibre (F := F) W₀ (u ≫ g₁))).preimage
        ((isoP (F := F) u_S x₁).hom ≫ α ≫ (isoP (F := F) v_S x₂).inv)
    let c₁_inv := (P.mapComp' p₁.op.toLoc w.op.toLoc u.op.toLoc hq₁).inv.toNatTrans.app x₁
    let c₂_hom := (P.mapComp' p₂.op.toLoc w.op.toLoc v.op.toLoc hq₂).hom.toNatTrans.app x₂
    let γ : (P.presheafHom (coreXP P g₁ g₂ x₁) (coreYP P g₁ g₂ x₂)).obj (op (Over.mk w)) :=
      c₁_inv ≫ δ ≫ c₂_hom
    (eIso.inv.app (op (Over.mk w)) γ).1
  let invObj (W' : Scheme.{u}ᵒᵖ)
      (c : CategoricalPullback (a₁.app ⟨W'⟩).toFunctor (t.app ⟨W'⟩).toFunctor) : X.obj W' :=
    let u : W'.unop ⟶ M₀ := c.fst.down.as
    let v : W'.unop ⟶ T₀ := c.snd.down.as
    have hv_eq : v ≫ g₂ = u ≫ g₁ := by
      have hg := HodgeAtoms.Stack.SliceExtension.g_eq_of_hom c.iso.hom
      change SliceExtension.g ((SliceExtension.pull u).obj (SliceExtension.mk (F := F) g₁ x₁)) =
        SliceExtension.g ((SliceExtension.pull v).obj (SliceExtension.mk (F := F) g₂ x₂)) at hg
      rw [SliceExtension.pullObj_g, SliceExtension.pullObj_g] at hg
      exact hg.symm
    invObjAux W'.unop u v hv_eq c.iso.hom
  have hleftInv : ∀ (W' : Scheme.{u}ᵒᵖ) (f : X.obj W'),
      invObj W' ((equivFun W').obj ⟨⟨f⟩⟩) = f := by
    rintro ⟨W₀⟩ f
    let w : W₀ ⟶ Z := p.app (op W₀) f
    let u : W₀ ⟶ M₀ := w ≫ p₁
    let v : W₀ ⟶ T₀ := w ≫ p₂
    have hw_lift : pullback.lift u v (coreHwOf g₁ g₂ p f).symm = w := by
      apply pullback.hom_ext <;> simp [u, v, w, p₁, p₂]
    let W_S : Over S := Over.mk (u ≫ g₁)
    let u_S : W_S ⟶ Over.mk g₁ := Over.homMk u rfl
    let v_S : W_S ⟶ Over.mk g₂ := Over.homMk v (coreHwOf g₁ g₂ p f)
    have hconj_iso : ∀ {a b c d : (sliceExtension F).obj ⟨op W₀⟩}
        (i₁ : a ≅ b) (m : a ⟶ c) (i₂ : c ≅ d),
        i₁.hom ≫ (i₁.inv ≫ m ≫ i₂.hom) ≫ i₂.inv = m := by
      intros; simp
    have hpre_gen : ∀ (δ : (P.map u.op.toLoc).toFunctor.obj x₁ ⟶ (P.map v.op.toLoc).toFunctor.obj x₂),
        (CategoryTheory.Functor.FullyFaithful.ofFullyFaithful
          (inclFibre (F := F) W₀ (u ≫ g₁))).preimage
          ((isoP (F := F) u_S x₁).hom ≫ (lam (F := F) u_S v_S δ) ≫ (isoP (F := F) v_S x₂).inv) = δ := by
      intro δ
      have hmid := hconj_iso (isoP (F := F) u_S x₁)
        ((inclFibre (F := F) W₀ (u ≫ g₁)).map δ)
        (isoP (F := F) v_S x₂)
      exact (congrArg (CategoryTheory.Functor.FullyFaithful.ofFullyFaithful
        (inclFibre (F := F) W₀ (u ≫ g₁))).preimage hmid).trans
        ((CategoryTheory.Functor.FullyFaithful.ofFullyFaithful
          (inclFibre (F := F) W₀ (u ≫ g₁))).preimage_map δ)
    have hconj : ∀ (w' : W₀ ⟶ Z) (hw' : w' = w)
        (h₁ : p₁.op.toLoc ≫ w'.op.toLoc = u.op.toLoc)
        (h₂ : p₂.op.toLoc ≫ w'.op.toLoc = v.op.toLoc),
        (eIso.inv.app (op (Over.mk w'))
          ((P.mapComp' p₁.op.toLoc w'.op.toLoc u.op.toLoc h₁).inv.toNatTrans.app x₁ ≫
            prestable_sliceToDelta P g₁ g₂ x₁ x₂ p eIso f ≫
          (P.mapComp' p₂.op.toLoc w'.op.toLoc v.op.toLoc h₂).hom.toNatTrans.app x₂)).1 = f := by
      rintro _ rfl h₁ h₂
      have hγ :
          (P.mapComp' p₁.op.toLoc w.op.toLoc u.op.toLoc h₁).inv.toNatTrans.app x₁ ≫
            prestable_sliceToDelta P g₁ g₂ x₁ x₂ p eIso f ≫
          (P.mapComp' p₂.op.toLoc w.op.toLoc v.op.toLoc h₂).hom.toNatTrans.app x₂ =
            eIso.hom.app (op (Over.mk w)) (coreToOverP g₁ g₂ p f) := by
        dsimp only [prestable_sliceToDelta, u, v, w, p₁, p₂]
        simp only [Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app_assoc,
          Cat.Hom.inv_hom_id_toNatTrans_app]
        erw [Category.comp_id]
      rw [hγ]
      have hinv := ConcreteCategory.congr_hom
        (NatTrans.congr_app eIso.hom_inv_id (op (Over.mk w))) (coreToOverP g₁ g₂ p f)
      dsimp at hinv
      exact congrArg Subtype.val hinv
    dsimp only [invObj, equivFun, prestable_equivFun, invObjAux, asIso]
    have hpre := hpre_gen (prestable_sliceToDelta P g₁ g₂ x₁ x₂ p eIso f)
    refine (congrArg (fun m =>
      (eIso.inv.app (op (Over.mk (pullback.lift u v (coreHwOf g₁ g₂ p f).symm)))
        ((P.mapComp' p₁.op.toLoc (pullback.lift u v (coreHwOf g₁ g₂ p f).symm).op.toLoc u.op.toLoc
            (by change (pullback.lift u v (coreHwOf g₁ g₂ p f).symm ≫ p₁).op.toLoc = u.op.toLoc
                rw [pullback.lift_fst])).inv.toNatTrans.app x₁ ≫
          m ≫
          (P.mapComp' p₂.op.toLoc (pullback.lift u v (coreHwOf g₁ g₂ p f).symm).op.toLoc v.op.toLoc
            (by change (pullback.lift u v (coreHwOf g₁ g₂ p f).symm ≫ p₂).op.toLoc = v.op.toLoc
                rw [pullback.lift_snd])).hom.toNatTrans.app x₂)).1) hpre).trans
      (hconj _ hw_lift _ _)
  have hrightInv : ∀ (W' : Scheme.{u}ᵒᵖ)
      (c : CategoricalPullback (a₁.app ⟨W'⟩).toFunctor (t.app ⟨W'⟩).toFunctor),
      (equivFun W').obj ⟨⟨invObj W' c⟩⟩ = c := by
    rintro ⟨W₀⟩ c
    have hconj_iso' : ∀ {a b c d : (sliceExtension F).obj ⟨op W₀⟩}
        (i₁ : a ≅ b) (m : b ⟶ d) (i₂ : c ≅ d),
        i₁.inv ≫ (i₁.hom ≫ m ≫ i₂.inv) ≫ i₂.hom = m := by
      intros; simp
    obtain ⟨⟨⟨u⟩⟩, ⟨⟨v⟩⟩, α⟩ := c
    have hv_eq : v ≫ g₂ = u ≫ g₁ := by
      have hg := HodgeAtoms.Stack.SliceExtension.g_eq_of_hom α.hom
      change SliceExtension.g ((SliceExtension.pull u).obj (SliceExtension.mk (F := F) g₁ x₁)) =
        SliceExtension.g ((SliceExtension.pull v).obj (SliceExtension.mk (F := F) g₂ x₂)) at hg
      rw [SliceExtension.pullObj_g, SliceExtension.pullObj_g] at hg
      exact hg.symm
    let w : W₀ ⟶ Z := pullback.lift u v hv_eq.symm
    let W_S : Over S := Over.mk (u ≫ g₁)
    let u_S : W_S ⟶ Over.mk g₁ := Over.homMk u rfl
    let v_S : W_S ⟶ Over.mk g₂ := Over.homMk v hv_eq
    have hq₁ : p₁.op.toLoc ≫ w.op.toLoc = u.op.toLoc := by
      change (w ≫ p₁).op.toLoc = u.op.toLoc; rw [pullback.lift_fst]
    have hq₂ : p₂.op.toLoc ≫ w.op.toLoc = v.op.toLoc := by
      change (w ≫ p₂).op.toLoc = v.op.toLoc; rw [pullback.lift_snd]
    let δ : (P.map u.op.toLoc).toFunctor.obj x₁ ⟶ (P.map v.op.toLoc).toFunctor.obj x₂ :=
      (CategoryTheory.Functor.FullyFaithful.ofFullyFaithful
        (inclFibre (F := F) W₀ (u ≫ g₁))).preimage
        ((isoP (F := F) u_S x₁).hom ≫ α.hom ≫ (isoP (F := F) v_S x₂).inv)
    let c₁_inv := (P.mapComp' p₁.op.toLoc w.op.toLoc u.op.toLoc hq₁).inv.toNatTrans.app x₁
    let c₂_hom := (P.mapComp' p₂.op.toLoc w.op.toLoc v.op.toLoc hq₂).hom.toNatTrans.app x₂
    let γ : (P.presheafHom (coreXP P g₁ g₂ x₁) (coreYP P g₁ g₂ x₂)).obj (op (Over.mk w)) :=
      c₁_inv ≫ δ ≫ c₂_hom
    let φ_ov : OverPresheafAux.OverArrows p (yoneda.map w) := eIso.inv.app (op (Over.mk w)) γ
    let f : X.obj (op W₀) := φ_ov.1
    have hpf : p.app (op W₀) f = w := φ_ov.2.app.trans (yonedaEquiv_yoneda_map w)
    have hmain : ∀ (w' : W₀ ⟶ Z) (hw' : p.app (op W₀) f = w')
        (u' : W₀ ⟶ M₀) (hu' : w' ≫ p₁ = u')
        (v' : W₀ ⟶ T₀) (hv' : w' ≫ p₂ = v')
        (huv : v' ≫ g₂ = u' ≫ g₁)
        (α' : (a₁.app ⟨op W₀⟩).toFunctor.obj ⟨⟨u'⟩⟩ ≅ (t.app ⟨op W₀⟩).toFunctor.obj ⟨⟨v'⟩⟩)
        (hq₁' : p₁.op.toLoc ≫ w'.op.toLoc = u'.op.toLoc)
        (hq₂' : p₂.op.toLoc ≫ w'.op.toLoc = v'.op.toLoc)
        (φ' : OverPresheafAux.OverArrows p (yoneda.map w')),
        φ'.1 = f →
        eIso.hom.app (op (Over.mk w')) φ' =
          (P.mapComp' p₁.op.toLoc w'.op.toLoc u'.op.toLoc hq₁').inv.toNatTrans.app x₁ ≫
          (CategoryTheory.Functor.FullyFaithful.ofFullyFaithful
            (inclFibre (F := F) W₀ (u' ≫ g₁))).preimage
            ((isoP (F := F)
                (Over.homMk (U := Over.mk (u' ≫ g₁)) (V := Over.mk g₁) u' rfl) x₁).hom ≫
              α'.hom ≫
              (isoP (F := F)
                (Over.homMk (U := Over.mk (u' ≫ g₁)) (V := Over.mk g₂) v' huv) x₂).inv) ≫
          (P.mapComp' p₂.op.toLoc w'.op.toLoc v'.op.toLoc hq₂').hom.toNatTrans.app x₂ →
        (equivFun (op W₀)).obj ⟨⟨f⟩⟩ = ⟨⟨⟨u'⟩⟩, ⟨⟨v'⟩⟩, α'⟩ := by
      rintro _ rfl _ rfl _ rfl huv α' hq₁' hq₂' φ' hφ' heq
      dsimp only [equivFun, prestable_equivFun]
      congr 1
      apply Iso.ext
      dsimp only [asIso]
      let W_S' : Over S := Over.mk ((p.app (op W₀) f ≫ p₁) ≫ g₁)
      let u_S' : W_S' ⟶ Over.mk g₁ := Over.homMk (p.app (op W₀) f ≫ p₁) rfl
      let v_S' : W_S' ⟶ Over.mk g₂ := Over.homMk (p.app (op W₀) f ≫ p₂) huv
      have hφ'_eq : coreToOverP g₁ g₂ p f = φ' := Subtype.ext hφ'.symm
      have hcancel : ∀ {A B C D : (P.obj ⟨op W₀⟩)} (f₁ : B ⟶ A) (g₁' : A ⟶ B) (m : B ⟶ C)
          (f₂ : C ⟶ D) (g₂' : D ⟶ C), f₁ ≫ g₁' = 𝟙 B → f₂ ≫ g₂' = 𝟙 C →
          f₁ ≫ (g₁' ≫ m ≫ f₂) ≫ g₂' = m := by
        intro _ _ _ _ _ _ _ _ _ h1 h2
        rw [← Category.assoc, ← Category.assoc, h1, Category.id_comp, Category.assoc, h2, Category.comp_id]
      have hδ : prestable_sliceToDelta P g₁ g₂ x₁ x₂ p eIso f =
          (CategoryTheory.Functor.FullyFaithful.ofFullyFaithful
            (inclFibre (F := F) W₀ ((p.app (op W₀) f ≫ p₁) ≫ g₁))).preimage
            ((isoP (F := F) u_S' x₁).hom ≫ α'.hom ≫ (isoP (F := F) v_S' x₂).inv) := by
        dsimp only [prestable_sliceToDelta]
        rw [hφ'_eq, heq]
        exact hcancel _ _ _ _ _
          (Cat.Hom.hom_inv_id_toNatTrans_app _ x₁) (Cat.Hom.hom_inv_id_toNatTrans_app _ x₂)
      have hmap_pre : (inclFibre (F := F) W₀ ((p.app (op W₀) f ≫ p₁) ≫ g₁)).map
          ((CategoryTheory.Functor.FullyFaithful.ofFullyFaithful
            (inclFibre (F := F) W₀ ((p.app (op W₀) f ≫ p₁) ≫ g₁))).preimage
            ((isoP (F := F) u_S' x₁).hom ≫ α'.hom ≫ (isoP (F := F) v_S' x₂).inv)) =
          (isoP (F := F) u_S' x₁).hom ≫ α'.hom ≫ (isoP (F := F) v_S' x₂).inv :=
        (CategoryTheory.Functor.FullyFaithful.ofFullyFaithful _).map_preimage _
      refine Eq.trans ?_ (hconj_iso' (isoP (F := F) u_S' x₁) α'.hom (isoP (F := F) v_S' x₂))
      exact congrArg (fun m => (isoP (F := F) u_S' x₁).inv ≫ m ≫ (isoP (F := F) v_S' x₂).hom)
        ((congrArg (inclFibre (F := F) W₀ ((p.app (op W₀) f ≫ p₁) ≫ g₁)).map hδ).trans hmap_pre)
    dsimp only [invObj, invObjAux]
    exact hmain w hpf u (by simp [w, p₁]) v (by simp [w, p₂]) hv_eq α hq₁ hq₂ φ_ov rfl
      (ConcreteCategory.congr_hom (NatTrans.congr_app eIso.inv_hom_id (op (Over.mk w))) γ)
  have : IsDiscrete ((schemeStack M₀).toSchPseudofunctor.obj ⟨W⟩) :=
    inferInstanceAs (IsDiscrete (ULift.{u + 1} (Discrete (W.unop ⟶ M₀))))
  have : IsDiscrete ((schemeStack T₀).toSchPseudofunctor.obj ⟨W⟩) :=
    inferInstanceAs (IsDiscrete (ULift.{u + 1} (Discrete (W.unop ⟶ T₀))))
  have hCP_eq : ∀ {c₁ c₂ : CategoricalPullback (a₁.app ⟨W⟩).toFunctor (t.app ⟨W⟩).toFunctor},
      Nonempty (c₁ ⟶ c₂) → c₁ = c₂ := by
    intro c₁ c₂ ⟨φ⟩
    obtain ⟨f₁, s₁, i₁⟩ := c₁
    obtain ⟨f₂, s₂, i₂⟩ := c₂
    have hf : f₁ = f₂ := IsDiscrete.eq_of_hom φ.fst
    have hs' : s₁ = s₂ := IsDiscrete.eq_of_hom φ.snd
    subst hf hs'
    have hφ₁ : φ.fst = 𝟙 f₁ := Subsingleton.elim _ _
    have hφ₂ : φ.snd = 𝟙 s₁ := Subsingleton.elim _ _
    have hw := φ.w
    rw [hφ₁, hφ₂, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.comp_id] at hw
    congr 1
    exact Iso.ext hw.symm
  have hCP_sub : ∀ (c₁ c₂ : CategoricalPullback (a₁.app ⟨W⟩).toFunctor (t.app ⟨W⟩).toFunctor),
      Subsingleton (c₁ ⟶ c₂) :=
    fun _ _ => ⟨fun _ _ => CategoricalPullback.hom_ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
  have hFaithful : (equivFun W).Faithful := ⟨fun _ => Subsingleton.elim _ _⟩
  have hFull : (equivFun W).Full :=
    { map_surjective := fun {s₁ s₂} φ => by
        have hxy : s₁ = s₂ := by
          have heq : (equivFun W).obj s₁ = (equivFun W).obj s₂ := hCP_eq ⟨φ⟩
          obtain ⟨⟨f₁⟩⟩ := s₁
          obtain ⟨⟨f₂⟩⟩ := s₂
          apply ULift.ext
          apply Discrete.ext
          calc f₁ = invObj W ((equivFun W).obj ⟨⟨f₁⟩⟩) := (hleftInv W f₁).symm
            _ = invObj W ((equivFun W).obj ⟨⟨f₂⟩⟩) := congrArg (invObj W) heq
            _ = f₂ := hleftInv W f₂
        subst hxy
        exact ⟨𝟙 s₁, (hCP_sub _ _).elim _ _⟩ }
  have hEssSurj : (equivFun W).EssSurj :=
    ⟨fun c => ⟨⟨⟨invObj W c⟩⟩, ⟨eqToIso (hrightInv W c)⟩⟩⟩
  exact ⟨hFaithful, hFull, hEssSurj⟩

private theorem prestable_equivFun_nat_lam
    (hGrp : ∀ W₀ : Scheme.{u}ᵒᵖ,
      IsGroupoid ((sliceExtension ((Over.forget S).op.toPseudofunctor.comp P)).obj ⟨W₀⟩))
    (eIso : CoreIso P g₁ g₂ x₁ x₂ p) {W W' : Scheme.{u}} (h : W' ⟶ W) (f : X.obj (op W)) :
    let c := (prestable_equivFun P g₁ g₂ x₁ x₂ p hGrp eIso (op W)).obj ⟨⟨f⟩⟩
    (prestable_equivFun P g₁ g₂ x₁ x₂ p hGrp eIso (op W')).obj ⟨⟨X.map h.op f⟩⟩ =
      ⟨⟨⟨h ≫ c.fst.down.as⟩⟩,
        ⟨⟨h ≫ c.snd.down.as⟩⟩,
        @asIso _ _ _ _
          (Pseudofunctor.LocallyDiscreteOpToCat.pullHom
            (F := sliceExtension ((Over.forget S).op.toPseudofunctor.comp P))
            c.iso.hom h (h ≫ c.fst.down.as) (h ≫ c.snd.down.as) rfl rfl)
          (@IsGroupoid.all_isIso _ _ (hGrp (op W')) _ _ _)⟩ := by
  intro c
  let F := (Over.forget S).op.toPseudofunctor.comp P
  let a₁ := schemeYonedaPullback (sliceExtension F) M₀ (SliceExtension.mk (F := F) g₁ x₁)
  let t := schemeYonedaPullback (sliceExtension F) T₀ (SliceExtension.mk (F := F) g₂ x₂)
  let p₁ := Limits.pullback.fst g₁ g₂
  let p₂ := Limits.pullback.snd g₁ g₂
  let w := p.app (op W) f
  let f' := X.map h.op f
  let w' := p.app (op W') f'
  let u : W ⟶ M₀ := w ≫ p₁
  let v : W ⟶ T₀ := w ≫ p₂
  have hhw : h ≫ w = w' := (ConcreteCategory.congr_hom (p.naturality h.op) f).symm
  have hfst : w' ≫ p₁ = h ≫ u := by rw [← Category.assoc, hhw]
  have hsnd : w' ≫ p₂ = h ≫ v := by rw [← Category.assoc, hhw]
  let lW := lam (F := F)
    (Over.homMk (U := Over.mk (u ≫ g₁)) (V := Over.mk g₁) u rfl)
    (Over.homMk (U := Over.mk (u ≫ g₁)) (V := Over.mk g₂) v (coreHwOf g₁ g₂ p f))
    (prestable_sliceToDelta P g₁ g₂ x₁ x₂ p eIso f)
  have hCP_mk : ∀ {x₀ : (schemeStack M₀).toSchPseudofunctor.obj ⟨op W'⟩}
      {y₀ : (schemeStack T₀).toSchPseudofunctor.obj ⟨op W'⟩}
      {i₁ i₂ : (a₁.app ⟨op W'⟩).toFunctor.obj x₀ ≅ (t.app ⟨op W'⟩).toFunctor.obj y₀},
      i₁.hom = i₂.hom →
      (⟨x₀, y₀, i₁⟩ : CategoricalPullback (a₁.app ⟨op W'⟩).toFunctor (t.app ⟨op W'⟩).toFunctor) =
        ⟨x₀, y₀, i₂⟩ := by
    intro _ _ _ _ hEq; cases Iso.ext hEq; rfl
  have hlam_eq :
      ∀ (hu : W' ⟶ M₀) (hv : W' ⟶ T₀) (htu : h ≫ u = hu) (htv : h ≫ v = hv)
        (hfu' : w' ≫ p₁ = hu) (hfv' : w' ≫ p₂ = hv),
        (prestable_equivFun P g₁ g₂ x₁ x₂ p hGrp eIso (op W')).obj ⟨⟨f'⟩⟩ =
          ⟨⟨⟨hu⟩⟩, ⟨⟨hv⟩⟩, @asIso _ _ _ _
            (Pseudofunctor.LocallyDiscreteOpToCat.pullHom
              (F := sliceExtension F) lW h hu hv htu htv)
            (@IsGroupoid.all_isIso _ _ (hGrp (op W')) _ _ _)⟩ := by
    rintro _ _ htu htv rfl rfl
    dsimp only [prestable_equivFun, lW]
    apply hCP_mk
    dsimp only [asIso]
    rw [pullHom_lam (F := F) (x₁ := x₁) (x₂ := x₂) u v
      (coreHwOf g₁ g₂ p f) (prestable_sliceToDelta P g₁ g₂ x₁ x₂ p eIso f) h (w' ≫ p₁) (w' ≫ p₂) htu htv]
    congr 1
    erw [Pseudofunctor.LocallyDiscreteOpToCat.pullHom_toPseudofunctor_comp (F := P) (p := Over.forget S)]
    exact prestable_sliceToDelta_pull P g₁ g₂ x₁ x₂ p eIso f h
  dsimp only [c, prestable_equivFun, asIso]
  exact hlam_eq (h ≫ u) (h ≫ v) rfl rfl hfst hsnd

private theorem prestable_equivFun_nat_obj
    (hGrp : ∀ W₀ : Scheme.{u}ᵒᵖ,
      IsGroupoid ((sliceExtension ((Over.forget S).op.toPseudofunctor.comp P)).obj ⟨W₀⟩))
    (eIso : CoreIso P g₁ g₂ x₁ x₂ p) {W W' : Scheme.{u}} (h : W' ⟶ W) (f : X.obj (op W)) :
    (prestable_equivFun P g₁ g₂ x₁ x₂ p hGrp eIso (op W')).obj ⟨⟨X.map h.op f⟩⟩ =
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u}
        (schemeYonedaPullback (sliceExtension ((Over.forget S).op.toPseudofunctor.comp P)) M₀
          (SliceExtension.mk (F := (Over.forget S).op.toPseudofunctor.comp P) g₁ x₁))
        (schemeYonedaPullback (sliceExtension ((Over.forget S).op.toPseudofunctor.comp P)) T₀
          (SliceExtension.mk (F := (Over.forget S).op.toPseudofunctor.comp P) g₂ x₂))
        h.op).obj
        ((prestable_equivFun P g₁ g₂ x₁ x₂ p hGrp eIso (op W)).obj ⟨⟨f⟩⟩) := by
  refine (prestable_equivFun_nat_lam P g₁ g₂ x₁ x₂ p hGrp eIso h f).trans
    (Eq.trans ?_
      (twoFiberProduct_map_yonedaPullback_obj_eq
        (sliceExtension ((Over.forget S).op.toPseudofunctor.comp P))
        (SliceExtension.mk (F := (Over.forget S).op.toPseudofunctor.comp P) g₁ x₁)
        (SliceExtension.mk (F := (Over.forget S).op.toPseudofunctor.comp P) g₂ x₂)
        h (hGrp (op W'))
        ((prestable_equivFun P g₁ g₂ x₁ x₂ p hGrp eIso (op W)).obj ⟨⟨f⟩⟩)))
  exact cp_mk_eq rfl

private def prestable_equivFun_nat
    (hGrp : ∀ W₀ : Scheme.{u}ᵒᵖ,
      IsGroupoid ((sliceExtension ((Over.forget S).op.toPseudofunctor.comp P)).obj ⟨W₀⟩))
    (eIso : CoreIso P g₁ g₂ x₁ x₂ p) {W W' : Scheme.{u}ᵒᵖ} (s : W ⟶ W') :
    ((Pseudofunctor.ofPresheaf.{u + 1} X).map s.toLoc).toFunctor ⋙
        prestable_equivFun P g₁ g₂ x₁ x₂ p hGrp eIso W' ≅
      prestable_equivFun P g₁ g₂ x₁ x₂ p hGrp eIso W ⋙
        TauCeti.Stack.twoFiberProduct.map.{u + 1, u}
          (schemeYonedaPullback (sliceExtension ((Over.forget S).op.toPseudofunctor.comp P)) M₀
            (SliceExtension.mk (F := (Over.forget S).op.toPseudofunctor.comp P) g₁ x₁))
          (schemeYonedaPullback (sliceExtension ((Over.forget S).op.toPseudofunctor.comp P)) T₀
            (SliceExtension.mk (F := (Over.forget S).op.toPseudofunctor.comp P) g₂ x₂)) s := by
  rcases W with ⟨W⟩; rcases W' with ⟨W'⟩; rcases s with ⟨h⟩
  exact IsDiscrete.natIso fun ⟨⟨f⟩⟩ =>
    eqToIso (prestable_equivFun_nat_obj P g₁ g₂ x₁ x₂ p hGrp eIso h f)

private def prestable_build_spaceRep
    (hG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (((Over.forget S).op.toPseudofunctor.comp P).obj ⟨T⟩))
    (hS : ((Over.forget S).op.toPseudofunctor.comp P).IsStack (Scheme.fppfTopology.over S))
    (hX_alg : IsAlgebraicSpace X) (eIso : CoreIso P g₁ g₂ x₁ x₂ p) :
    let F := (Over.forget S).op.toPseudofunctor.comp P
    let B := StackOver.ofSlice F hG hS
    let a₁ : (schemeStack M₀).toSchPseudofunctor ⟶ B.X.toSchPseudofunctor :=
      Pseudofunctor.yonedaPullbackObj.{u + 1} B.X.toSchPseudofunctor M₀
        (SliceExtension.mk (F := F) g₁ x₁)
    let t : StackInGroupoids.Hom (schemeStack T₀) B.X :=
      Pseudofunctor.yonedaPullbackObj.{u + 1} B.X.toSchPseudofunctor T₀
        (SliceExtension.mk (F := F) g₂ x₂)
    SpaceRep a₁ t :=
  let F := (Over.forget S).op.toPseudofunctor.comp P
  let B := StackOver.ofSlice F hG hS
  let hGrp : ∀ W₀ : Scheme.{u}ᵒᵖ, IsGroupoid ((sliceExtension F).obj ⟨W₀⟩) :=
    fun W₀ => B.X.isGroupoid W₀.unop
  { space := X
    isAlgebraicSpace := hX_alg
    equiv := prestable_equivFun P g₁ g₂ x₁ x₂ p hGrp eIso
    isEquivalence := prestable_equivFun_isEquivalence P g₁ g₂ x₁ x₂ p hGrp eIso
    naturality := fun s => prestable_equivFun_nat P g₁ g₂ x₁ x₂ p hGrp eIso s }

private theorem prestable_build_spaceRep_toBase
    (hG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (((Over.forget S).op.toPseudofunctor.comp P).obj ⟨T⟩))
    (hS : ((Over.forget S).op.toPseudofunctor.comp P).IsStack (Scheme.fppfTopology.over S))
    (hX_alg : IsAlgebraicSpace X) (eIso : CoreIso P g₁ g₂ x₁ x₂ p) :
    (prestable_build_spaceRep P g₁ g₂ x₁ x₂ p hG hS hX_alg eIso).toBase =
      p ≫ yoneda.map (Limits.pullback.snd g₁ g₂) := by
  ext W f
  exact (SpaceRep.toBase_app (prestable_build_spaceRep P g₁ g₂ x₁ x₂ p hG hS hX_alg eIso) W f).trans rfl

end AbstractCore

section MarkedCurveCore

variable {S : Scheme.{u}} {n : ℕ}
variable {M₀ T₀ : Scheme.{u}} (g₁ : M₀ ⟶ S) (g₂ : T₀ ⟶ S)
variable (x₁ : (markedCurveStack n).obj ⟨op M₀⟩)
variable (x₂ : (markedCurveStack n).obj ⟨op T₀⟩)
variable {X : SchemePresheaf.{u}} (p : X ⟶ yoneda.obj (Limits.pullback g₁ g₂))

private theorem markedCurveStack_pullback_hom_nat {n : ℕ}
    {M₀ T₀ W W' : Scheme.{u}} (x₁ : (markedCurveStack n).obj ⟨op M₀⟩)
    (x₂ : (markedCurveStack n).obj ⟨op T₀⟩)
    (u : W ⟶ M₀) (v : W ⟶ T₀) (h : W' ⟶ W)
    (α : ((markedCurveStack n).map u.op.toLoc).toFunctor.obj x₁ ⟶
      ((markedCurveStack n).map v.op.toLoc).toFunctor.obj x₂) :
    let C_M := ((ShrinkHoms.inverse ((markedCurveFamilies n).obj ⟨op M₀⟩)).obj x₁).obj.of
    let C_T := ((ShrinkHoms.inverse ((markedCurveFamilies n).obj ⟨op T₀⟩)).obj x₂).obj.of
    let eα : C_M.pullback u ≅ C_T.pullback v :=
      ((ShrinkHoms.inverse ((markedCurveFamilies n).obj ⟨op W⟩)).map α).hom.iso
    (((ShrinkHoms.inverse ((markedCurveFamilies n).obj ⟨op W'⟩)).map
      (((markedCurveStack n).mapComp' u.op.toLoc h.op.toLoc (h ≫ u).op.toLoc rfl).hom.toNatTrans.app x₁ ≫
        ((markedCurveStack n).map h.op.toLoc).toFunctor.map α ≫
        ((markedCurveStack n).mapComp' v.op.toLoc h.op.toLoc (h ≫ v).op.toLoc rfl).inv.toNatTrans.app x₂)).hom.iso.hom.1.left.hom) =
    ((MarkedCurveFamily.pullbackCompIso u h n).hom.app C_M ≫
      (MarkedCurveFamily.pullbackFunctor h n).map eα.hom ≫
      (MarkedCurveFamily.pullbackCompIso v h n).inv.app C_T).1.left.hom := by
  intro C_M C_T eα
  have hmc_u : (markedCurveStack.{u} n).mapComp' u.op.toLoc h.op.toLoc (h ≫ u).op.toLoc rfl =
      (markedCurveStack.{u} n).mapComp u.op.toLoc h.op.toLoc :=
    Pseudofunctor.mapComp'_eq_mapComp _ _ _
  have hmc_v : (markedCurveStack.{u} n).mapComp' v.op.toLoc h.op.toLoc (h ≫ v).op.toLoc rfl =
      (markedCurveStack.{u} n).mapComp v.op.toLoc h.op.toLoc :=
    Pseudofunctor.mapComp'_eq_mapComp _ _ _
  have h1_map : (ShrinkHoms.inverse ((markedCurveFamilies.{u} n).obj ⟨op W'⟩)).map
      (((markedCurveStack n).mapComp' u.op.toLoc h.op.toLoc (h ≫ u).op.toLoc rfl).hom.toNatTrans.app x₁ ≫
        ((markedCurveStack n).map h.op.toLoc).toFunctor.map α ≫
        ((markedCurveStack n).mapComp' v.op.toLoc h.op.toLoc (h ≫ v).op.toLoc rfl).inv.toNatTrans.app x₂) =
      (((markedCurveFamilies.{u} n).mapComp u.op.toLoc h.op.toLoc).hom.toNatTrans.app
          ((ShrinkHoms.inverse ((markedCurveFamilies.{u} n).obj ⟨op M₀⟩)).obj x₁)) ≫
        ((markedCurveFamilies.{u} n).map h.op.toLoc).toFunctor.map
          ((ShrinkHoms.inverse ((markedCurveFamilies.{u} n).obj ⟨op W⟩)).map α) ≫
        (((markedCurveFamilies.{u} n).mapComp v.op.toLoc h.op.toLoc).inv.toNatTrans.app
          ((ShrinkHoms.inverse ((markedCurveFamilies.{u} n).obj ⟨op T₀⟩)).obj x₂)) := by
    rw [hmc_u, hmc_v]
    refine (Functor.map_comp (ShrinkHoms.inverse ((markedCurveFamilies.{u} n).obj ⟨op W'⟩)) _ _).trans ?_
    refine congrArg₂ (· ≫ ·) (shrinkHoms_inverse_map_functor_map _) ?_
    refine (Functor.map_comp (ShrinkHoms.inverse ((markedCurveFamilies.{u} n).obj ⟨op W'⟩)) _ _).trans ?_
    exact congrArg₂ (· ≫ ·) (shrinkHoms_inverse_map_functor_map _) (shrinkHoms_inverse_map_functor_map _)
  exact congrArg (fun k => k.hom.iso.hom.1.left.hom) h1_map

private theorem markedCurveFamily_pullback_comp_fst {n : ℕ}
    {M₀ T₀ W W' : Scheme.{u}} (C_M : MarkedCurveFamily M₀ n) (C_T : MarkedCurveFamily T₀ n)
    (u : W ⟶ M₀) (v : W ⟶ T₀) (h : W' ⟶ W) (φ : C_M.pullback u ⟶ C_T.pullback v) :
    ((MarkedCurveFamily.pullbackCompIso u h n).hom.app C_M ≫
      (MarkedCurveFamily.pullbackFunctor h n).map φ ≫
      (MarkedCurveFamily.pullbackCompIso v h n).inv.app C_T).1.left.hom ≫
      pullback.fst C_T.space.hom.hom (AlgSpace.ofScheme.map (h ≫ v)).hom =
    pullback.map C_M.space.hom.hom (AlgSpace.ofScheme.map (h ≫ u)).hom
      C_M.space.hom.hom (AlgSpace.ofScheme.map u).hom (𝟙 _) (yoneda.map h) (𝟙 _)
      (by simp) (by
        change yoneda.map (h ≫ u) ≫ 𝟙 _ = yoneda.map h ≫ yoneda.map u
        rw [Category.comp_id, yoneda.map_comp]) ≫
      φ.1.left.hom ≫
      pullback.fst C_T.space.hom.hom (AlgSpace.ofScheme.map v).hom := by
  have hcomp_eq :
      ((MarkedCurveFamily.pullbackCompIso u h n).hom.app C_M ≫
        (MarkedCurveFamily.pullbackFunctor h n).map φ ≫
        (MarkedCurveFamily.pullbackCompIso v h n).inv.app C_T).1.left.hom ≫
        pullback.fst C_T.space.hom.hom (AlgSpace.ofScheme.map (h ≫ v)).hom =
      pullback.lift (pullback.fst C_M.space.hom.hom (AlgSpace.ofScheme.map (h ≫ u)).hom)
        (pullback.snd C_M.space.hom.hom (AlgSpace.ofScheme.map (h ≫ u)).hom ≫
          (AlgSpace.ofScheme.map h).hom)
        (by
          rw [pullback.condition, Category.assoc]
          change pullback.snd C_M.space.hom.hom (yoneda.map (h ≫ u)) ≫ yoneda.map (h ≫ u) =
            pullback.snd C_M.space.hom.hom (yoneda.map (h ≫ u)) ≫ yoneda.map h ≫ yoneda.map u
          rw [yoneda.map_comp]) ≫
        φ.1.left.hom ≫
        pullback.fst C_T.space.hom.hom (AlgSpace.ofScheme.map v).hom := by
    simp only [MarkedCurveFamily.comp_left_hom, MarkedCurveFamily.pullbackCompIso,
      MarkedCurveFamily.pullbackFunctor, MarkedCurveFamily.homMk, NatIso.ofComponents_hom_app,
      NatIso.ofComponents_inv_app, Over.homMk_left]
    dsimp only [MarkedCurveFamily.pullback]
    rw [Category.assoc, Category.assoc, pullback.lift_fst]
    refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans
        (Category.assoc _ _ _)))).trans ?_
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (pullback.lift_fst _ _ _))
  have hlift_eq :
      pullback.lift (pullback.fst C_M.space.hom.hom (AlgSpace.ofScheme.map (h ≫ u)).hom)
        (pullback.snd C_M.space.hom.hom (AlgSpace.ofScheme.map (h ≫ u)).hom ≫
          (AlgSpace.ofScheme.map h).hom)
        (by
          rw [pullback.condition, Category.assoc]
          change pullback.snd C_M.space.hom.hom (yoneda.map (h ≫ u)) ≫ yoneda.map (h ≫ u) =
            pullback.snd C_M.space.hom.hom (yoneda.map (h ≫ u)) ≫ yoneda.map h ≫ yoneda.map u
          rw [yoneda.map_comp]) =
      pullback.map C_M.space.hom.hom (AlgSpace.ofScheme.map (h ≫ u)).hom
        C_M.space.hom.hom (AlgSpace.ofScheme.map u).hom (𝟙 _) (yoneda.map h) (𝟙 _)
        (by simp) (by
          change yoneda.map (h ≫ u) ≫ 𝟙 _ = yoneda.map h ≫ yoneda.map u
          rw [Category.comp_id, yoneda.map_comp]) := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, pullback.lift_fst, Category.comp_id]
    · rw [pullback.lift_snd, pullback.lift_snd]; rfl
  exact hcomp_eq.trans (congrArg (· ≫ φ.1.left.hom ≫
    pullback.fst C_T.space.hom.hom (AlgSpace.ofScheme.map v).hom) hlift_eq)

private theorem markedCurveStack_pullback_step {n : ℕ}
    {M₀ T₀ W W' : Scheme.{u}} (x₁ : (markedCurveStack n).obj ⟨op M₀⟩)
    (x₂ : (markedCurveStack n).obj ⟨op T₀⟩)
    (u : W ⟶ M₀) (v : W ⟶ T₀) (h : W' ⟶ W)
    (u₀ : W' ⟶ M₀) (hu₀ : h ≫ u = u₀)
    (v₀ : W' ⟶ T₀) (hv₀ : h ≫ v = v₀)
    (α : ((markedCurveStack n).map u.op.toLoc).toFunctor.obj x₁ ⟶
      ((markedCurveStack n).map v.op.toLoc).toFunctor.obj x₂)
    (δ' : ((markedCurveStack n).map u₀.op.toLoc).toFunctor.obj x₁ ⟶
      ((markedCurveStack n).map v₀.op.toLoc).toFunctor.obj x₂)
    (hδ' : δ' = Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := markedCurveStack n) α h u₀ v₀ hu₀ hv₀) :
    let C_M := ((ShrinkHoms.inverse ((markedCurveFamilies n).obj ⟨op M₀⟩)).obj x₁).obj.of
    let C_T := ((ShrinkHoms.inverse ((markedCurveFamilies n).obj ⟨op T₀⟩)).obj x₂).obj.of
    (((ShrinkHoms.inverse ((markedCurveFamilies n).obj ⟨op W'⟩)).map δ').hom.iso.hom.1.left.hom) ≫
        pullback.fst C_T.space.hom.hom (AlgSpace.ofScheme.map v₀).hom =
      pullback.map C_M.space.hom.hom (AlgSpace.ofScheme.map u₀).hom
        C_M.space.hom.hom (AlgSpace.ofScheme.map u).hom (𝟙 _) (yoneda.map h) (𝟙 _)
        (by simp) (by
          change yoneda.map u₀ ≫ 𝟙 _ = yoneda.map h ≫ yoneda.map u
          rw [Category.comp_id, ← yoneda.map_comp, hu₀]) ≫
      (((ShrinkHoms.inverse ((markedCurveFamilies n).obj ⟨op W⟩)).map α).hom.iso.hom.1.left.hom) ≫
        pullback.fst C_T.space.hom.hom (AlgSpace.ofScheme.map v).hom := by
  subst hu₀ hv₀ hδ'
  intro C_M C_T
  rw [Stacks.Descent.pullHom_eq_mapComp'_comp (F := markedCurveStack n) α h (h ≫ u) (h ≫ v) rfl rfl]
  have hmap := markedCurveStack_pullback_hom_nat x₁ x₂ u v h α
  have hcomp := markedCurveFamily_pullback_comp_fst C_M C_T u v h
    ((ShrinkHoms.inverse ((markedCurveFamilies n).obj ⟨op W⟩)).map α).hom.iso.hom
  exact (congrArg (· ≫ pullback.fst C_T.space.hom.hom (AlgSpace.ofScheme.map (h ≫ v)).hom) hmap).trans hcomp

private theorem prestable_toIsoX_nat (eIso : CoreIso (markedCurveStack n) g₁ g₂ x₁ x₂ p) :
    let p₁ := Limits.pullback.fst g₁ g₂
    let p₂ := Limits.pullback.snd g₁ g₂
    let C_M := ((ShrinkHoms.inverse ((markedCurveFamilies n).obj ⟨op M₀⟩)).obj x₁).obj.of
    let C_T := ((ShrinkHoms.inverse ((markedCurveFamilies n).obj ⟨op T₀⟩)).obj x₂).obj.of
    let toIsoX : ∀ {W : Scheme.{u}} (f : X.obj (op W)),
        C_M.pullback (p.app (op W) f ≫ p₁) ≅ C_T.pullback (p.app (op W) f ≫ p₂) :=
      fun {W} f =>
        ((ShrinkHoms.inverse ((markedCurveFamilies n).obj ⟨op W⟩)).map
          (prestable_sliceToDelta (markedCurveStack n) g₁ g₂ x₁ x₂ p eIso f)).hom.iso
    ∀ {W W' : Scheme.{u}} (h : W' ⟶ W) (f : X.obj (op W)),
      let f' := X.map h.op f
      let u := p.app (op W) f ≫ p₁
      let v := p.app (op W) f ≫ p₂
      let u' := p.app (op W') f' ≫ p₁
      let v' := p.app (op W') f' ≫ p₂
      have hhu : h ≫ u = u' := by
        have hhw : h ≫ p.app (op W) f = p.app (op W') f' :=
          (ConcreteCategory.congr_hom (p.naturality h.op) f).symm
        rw [← Category.assoc, hhw]
      (toIsoX f').hom.1.left.hom ≫
          pullback.fst C_T.space.hom.hom (AlgSpace.ofScheme.map v').hom =
        pullback.map C_M.space.hom.hom (AlgSpace.ofScheme.map u').hom
          C_M.space.hom.hom (AlgSpace.ofScheme.map u).hom (𝟙 _) (yoneda.map h) (𝟙 _)
          (by simp) (by
            change yoneda.map u' ≫ 𝟙 _ = yoneda.map h ≫ yoneda.map u
            rw [Category.comp_id, ← yoneda.map_comp, hhu]) ≫
        (toIsoX f).hom.1.left.hom ≫
          pullback.fst C_T.space.hom.hom (AlgSpace.ofScheme.map v).hom := by
  intro p₁ p₂ C_M C_T toIsoX W W' h f f' u v u' v' hhu
  have hhw : h ≫ p.app (op W) f = p.app (op W') f' :=
    (ConcreteCategory.congr_hom (p.naturality h.op) f).symm
  have hhv : h ≫ v = v' := by rw [← Category.assoc, hhw]
  exact markedCurveStack_pullback_step x₁ x₂ u v h u' hhu v' hhv
    (prestable_sliceToDelta (markedCurveStack n) g₁ g₂ x₁ x₂ p eIso f)
    (prestable_sliceToDelta (markedCurveStack n) g₁ g₂ x₁ x₂ p eIso f')
    (prestable_sliceToDelta_pull (markedCurveStack n) g₁ g₂ x₁ x₂ p eIso f h)

private theorem prestable_toIsoX_bij (eIso : CoreIso (markedCurveStack n) g₁ g₂ x₁ x₂ p) :
    let p₁ := Limits.pullback.fst g₁ g₂
    let p₂ := Limits.pullback.snd g₁ g₂
    let C_M := ((ShrinkHoms.inverse ((markedCurveFamilies n).obj ⟨op M₀⟩)).obj x₁).obj.of
    let C_T := ((ShrinkHoms.inverse ((markedCurveFamilies n).obj ⟨op T₀⟩)).obj x₂).obj.of
    let toIsoX : ∀ {W : Scheme.{u}} (f : X.obj (op W)),
        C_M.pullback (p.app (op W) f ≫ p₁) ≅ C_T.pullback (p.app (op W) f ≫ p₂) :=
      fun {W} f =>
        ((ShrinkHoms.inverse ((markedCurveFamilies n).obj ⟨op W⟩)).map
          (prestable_sliceToDelta (markedCurveStack n) g₁ g₂ x₁ x₂ p eIso f)).hom.iso
    ∀ {W : Scheme.{u}} (u : W ⟶ M₀) (v : W ⟶ T₀),
      u ≫ g₁ = v ≫ g₂ →
      ∀ (e : C_M.pullback u ≅ C_T.pullback v),
        ∃! f : X.obj (op W),
          ∃ (hu : p.app (op W) f ≫ p₁ = u) (hv : p.app (op W) f ≫ p₂ = v),
            (toIsoX f).hom.1.left.hom =
              eqToHom (by rw [hu]) ≫ e.hom.1.left.hom ≫ eqToHom (by rw [hv]) := by
  intro p₁ p₂ C_M C_T toIsoX W u v huv' e
  let Z := Limits.pullback g₁ g₂
  let w : W ⟶ Z := pullback.lift u v huv'
  have hq₁ : p₁.op.toLoc ≫ w.op.toLoc = u.op.toLoc := by
    change (w ≫ p₁).op.toLoc = u.op.toLoc; rw [pullback.lift_fst]
  have hq₂ : p₂.op.toLoc ≫ w.op.toLoc = v.op.toLoc := by
    change (w ≫ p₂).op.toLoc = v.op.toLoc; rw [pullback.lift_snd]
  let mkMorph {u' : W ⟶ M₀} {v' : W ⟶ T₀} (e' : C_M.pullback u' ≅ C_T.pullback v') :
      ((markedCurveStack n).map u'.op.toLoc).toFunctor.obj x₁ ⟶
        ((markedCurveStack n).map v'.op.toLoc).toFunctor.obj x₂ :=
    (ShrinkHoms.functor ((markedCurveFamilies n).obj ⟨op W⟩)).map
      (ObjectProperty.homMk
        (X := ((markedCurveFamilies n).map u'.op.toLoc).toFunctor.obj
          ((ShrinkHoms.inverse ((markedCurveFamilies n).obj ⟨op M₀⟩)).obj x₁))
        (Y := ((markedCurveFamilies n).map v'.op.toLoc).toFunctor.obj
          ((ShrinkHoms.inverse ((markedCurveFamilies n).obj ⟨op T₀⟩)).obj x₂)) ⟨e'⟩)
  let δ := mkMorph e
  let c₁_inv := ((markedCurveStack n).mapComp' p₁.op.toLoc w.op.toLoc u.op.toLoc hq₁).inv.toNatTrans.app x₁
  let c₂_hom := ((markedCurveStack n).mapComp' p₂.op.toLoc w.op.toLoc v.op.toLoc hq₂).hom.toNatTrans.app x₂
  let γ : ((markedCurveStack n).presheafHom (coreXP (markedCurveStack n) g₁ g₂ x₁)
      (coreYP (markedCurveStack n) g₁ g₂ x₂)).obj (op (Over.mk w)) :=
    c₁_inv ≫ δ ≫ c₂_hom
  let φ_ov : OverPresheafAux.OverArrows p (yoneda.map w) := eIso.inv.app (op (Over.mk w)) γ
  let f : X.obj (op W) := φ_ov.1
  have hpf : p.app (op W) f = w := φ_ov.2.app.trans (yonedaEquiv_yoneda_map w)
  have hfu : p.app (op W) f ≫ p₁ = u := by rw [hpf]; exact pullback.lift_fst _ _ _
  have hfv : p.app (op W) f ≫ p₂ = v := by rw [hpf]; exact pullback.lift_snd _ _ _
  have hδ_eq : ∀ (w' : W ⟶ Z) (hw' : p.app (op W) f = w')
      (u' : W ⟶ M₀) (hu' : w' ≫ p₁ = u')
      (v' : W ⟶ T₀) (hv' : w' ≫ p₂ = v')
      (hq₁' : p₁.op.toLoc ≫ w'.op.toLoc = u'.op.toLoc)
      (hq₂' : p₂.op.toLoc ≫ w'.op.toLoc = v'.op.toLoc)
      (φ' : OverPresheafAux.OverArrows p (yoneda.map w')) (hφ' : φ'.1 = f)
      (e' : C_M.pullback u' ≅ C_T.pullback v'),
      eIso.hom.app (op (Over.mk w')) φ' =
        ((markedCurveStack n).mapComp' p₁.op.toLoc w'.op.toLoc u'.op.toLoc hq₁').inv.toNatTrans.app x₁ ≫
        mkMorph e' ≫
        ((markedCurveStack n).mapComp' p₂.op.toLoc w'.op.toLoc v'.op.toLoc hq₂').hom.toNatTrans.app x₂ →
      (toIsoX f).hom.1.left.hom =
        eqToHom (by rw [hw', hu']) ≫ e'.hom.1.left.hom ≫ eqToHom (by rw [hw', hv']) := by
    rintro _ rfl _ rfl _ rfl hq₁' hq₂' φ' hφ' e' heq
    have hφ'_eq : coreToOverP g₁ g₂ p f = φ' := Subtype.ext hφ'.symm
    have hsl : prestable_sliceToDelta (markedCurveStack n) g₁ g₂ x₁ x₂ p eIso f = mkMorph e' := by
      dsimp only [prestable_sliceToDelta]
      rw [hφ'_eq, heq]
      dsimp only [p₁, p₂]
      rw [← Category.assoc, Cat.Hom.hom_inv_id_toNatTrans_app_assoc, Category.assoc,
        Cat.Hom.hom_inv_id_toNatTrans_app]
      erw [Category.comp_id]
    have hsh := congrArg (fun k => k.hom.iso.hom.1.left.hom)
      (shrinkHoms_inverse_map_functor_map (C := (markedCurveFamilies n).obj ⟨op W⟩)
        (ObjectProperty.homMk
          (X := ((markedCurveFamilies n).map (p.app (op W) f ≫ p₁).op.toLoc).toFunctor.obj
            ((ShrinkHoms.inverse ((markedCurveFamilies n).obj ⟨op M₀⟩)).obj x₁))
          (Y := ((markedCurveFamilies n).map (p.app (op W) f ≫ p₂).op.toLoc).toFunctor.obj
            ((ShrinkHoms.inverse ((markedCurveFamilies n).obj ⟨op T₀⟩)).obj x₂)) ⟨e'⟩))
    simp only [toIsoX, hsl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact hsh
  have hmain_f : (toIsoX f).hom.1.left.hom =
      eqToHom (by rw [hfu]) ≫ e.hom.1.left.hom ≫ eqToHom (by rw [hfv]) :=
    hδ_eq w hpf u (pullback.lift_fst _ _ _) v (pullback.lift_snd _ _ _) hq₁ hq₂ φ_ov rfl e
      (ConcreteCategory.congr_hom (NatTrans.congr_app eIso.inv_hom_id (op (Over.mk w))) γ)
  refine ⟨f, ⟨hfu, hfv, hmain_f⟩, fun f₁ ⟨hu₁, hv₁, he₁⟩ => ?_⟩
  have hpf₁ : p.app (op W) f₁ = w := by
    apply pullback.hom_ext
    · exact hu₁.trans (pullback.lift_fst u v huv').symm
    · exact hv₁.trans (pullback.lift_snd u v huv').symm
  have huniq_step : ∀ (w' : W ⟶ Z) (hw' : p.app (op W) f₁ = w')
      (u' : W ⟶ M₀) (hu' : w' ≫ p₁ = u')
      (v' : W ⟶ T₀) (hv' : w' ≫ p₂ = v')
      (hq₁' : p₁.op.toLoc ≫ w'.op.toLoc = u'.op.toLoc)
      (hq₂' : p₂.op.toLoc ≫ w'.op.toLoc = v'.op.toLoc)
      (e' : C_M.pullback u' ≅ C_T.pullback v'),
      (toIsoX f₁).hom.1.left.hom =
        eqToHom (by rw [hw', hu']) ≫ e'.hom.1.left.hom ≫ eqToHom (by rw [hw', hv']) →
      f₁ = (eIso.inv.app (op (Over.mk w'))
        (((markedCurveStack n).mapComp' p₁.op.toLoc w'.op.toLoc u'.op.toLoc hq₁').inv.toNatTrans.app x₁ ≫
          mkMorph e' ≫
          ((markedCurveStack n).mapComp' p₂.op.toLoc w'.op.toLoc v'.op.toLoc hq₂').hom.toNatTrans.app x₂)).1 := by
    rintro _ rfl _ rfl _ rfl hq₁' hq₂' e' he'
    have he_iso : toIsoX f₁ = e' := by
      apply Iso.ext
      apply MarkedCurveFamily.hom_ext
      simpa using he'
    have hsl : prestable_sliceToDelta (markedCurveStack n) g₁ g₂ x₁ x₂ p eIso f₁ = mkMorph e' := by
      apply (ShrinkHoms.inverse ((markedCurveFamilies n).obj ⟨op W⟩)).map_injective
      refine Eq.trans ?_
        (shrinkHoms_inverse_map_functor_map (C := (markedCurveFamilies n).obj ⟨op W⟩)
          (ObjectProperty.homMk
            (X := ((markedCurveFamilies n).map (p.app (op W) f₁ ≫ p₁).op.toLoc).toFunctor.obj
              ((ShrinkHoms.inverse ((markedCurveFamilies n).obj ⟨op M₀⟩)).obj x₁))
            (Y := ((markedCurveFamilies n).map (p.app (op W) f₁ ≫ p₂).op.toLoc).toFunctor.obj
              ((ShrinkHoms.inverse ((markedCurveFamilies n).obj ⟨op T₀⟩)).obj x₂)) ⟨e'⟩)).symm
      match h : (ShrinkHoms.inverse ((markedCurveFamilies n).obj ⟨op W⟩)).map
          (prestable_sliceToDelta (markedCurveStack n) g₁ g₂ x₁ x₂ p eIso f₁) with
      | ⟨⟨i⟩⟩ =>
        dsimp only [toIsoX] at he_iso
        rw [h] at he_iso
        subst he_iso
        rfl
    have hγ₁ :
        ((markedCurveStack n).mapComp' p₁.op.toLoc (p.app (op W) f₁).op.toLoc
            (p.app (op W) f₁ ≫ p₁).op.toLoc hq₁').inv.toNatTrans.app x₁ ≫
          mkMorph e' ≫
          ((markedCurveStack n).mapComp' p₂.op.toLoc (p.app (op W) f₁).op.toLoc
            (p.app (op W) f₁ ≫ p₂).op.toLoc hq₂').hom.toNatTrans.app x₂ =
          eIso.hom.app (op (Over.mk (p.app (op W) f₁))) (coreToOverP g₁ g₂ p f₁) := by
      rw [← hsl]
      dsimp only [prestable_sliceToDelta, p₁, p₂]
      simp only [Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app_assoc,
        Cat.Hom.inv_hom_id_toNatTrans_app]
      erw [Category.comp_id]
    rw [hγ₁]
    have hinv := ConcreteCategory.congr_hom
      (NatTrans.congr_app eIso.hom_inv_id (op (Over.mk (p.app (op W) f₁)))) (coreToOverP g₁ g₂ p f₁)
    dsimp at hinv
    exact (congrArg Subtype.val hinv).symm
  exact huniq_step w hpf₁ u (pullback.lift_fst _ _ _) v (pullback.lift_snd _ _ _) hq₁ hq₂ e he₁

private theorem prestable_toIso_of_base_eq (eIso : CoreIso (markedCurveStack n) g₁ g₂ x₁ x₂ p)
    (toSrc : X ⟶ yoneda.obj M₀) (htoSrc : toSrc = p ≫ yoneda.map (Limits.pullback.fst g₁ g₂))
    (b : X ⟶ yoneda.obj T₀) (hb : b = p ≫ yoneda.map (Limits.pullback.snd g₁ g₂)) :
    let C_M := ((ShrinkHoms.inverse ((markedCurveFamilies n).obj ⟨op M₀⟩)).obj x₁).obj.of
    let C_T := ((ShrinkHoms.inverse ((markedCurveFamilies n).obj ⟨op T₀⟩)).obj x₂).obj.of
    ∃ (toIso : ∀ {W : Scheme.{u}} (f : X.obj (op W)),
        C_M.pullback (toSrc.app (op W) f) ≅ C_T.pullback (b.app (op W) f)),
      (∀ {W W' : Scheme.{u}} (h : W' ⟶ W) (f : X.obj (op W)),
        let f' := X.map h.op f
        let u := toSrc.app (op W) f
        let v := b.app (op W) f
        let u' := toSrc.app (op W') f'
        let v' := b.app (op W') f'
        have hhu : h ≫ u = u' := (ConcreteCategory.congr_hom (toSrc.naturality h.op) f).symm
        (toIso f').hom.1.left.hom ≫
            pullback.fst C_T.space.hom.hom (AlgSpace.ofScheme.map v').hom =
          pullback.map C_M.space.hom.hom (AlgSpace.ofScheme.map u').hom
            C_M.space.hom.hom (AlgSpace.ofScheme.map u).hom (𝟙 _) (yoneda.map h) (𝟙 _)
            (by simp) (by
              change yoneda.map u' ≫ 𝟙 _ = yoneda.map h ≫ yoneda.map u
              rw [Category.comp_id, ← yoneda.map_comp, hhu]) ≫
          (toIso f).hom.1.left.hom ≫
            pullback.fst C_T.space.hom.hom (AlgSpace.ofScheme.map v).hom) ∧
      (∀ {W : Scheme.{u}} (u : W ⟶ M₀) (v : W ⟶ T₀),
        u ≫ g₁ = v ≫ g₂ →
        ∀ (e : C_M.pullback u ≅ C_T.pullback v),
          ∃! f : X.obj (op W),
            ∃ (hu : toSrc.app (op W) f = u) (hv : b.app (op W) f = v),
              (toIso f).hom.1.left.hom =
                eqToHom (by rw [hu]) ≫ e.hom.1.left.hom ≫ eqToHom (by rw [hv])) := by
  subst htoSrc hb
  intro C_M C_T
  let toIsoX {W : Scheme.{u}} (f : X.obj (op W)) :
      C_M.pullback (p.app (op W) f ≫ Limits.pullback.fst g₁ g₂) ≅
        C_T.pullback (p.app (op W) f ≫ Limits.pullback.snd g₁ g₂) :=
    ((ShrinkHoms.inverse ((markedCurveFamilies n).obj ⟨op W⟩)).map
      (prestable_sliceToDelta (markedCurveStack n) g₁ g₂ x₁ x₂ p eIso f)).hom.iso
  refine ⟨@toIsoX, fun h f => prestable_toIsoX_nat g₁ g₂ x₁ x₂ p eIso h f,
    fun u v huv e => prestable_toIsoX_bij g₁ g₂ x₁ x₂ p eIso u v huv e⟩

end MarkedCurveCore

/-- For a chart `q : h_M ⟶ B` from an `S`-scheme `M` locally of finite presentation over `S` to
the bundled prestable curve stack `B` over `S`, and any curve `x` over an `S`-scheme `T`, there
exists a classifying map `t : h_T ⟶ B` evaluating at `𝟙 T` to `SliceExtension.mk T.hom x` up to
isomorphism, and a `SpaceRep q t` whose projection `R.toBase` is locally of finite presentation on
some étale presentation. -/
@[blueprint "prestable_chart_fiber_space_rep"]
theorem prestableChartFiberSpaceRep (S : Scheme.{u}) (n : ℕ) :
    let F := prestableCurveStack n S
    ∀ (hG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨T⟩))
      (hS : F.IsStack (Scheme.fppfTopology.over S)),
      let B := StackOver.ofSlice F hG hS
      ∀ (M : Over S) (q : StackInGroupoids.Hom (schemeStack M.left) B.X),
        LocallyOfFinitePresentation M.hom →
        homOfStrongTrans (q.vcomp B.toBase) = yoneda.map M.hom →
        ∀ (T : Over S) (x : (markedCurveStack n).obj ⟨op T.left⟩),
          let D_M := (markedCurveFamilies n).obj ⟨op M.left⟩
          let zM := (q.app ⟨op M.left⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (M.left ⟶ M.left)) from ⟨⟨𝟙 _⟩⟩)
          let zM' : F.obj ⟨op (Over.mk (SliceExtension.g zM))⟩ :=
            (SliceExtension.base_eq zM).symm ▸ zM.1.fiber
          let C_M := ((ShrinkHoms.inverse D_M).obj zM').obj.of
          let D_T := (markedCurveFamilies n).obj ⟨op T.left⟩
          let C_T := ((ShrinkHoms.inverse D_T).obj x).obj.of
          ∃ t : StackInGroupoids.Hom (schemeStack T.left) B.X,
            Nonempty ((t.app ⟨op T.left⟩).toFunctor.obj ⟨⟨𝟙 _⟩⟩ ≅
              SliceExtension.mk (F := F) T.hom x) ∧
            ∃ R : SpaceRep q t,
              HoldsViaSome @LocallyOfFinitePresentation R.toBase ∧
              ∃ (toSrc : R.space ⟶ yoneda.obj M.left),
                toSrc ≫ yoneda.map M.hom = R.toBase ≫ yoneda.map T.hom ∧
                ∃ (toIso : ∀ {W : Scheme.{u}} (f : R.space.obj (op W)),
                    C_M.pullback (toSrc.app (op W) f) ≅ C_T.pullback (R.toBase.app (op W) f)),
                  (∀ {W W' : Scheme.{u}} (h : W' ⟶ W) (f : R.space.obj (op W)),
                    let f' := R.space.map h.op f
                    let u := toSrc.app (op W) f
                    let v := R.toBase.app (op W) f
                    let u' := toSrc.app (op W') f'
                    let v' := R.toBase.app (op W') f'
                    have hhu : h ≫ u = u' := (ConcreteCategory.congr_hom (toSrc.naturality h.op) f).symm
                    (toIso f').hom.1.left.hom ≫
                        pullback.fst C_T.space.hom.hom (AlgSpace.ofScheme.map v').hom =
                      pullback.map C_M.space.hom.hom (AlgSpace.ofScheme.map u').hom
                        C_M.space.hom.hom (AlgSpace.ofScheme.map u).hom (𝟙 _) (yoneda.map h) (𝟙 _)
                        (by simp) (by
                          change yoneda.map u' ≫ 𝟙 _ = yoneda.map h ≫ yoneda.map u
                          rw [Category.comp_id, ← yoneda.map_comp, hhu]) ≫
                      (toIso f).hom.1.left.hom ≫
                        pullback.fst C_T.space.hom.hom (AlgSpace.ofScheme.map v).hom) ∧
                  (∀ {W : Scheme.{u}} (u : W ⟶ M.left) (v : W ⟶ T.left),
                    u ≫ M.hom = v ≫ T.hom →
                    ∀ (e : C_M.pullback u ≅ C_T.pullback v),
                      ∃! f : R.space.obj (op W),
                        ∃ (hu : toSrc.app (op W) f = u) (hv : R.toBase.app (op W) f = v),
                          (toIso f).hom.1.left.hom =
                            eqToHom (by rw [hu]) ≫ e.hom.1.left.hom ≫ eqToHom (by rw [hv])) := by
  intro F hG hS B M q hMlfp hqBase T x
  let K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} := F
  let yT : B.X.toSchPseudofunctor.obj ⟨op T.left⟩ := SliceExtension.mk (F := K) T.hom x
  let t : StackInGroupoids.Hom (schemeStack T.left) B.X :=
    Pseudofunctor.yonedaPullbackObj.{u + 1} B.X.toSchPseudofunctor T.left yT
  have ht_id : Nonempty ((t.app ⟨op T.left⟩).toFunctor.obj ⟨⟨𝟙 T.left⟩⟩ ≅ yT) :=
    yonedaPullback_id_iso B.X.toSchPseudofunctor T.left yT
  let a₀ : (totalProj K).Fiber M.left :=
    (q.app ⟨op M.left⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (M.left ⟶ M.left)) from ⟨⟨𝟙 M.left⟩⟩)
  let g₁ : M.left ⟶ S := SliceExtension.g a₀
  have hg₁ : g₁ = M.hom := by
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hqBase (op M.left)) (𝟙 M.left)
    exact h1.trans (Category.id_comp M.hom)
  have : LocallyOfFinitePresentation g₁ := hg₁.symm ▸ hMlfp
  let x₁' : K.obj ⟨op (Over.mk g₁)⟩ := (SliceExtension.base_eq a₀).symm ▸ a₀.1.fiber
  have ha₀ : SliceExtension.mk (F := K) g₁ x₁' = a₀ := SliceExtension.mk_eta a₀
  let x₁ : (markedCurveStack n).obj ⟨op M.left⟩ := x₁'
  let g₂ : T.left ⟶ S := T.hom
  let x₂ : (markedCurveStack n).obj ⟨op T.left⟩ := x
  let p₁ : Limits.pullback g₁ g₂ ⟶ M.left := Limits.pullback.fst g₁ g₂
  let p₂ : Limits.pullback g₁ g₂ ⟶ T.left := Limits.pullback.snd g₁ g₂
  have : LocallyOfFinitePresentation p₂ :=
    (inferInstance : MorphismProperty.IsStableUnderBaseChange @LocallyOfFinitePresentation).of_isPullback
      (IsPullback.of_hasPullback g₁ g₂) inferInstance
  obtain ⟨X, p, hX_alg, hp_lfp, ⟨eIso⟩⟩ :=
    prestableMarkedIsomLfp S n (Over.mk (p₁ ≫ g₁))
      (coreXP (markedCurveStack n) g₁ g₂ x₁) (coreYP (markedCurveStack n) g₁ g₂ x₂)
  let a₁ : (schemeStack M.left).toSchPseudofunctor ⟶ B.X.toSchPseudofunctor :=
    Pseudofunctor.yonedaPullbackObj.{u + 1} B.X.toSchPseudofunctor M.left
      (SliceExtension.mk (F := K) g₁ x₁')
  let R₁ : SpaceRep a₁ t :=
    prestable_build_spaceRep (markedCurveStack n) g₁ g₂ x₁ x₂ p hG hS hX_alg eIso
  have hR₁_base : R₁.toBase = p ≫ yoneda.map p₂ :=
    prestable_build_spaceRep_toBase (markedCurveStack n) g₁ g₂ x₁ x₂ p hG hS hX_alg eIso
  let a' : (schemeStack M.left).toSchPseudofunctor ⟶ B.X.toSchPseudofunctor :=
    Pseudofunctor.yonedaPullbackObj.{u + 1} B.X.toSchPseudofunctor M.left a₀
  have ha_eq : a₁ = a' := by dsimp only [a₁, a']; rw [ha₀]
  let ea : a₁ ≅ q :=
    eqToIso ha_eq ≪≫ ((Pseudofunctor.yonedaEquiv.{u + 1} B.X.toSchPseudofunctor M.left).unitIso.app q).symm
  let R : SpaceRep q t := prestable_transport_spaceRep ea R₁
  have hR_base : R.toBase = p ≫ yoneda.map p₂ :=
    (prestable_transport_spaceRep_toBase ea R₁).trans hR₁_base
  have hR_lfp : HoldsViaSome @LocallyOfFinitePresentation R.toBase := by
    obtain ⟨π, hπ⟩ := hp_lfp
    have : LocallyOfFinitePresentation (yoneda.preimage (π.a ≫ p)) := hπ
    refine ⟨π, ?_⟩
    have hpre : yoneda.preimage (π.a ≫ R.toBase) = yoneda.preimage (π.a ≫ p) ≫ p₂ := by
      apply Functor.map_injective yoneda
      rw [yoneda.map_preimage, Functor.map_comp, yoneda.map_preimage, hR_base, Category.assoc]
    exact hpre.symm ▸ (inferInstance : LocallyOfFinitePresentation (yoneda.preimage (π.a ≫ p) ≫ p₂))
  let toSrc : R.space ⟶ yoneda.obj M.left := p ≫ yoneda.map p₁
  have hBaseEq : toSrc ≫ yoneda.map M.hom = R.toBase ≫ yoneda.map T.hom := by
    rw [hR_base]
    change (p ≫ yoneda.map p₁) ≫ yoneda.map M.hom = (p ≫ yoneda.map p₂) ≫ yoneda.map T.hom
    rw [Category.assoc, Category.assoc, ← yoneda.map_comp, ← yoneda.map_comp, ← hg₁]
    exact congrArg (p ≫ yoneda.map ·) pullback.condition
  obtain ⟨toIso, hToIso_nat, hToIso_bij'⟩ :=
    prestable_toIso_of_base_eq g₁ g₂ x₁ x₂ p eIso toSrc rfl R.toBase hR_base
  exact ⟨t, ht_id, R, hR_lfp, toSrc, hBaseEq, @toIso, hToIso_nat,
    fun u v huv e => hToIso_bij' u v (by rw [hg₁]; exact huv) e⟩

end HodgeAtoms.Stack
