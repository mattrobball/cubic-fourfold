module

public import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.IsStableMapQuotientMarkedLine
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.IsStableMapQuotientMarkedLine.api
import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation.unique
import HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_descent_unique
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.slice_inclusion_iso
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_localization_trivializing_open_finite_over_open
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rankwise_top_chern_cap.carrier_iso
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.first_chern_on_integral
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iso
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.linear_action_bundle_torus

/-!
# Uniqueness of the stable-map quotient marked line and its first Chern operation

Two `StackFiniteLocallyFreeModule` objects satisfying `IsStableMapQuotientMarkedLine` at the same
marking have isomorphic big fppf carriers, isomorphic étale pullbacks along any stack morphism,
and identical single-step first Chern operations on rational Chow groups.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v w

set_option backward.isDefEq.respectTransparency false in
/-- Lift a natural isomorphism between `CoGrothendieck.map d₁` and `CoGrothendieck.map d₂`
over the identity of the base category to an invertible modification `d₁ ≅ d₂`. -/
private def strongTransIsoOfCoGrothendieckMapIso
    {C : Type u} [Category.{v} C]
    {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, u}}
    {d₁ d₂ : F ⟶ G}
    (ε : Pseudofunctor.CoGrothendieck.map d₁ ≅ Pseudofunctor.CoGrothendieck.map d₂)
    (hε : ∀ x, (Pseudofunctor.CoGrothendieck.forget G).map (ε.hom.app x) = 𝟙 x.base) :
    d₁ ≅ d₂ := by
  have hε_inv : ∀ x, (ε.inv.app x).base = 𝟙 x.base := by
    intro x
    have h1 : (ε.hom.app x).base ≫ (ε.inv.app x).base = 𝟙 x.base := by
      have h := congrArg (Pseudofunctor.CoGrothendieck.forget G).map (ε.hom_inv_id_app x)
      exact (CategoryTheory.Functor.map_comp _ _ _).symm.trans (h.trans (by
        rw [CategoryTheory.Functor.map_id]; rfl))
    have h0 : (ε.hom.app x).base = 𝟙 x.base := hε x
    exact (Category.id_comp _).symm.trans ((congrArg (· ≫ (ε.inv.app x).base) h0.symm).trans h1)
  have hid_loc : ∀ a : LocallyDiscrete Cᵒᵖ, (𝟙 a.as.unop).op.toLoc = 𝟙 a := by
    rintro ⟨⟨c⟩⟩
    rfl
  have heqApp : ∀ {A B : Cat} {H₁ H₂ : A ⟶ B} (h : H₁ = H₂) (y : A),
      (eqToHom h).toNatTrans.app y = eqToHom (congrArg (fun H => H.toFunctor.obj y) h) := by
    rintro _ _ _ _ rfl _; rfl
  let αObj (a : LocallyDiscrete Cᵒᵖ) (x : F.obj a) :
      (d₁.app a).toFunctor.obj x ⟶ (d₂.app a).toFunctor.obj x :=
    (ε.hom.app ⟨a.as.unop, x⟩).fiber ≫
      eqToHom (by
        have hb : (ε.hom.app ⟨a.as.unop, x⟩).base = 𝟙 a.as.unop := hε ⟨a.as.unop, x⟩
        rw [hb, hid_loc a]
        rfl) ≫
      (G.mapId a).hom.toNatTrans.app ((d₂.app a).toFunctor.obj x)
  let βObj (a : LocallyDiscrete Cᵒᵖ) (x : F.obj a) :
      (d₂.app a).toFunctor.obj x ⟶ (d₁.app a).toFunctor.obj x :=
    (ε.inv.app ⟨a.as.unop, x⟩).fiber ≫
      eqToHom (by
        have hb : (ε.inv.app ⟨a.as.unop, x⟩).base = 𝟙 a.as.unop := hε_inv ⟨a.as.unop, x⟩
        rw [hb, hid_loc a]
        rfl) ≫
      (G.mapId a).hom.toNatTrans.app ((d₁.app a).toFunctor.obj x)
  have hfiber_comp_id : ∀ {c : C} {y₁ y₂ y₃ : G.obj ⟨op c⟩}
      (f : (⟨c, y₁⟩ : G.CoGrothendieck) ⟶ ⟨c, y₂⟩)
      (g : (⟨c, y₂⟩ : G.CoGrothendieck) ⟶ ⟨c, y₃⟩)
      (hf : f.base = 𝟙 c) (hg : g.base = 𝟙 c),
      (f ≫ g).fiber ≫ eqToHom (by
          have hfg : (f ≫ g).base = 𝟙 c := by
            change f.base ≫ g.base = 𝟙 c
            rw [hf, hg, Category.id_comp]
          rw [hfg, hid_loc ⟨op c⟩]) ≫ (G.mapId ⟨op c⟩).hom.toNatTrans.app y₃ =
        (f.fiber ≫ eqToHom (by rw [hf, hid_loc ⟨op c⟩]) ≫ (G.mapId ⟨op c⟩).hom.toNatTrans.app y₂) ≫
        (g.fiber ≫ eqToHom (by rw [hg, hid_loc ⟨op c⟩]) ≫ (G.mapId ⟨op c⟩).hom.toNatTrans.app y₃) := by
    intro c y₁ y₂ y₃ f g hf hg
    rcases f with ⟨bf, ff⟩
    rcases g with ⟨bg, fg⟩
    dsimp only at hf hg
    subst hf
    subst hg
    let idc : (⟨op c⟩ : LocallyDiscrete Cᵒᵖ) ⟶ ⟨op c⟩ := 𝟙 _
    have heq_id : (G.map (𝟙 c ≫ 𝟙 c).op.toLoc).toFunctor.obj y₃ =
        (G.map idc).toFunctor.obj y₃ := by
      rw [Category.id_comp]; rfl
    change (ff ≫ (G.map idc).toFunctor.map fg ≫
        (G.mapComp idc idc).inv.toNatTrans.app y₃) ≫
        eqToHom heq_id ≫ (G.mapId ⟨op c⟩).hom.toNatTrans.app y₃ =
      (ff ≫ 𝟙 _ ≫ (G.mapId ⟨op c⟩).hom.toNatTrans.app y₂) ≫
        (fg ≫ 𝟙 _ ≫ (G.mapId ⟨op c⟩).hom.toNatTrans.app y₃)
    simp only [Category.id_comp, Category.assoc]
    congr 1
    have hnat : (G.map idc).toFunctor.map fg ≫
        (G.mapId ⟨op c⟩).hom.toNatTrans.app ((G.map idc).toFunctor.obj y₃) =
        (G.mapId ⟨op c⟩).hom.toNatTrans.app y₂ ≫ fg :=
      (G.mapId ⟨op c⟩).hom.toNatTrans.naturality fg
    have hcomp_app := G.mapComp_id_left_inv_app idc y₃
    rw [Bicategory.Strict.leftUnitor_eqToIso, eqToIso.inv, PrelaxFunctor.map₂_eqToHom] at hcomp_app
    have hcomp_cancel : (G.mapComp idc idc).inv.toNatTrans.app y₃ ≫ eqToHom heq_id =
        (G.map idc).toFunctor.map ((G.mapId ⟨op c⟩).hom.toNatTrans.app y₃) := by
      rw [hcomp_app, Category.assoc]
      rw [heqApp, eqToHom_trans, eqToHom_refl, Category.comp_id]
    have hnat2 : (G.map idc).toFunctor.map ((G.mapId ⟨op c⟩).hom.toNatTrans.app y₃) ≫
        (G.mapId ⟨op c⟩).hom.toNatTrans.app y₃ =
        (G.mapId ⟨op c⟩).hom.toNatTrans.app ((G.map idc).toFunctor.obj y₃) ≫
        (G.mapId ⟨op c⟩).hom.toNatTrans.app y₃ :=
      (G.mapId ⟨op c⟩).hom.toNatTrans.naturality ((G.mapId ⟨op c⟩).hom.toNatTrans.app y₃)
    calc (G.map idc).toFunctor.map fg ≫
          (G.mapComp idc idc).inv.toNatTrans.app y₃ ≫
          eqToHom heq_id ≫ (G.mapId ⟨op c⟩).hom.toNatTrans.app y₃
        = (G.map idc).toFunctor.map fg ≫
          ((G.mapComp idc idc).inv.toNatTrans.app y₃ ≫ eqToHom heq_id) ≫
          (G.mapId ⟨op c⟩).hom.toNatTrans.app y₃ := by simp only [Category.assoc]
      _ = (G.map idc).toFunctor.map fg ≫
          (G.map idc).toFunctor.map ((G.mapId ⟨op c⟩).hom.toNatTrans.app y₃) ≫
          (G.mapId ⟨op c⟩).hom.toNatTrans.app y₃ := by rw [hcomp_cancel]
      _ = (G.map idc).toFunctor.map fg ≫
          (G.mapId ⟨op c⟩).hom.toNatTrans.app ((G.map idc).toFunctor.obj y₃) ≫
          (G.mapId ⟨op c⟩).hom.toNatTrans.app y₃ := by rw [hnat2]
      _ = (G.mapId ⟨op c⟩).hom.toNatTrans.app y₂ ≫
          fg ≫ (G.mapId ⟨op c⟩).hom.toNatTrans.app y₃ := by
          rw [← Category.assoc, hnat, Category.assoc]
  have hfiber_comp_id_right : ∀ {A B : C} {y₁ : G.obj ⟨op B⟩} {y₂ y₃ : G.obj ⟨op A⟩}
      (f : (⟨B, y₁⟩ : G.CoGrothendieck) ⟶ ⟨A, y₂⟩)
      (e : (⟨A, y₂⟩ : G.CoGrothendieck) ⟶ ⟨A, y₃⟩)
      (he : e.base = 𝟙 A),
      (f ≫ e).fiber ≫ eqToHom (by
          change (G.map (f.base ≫ e.base).op.toLoc).toFunctor.obj y₃ =
            (G.map f.base.op.toLoc).toFunctor.obj y₃
          rw [he, Category.comp_id]) =
        f.fiber ≫ (G.map f.base.op.toLoc).toFunctor.map
          (e.fiber ≫ eqToHom (by rw [he, hid_loc ⟨op A⟩]) ≫ (G.mapId ⟨op A⟩).hom.toNatTrans.app y₃) := by
    intro A B y₁ y₂ y₃ f e he
    rcases f with ⟨g, ff⟩
    rcases e with ⟨be, fe⟩
    dsimp only at he
    subst he
    have heq_r : (G.map (g ≫ 𝟙 A).op.toLoc).toFunctor.obj y₃ =
        (G.map g.op.toLoc).toFunctor.obj y₃ := by
      rw [Category.comp_id]
    change (ff ≫ (G.map g.op.toLoc).toFunctor.map fe ≫
        (G.mapComp (𝟙 ⟨op A⟩) g.op.toLoc).inv.toNatTrans.app y₃) ≫ eqToHom heq_r =
      ff ≫ (G.map g.op.toLoc).toFunctor.map
        (fe ≫ 𝟙 _ ≫ (G.mapId ⟨op A⟩).hom.toNatTrans.app y₃)
    simp only [Category.id_comp, CategoryTheory.Functor.map_comp, Category.assoc]
    congr 2
    have hcomp_app := G.mapComp_id_left_inv_app g.op.toLoc y₃
    rw [Bicategory.Strict.leftUnitor_eqToIso, eqToIso.inv, PrelaxFunctor.map₂_eqToHom] at hcomp_app
    rw [hcomp_app, Category.assoc, heqApp, eqToHom_trans, eqToHom_refl, Category.comp_id]
  have hfiber_comp_id_left : ∀ {A B : C} {y₁ y₂ : G.obj ⟨op B⟩} {y₃ : G.obj ⟨op A⟩}
      (e : (⟨B, y₁⟩ : G.CoGrothendieck) ⟶ ⟨B, y₂⟩)
      (f : (⟨B, y₂⟩ : G.CoGrothendieck) ⟶ ⟨A, y₃⟩)
      (he : e.base = 𝟙 B),
      (e ≫ f).fiber ≫ eqToHom (by
          change (G.map (e.base ≫ f.base).op.toLoc).toFunctor.obj y₃ =
            (G.map f.base.op.toLoc).toFunctor.obj y₃
          rw [he, Category.id_comp]) =
        (e.fiber ≫ eqToHom (by rw [he, hid_loc ⟨op B⟩]) ≫ (G.mapId ⟨op B⟩).hom.toNatTrans.app y₂) ≫
          f.fiber := by
    intro A B y₁ y₂ y₃ e f he
    rcases e with ⟨be, fe⟩
    rcases f with ⟨g, ff⟩
    dsimp only at he
    subst he
    let idB : (⟨op B⟩ : LocallyDiscrete Cᵒᵖ) ⟶ ⟨op B⟩ := 𝟙 _
    have heq_l : (G.map (𝟙 B ≫ g).op.toLoc).toFunctor.obj y₃ =
        (G.map g.op.toLoc).toFunctor.obj y₃ := by
      rw [Category.id_comp]
    change (fe ≫ (G.map idB).toFunctor.map ff ≫
        (G.mapComp g.op.toLoc idB).inv.toNatTrans.app y₃) ≫ eqToHom heq_l =
      (fe ≫ 𝟙 _ ≫ (G.mapId ⟨op B⟩).hom.toNatTrans.app y₂) ≫ ff
    simp only [Category.id_comp, Category.assoc]
    congr 1
    have hcomp_app := G.mapComp_id_right_inv_app g.op.toLoc y₃
    rw [Bicategory.Strict.rightUnitor_eqToIso, eqToIso.inv, PrelaxFunctor.map₂_eqToHom] at hcomp_app
    have hcancel : (G.mapComp g.op.toLoc idB).inv.toNatTrans.app y₃ ≫ eqToHom heq_l =
        (G.mapId ⟨op B⟩).hom.toNatTrans.app ((G.map g.op.toLoc).toFunctor.obj y₃) := by
      rw [hcomp_app, Category.assoc, heqApp, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rw [hcancel]
    exact (G.mapId ⟨op B⟩).hom.toNatTrans.naturality ff
  have hαβ : ∀ (a : LocallyDiscrete Cᵒᵖ) (x : F.obj a), αObj a x ≫ βObj a x = 𝟙 _ := by
    rintro ⟨⟨c⟩⟩ x
    have h1 := hfiber_comp_id (c := c) (ε.hom.app ⟨c, x⟩) (ε.inv.app ⟨c, x⟩)
      (hε ⟨c, x⟩) (hε_inv ⟨c, x⟩)
    rw [← h1]
    have h2 := Pseudofunctor.CoGrothendieck.Hom.congr (ε.hom_inv_id_app ⟨c, x⟩)
    rw [h2]
    change ((G.mapId ⟨op c⟩).inv.toNatTrans.app ((d₁.app ⟨op c⟩).toFunctor.obj x) ≫ eqToHom _) ≫
        eqToHom _ ≫ (G.mapId ⟨op c⟩).hom.toNatTrans.app ((d₁.app ⟨op c⟩).toFunctor.obj x) = _
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact (Cat.Hom.toNatIso (G.mapId ⟨op c⟩)).inv_hom_id_app ((d₁.app ⟨op c⟩).toFunctor.obj x)
  have hβα : ∀ (a : LocallyDiscrete Cᵒᵖ) (x : F.obj a), βObj a x ≫ αObj a x = 𝟙 _ := by
    rintro ⟨⟨c⟩⟩ x
    have h1 := hfiber_comp_id (c := c) (ε.inv.app ⟨c, x⟩) (ε.hom.app ⟨c, x⟩)
      (hε_inv ⟨c, x⟩) (hε ⟨c, x⟩)
    rw [← h1]
    have h2 := Pseudofunctor.CoGrothendieck.Hom.congr (ε.inv_hom_id_app ⟨c, x⟩)
    rw [h2]
    change ((G.mapId ⟨op c⟩).inv.toNatTrans.app ((d₂.app ⟨op c⟩).toFunctor.obj x) ≫ eqToHom _) ≫
        eqToHom _ ≫ (G.mapId ⟨op c⟩).hom.toNatTrans.app ((d₂.app ⟨op c⟩).toFunctor.obj x) = _
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact (Cat.Hom.toNatIso (G.mapId ⟨op c⟩)).inv_hom_id_app ((d₂.app ⟨op c⟩).toFunctor.obj x)
  have hα_nat_fiber : ∀ (a : LocallyDiscrete Cᵒᵖ) {x y : F.obj a} (u : x ⟶ y),
      (d₁.app a).toFunctor.map u ≫ αObj a y = αObj a x ≫ (d₂.app a).toFunctor.map u := by
    rintro ⟨⟨c⟩⟩ x y u
    let φ : (⟨c, x⟩ : F.CoGrothendieck) ⟶ ⟨c, y⟩ :=
      ⟨𝟙 c, u ≫ (F.mapId ⟨op c⟩).inv.toNatTrans.app y⟩
    have hnat := Pseudofunctor.CoGrothendieck.Hom.congr (ε.hom.naturality φ)
    have hmap_fiber : ∀ (d : F ⟶ G),
        ((Pseudofunctor.CoGrothendieck.map d).map φ).fiber ≫
          eqToHom (rfl : (G.map (𝟙 c).op.toLoc).toFunctor.obj ((d.app ⟨op c⟩).toFunctor.obj y) = _) ≫
          (G.mapId ⟨op c⟩).hom.toNatTrans.app ((d.app ⟨op c⟩).toFunctor.obj y) =
          (d.app ⟨op c⟩).toFunctor.map u := by
      intro d
      simp only [Pseudofunctor.CoGrothendieck.map_map_fiber, φ, eqToHom_refl,
        Category.id_comp, CategoryTheory.Functor.map_comp, Category.assoc]
      have hnid := d.naturality_id_hom_app ⟨op c⟩ y
      change (d.app ⟨op c⟩).toFunctor.map u ≫
          (d.app ⟨op c⟩).toFunctor.map ((F.mapId ⟨op c⟩).inv.toNatTrans.app y) ≫
          (d.naturality (𝟙 ⟨op c⟩)).hom.toNatTrans.app y ≫
          (G.mapId ⟨op c⟩).hom.toNatTrans.app ((d.app ⟨op c⟩).toFunctor.obj y) =
        (d.app ⟨op c⟩).toFunctor.map u
      rw [hnid]
      have hF : (F.mapId ⟨op c⟩).inv.toNatTrans.app y ≫ (F.mapId ⟨op c⟩).hom.toNatTrans.app y = 𝟙 y :=
        (Cat.Hom.toNatIso (F.mapId ⟨op c⟩)).inv_hom_id_app y
      have hG : (G.mapId ⟨op c⟩).inv.toNatTrans.app ((d.app ⟨op c⟩).toFunctor.obj y) ≫
          (G.mapId ⟨op c⟩).hom.toNatTrans.app ((d.app ⟨op c⟩).toFunctor.obj y) = 𝟙 _ :=
        (Cat.Hom.toNatIso (G.mapId ⟨op c⟩)).inv_hom_id_app ((d.app ⟨op c⟩).toFunctor.obj y)
      rw [← Category.assoc ((d.app ⟨op c⟩).toFunctor.map ((F.mapId ⟨op c⟩).inv.toNatTrans.app y)),
        ← Category.assoc ((d.app ⟨op c⟩).toFunctor.map ((F.mapId ⟨op c⟩).inv.toNatTrans.app y)),
        ← CategoryTheory.Functor.map_comp, hF, (d.app ⟨op c⟩).toFunctor.map_id y]
      have hid_g : 𝟙 ((d.app ⟨op c⟩).toFunctor.obj y) ≫
          (G.mapId ⟨op c⟩).inv.toNatTrans.app ((d.app ⟨op c⟩).toFunctor.obj y) =
          (G.mapId ⟨op c⟩).inv.toNatTrans.app ((d.app ⟨op c⟩).toFunctor.obj y) :=
        Category.id_comp _
      rw [hid_g, hG]
      exact Category.comp_id _
    have hL := hfiber_comp_id (c := c) ((Pseudofunctor.CoGrothendieck.map d₁).map φ)
      (ε.hom.app ⟨c, y⟩) rfl (hε ⟨c, y⟩)
    have hR := hfiber_comp_id (c := c) (ε.hom.app ⟨c, x⟩)
      ((Pseudofunctor.CoGrothendieck.map d₂).map φ) (hε ⟨c, x⟩) rfl
    rw [hmap_fiber d₁] at hL
    rw [hmap_fiber d₂] at hR
    rw [← hL, ← hR, hnat]
    simp only [Category.assoc, eqToHom_trans_assoc]
  let appIso (a : LocallyDiscrete Cᵒᵖ) : d₁.app a ≅ d₂.app a :=
    Cat.Hom.isoMk (NatIso.ofComponents
      (fun x => ⟨αObj a x, βObj a x, hαβ a x, hβα a x⟩)
      (fun u => hα_nat_fiber a u))
  refine Pseudofunctor.StrongTrans.isoMk appIso (fun {a b} f => ?_)
  apply Cat.Hom₂.ext
  ext x
  cases a with | mk a =>
  cases b with | mk b =>
  cases a with | op A =>
  cases b with | op B =>
  cases f with | mk f =>
  cases f with | op g =>
  let g' : B ⟶ A := g
  let ψ : (⟨B, (F.map g'.op.toLoc).toFunctor.obj x⟩ : F.CoGrothendieck) ⟶ ⟨A, x⟩ := ⟨g', 𝟙 _⟩
  have hnat := Pseudofunctor.CoGrothendieck.Hom.congr (ε.hom.naturality ψ)
  have hLHS : ((Pseudofunctor.CoGrothendieck.map d₁).map ψ ≫ ε.hom.app ⟨A, x⟩).fiber ≫
      eqToHom (by
        have hbase : g' ≫ (ε.hom.app ⟨A, x⟩).base = g' := by
          have h0 : (ε.hom.app ⟨A, x⟩).base = 𝟙 A := hε ⟨A, x⟩
          exact (congrArg (g' ≫ ·) h0).trans (Category.comp_id g')
        change (G.map (g' ≫ (ε.hom.app ⟨A, x⟩).base).op.toLoc).toFunctor.obj
            ((d₂.app ⟨op A⟩).toFunctor.obj x) =
          (G.map g'.op.toLoc).toFunctor.obj ((d₂.app ⟨op A⟩).toFunctor.obj x)
        rw [hbase]) =
      (d₁.naturality g'.op.toLoc).hom.toNatTrans.app x ≫
        (G.map g'.op.toLoc).toFunctor.map (αObj ⟨op A⟩ x) := by
    have h := hfiber_comp_id_right ((Pseudofunctor.CoGrothendieck.map d₁).map ψ)
      (ε.hom.app ⟨A, x⟩) (hε ⟨A, x⟩)
    have hψ₁ : ((Pseudofunctor.CoGrothendieck.map d₁).map ψ).fiber =
        (d₁.naturality g'.op.toLoc).hom.toNatTrans.app x := by
      simp [ψ]
    rw [hψ₁] at h
    exact h
  have hRHS : (ε.hom.app ⟨B, (F.map g'.op.toLoc).toFunctor.obj x⟩ ≫
      (Pseudofunctor.CoGrothendieck.map d₂).map ψ).fiber ≫
      eqToHom (by
        have hbase : (ε.hom.app ⟨B, (F.map g'.op.toLoc).toFunctor.obj x⟩).base ≫ g' = g' := by
          have h0 : (ε.hom.app ⟨B, (F.map g'.op.toLoc).toFunctor.obj x⟩).base = 𝟙 B :=
            hε ⟨B, (F.map g'.op.toLoc).toFunctor.obj x⟩
          exact (congrArg (· ≫ g') h0).trans (Category.id_comp g')
        change (G.map ((ε.hom.app ⟨B, (F.map g'.op.toLoc).toFunctor.obj x⟩).base ≫ g').op.toLoc).toFunctor.obj
            ((d₂.app ⟨op A⟩).toFunctor.obj x) =
          (G.map g'.op.toLoc).toFunctor.obj ((d₂.app ⟨op A⟩).toFunctor.obj x)
        rw [hbase]) =
      αObj ⟨op B⟩ ((F.map g'.op.toLoc).toFunctor.obj x) ≫
        (d₂.naturality g'.op.toLoc).hom.toNatTrans.app x := by
    have h := hfiber_comp_id_left (ε.hom.app ⟨B, (F.map g'.op.toLoc).toFunctor.obj x⟩)
      ((Pseudofunctor.CoGrothendieck.map d₂).map ψ) (hε ⟨B, (F.map g'.op.toLoc).toFunctor.obj x⟩)
    have hψ₂ : ((Pseudofunctor.CoGrothendieck.map d₂).map ψ).fiber =
        (d₂.naturality g'.op.toLoc).hom.toNatTrans.app x := by
      simp [ψ]
    rw [hψ₂] at h
    exact h
  change αObj ⟨op B⟩ ((F.map g'.op.toLoc).toFunctor.obj x) ≫
      (d₂.naturality g'.op.toLoc).hom.toNatTrans.app x =
    (d₁.naturality g'.op.toLoc).hom.toNatTrans.app x ≫
      (G.map g'.op.toLoc).toFunctor.map (αObj ⟨op A⟩ x)
  rw [← hLHS, ← hRHS, hnat]
  simp only [Category.assoc, eqToHom_trans]

section MarkedLineUnique

variable (Y : SmoothProjectiveComplexVariety) (T : Grp (Over (Spec (CommRingCat.of ℂ))))
    (hT : IsSplitTorusOver T) [ModObj T.X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {r : ℕ} (ρ : TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)) ⟶ T)

local notation "Htor" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
local notation "Moduli" => stableMapEquivariantChowStack Y T hT n β ρ
set_option quotPrecheck false in
local notation "MapQuotient" => stackActionQuotient Htor (Moduli).stack (Moduli).action

set_option backward.isDefEq.respectTransparency false in
/-- Any two `StackFiniteLocallyFreeModule` objects satisfying `IsStableMapQuotientMarkedLine`
for the same marking `i` have isomorphic big fppf carriers. -/
theorem isStableMapQuotientMarkedLine_unique (i : Fin n)
    {L₁ L₂ : StackFiniteLocallyFreeModule (MapQuotient).X}
    (h₁ : IsStableMapQuotientMarkedLine Y T hT n β ρ i L₁)
    (h₂ : IsStableMapQuotientMarkedLine Y T hT n β ρ i L₂) :
    Nonempty (L₁.carrier ≅ L₂.carrier) := by
  obtain ⟨hG₁, hS₁, hB₁, d₁, j₁, b₁, curveLine₁, hev₁, hj₁, ⟨e₁⟩, hrep₁, ⟨l₁⟩⟩ :=
    (isStableMapQuotientMarkedLine_iff Y T hT n β ρ i L₁).mp h₁
  obtain ⟨hG₂, hS₂, hB₂, d₂, j₂, b₂, curveLine₂, hev₂, hj₂, ⟨e₂⟩, hrep₂, ⟨l₂⟩⟩ :=
    (isStableMapQuotientMarkedLine_iff Y T hT n β ρ i L₂).mp h₂
  have hAff : IsAffineHom (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))).X.hom :=
    splitTorus_isAffineHom (K := ℂ) r
  have hFlat : Flat (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))).X.hom :=
    splitTorus_flat (K := ℂ) r
  have hLFP : LocallyOfFinitePresentation
      (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))).X.hom :=
    splitTorus_locallyOfFinitePresentation (K := ℂ) r
  obtain ⟨ε, hε⟩ := hev₁.existsIso hev₂
  let η_d : d₁ ≅ d₂ := strongTransIsoOfCoGrothendieckMapIso ε hε
  let abs := (Over.forget (Spec (CommRingCat.of ℂ))).op.toPseudofunctor
  let η_j : j₁ ≅ j₂ := isoOfIsSliceInclusion hj₁ hj₂
  let η_rest : j₁ ≫ abs.whiskerLeft b₁ ≅ j₁ ≫ abs.whiskerLeft b₂ :=
    e₁ ≪≫ η_d ≪≫ e₂.symm ≪≫ Bicategory.whiskerRightIso η_j.symm (abs.whiskerLeft b₂)
  let η_b : b₁ ≅ b₂ := strongTransIsoOfSliceRestriction hj₁ η_rest
  obtain ⟨p_b⟩ := pullback_carrier_iso_of_modification (X := (MapQuotient).X)
    (Y := ⟨markedCurveStack n, hG₁, hS₁⟩) η_b curveLine₂
  obtain ⟨p_c⟩ := isPrestableMarkedCotangentRepresentation_unique i hG₁ hS₁ hrep₁ hrep₂
  let p_c' := stackFiniteLocallyFree_pullbackCarrierIso (W := (MapQuotient).X)
    (Z := ⟨markedCurveStack n, hG₁, hS₁⟩) b₁ p_c
  exact ⟨l₁ ≪≫ p_c' ≪≫ p_b.symm ≪≫ l₂.symm⟩

set_option backward.isDefEq.respectTransparency false in
/-- Pulling back any two `IsStableMapQuotientMarkedLine` modules along a stack morphism `p`
and passing to the small étale site produces isomorphic sheaves of modules. -/
theorem isStableMapQuotientMarkedLine_pullback_toEtale_iso (i : Fin n)
    {W : StackInGroupoids.{0}} (p : StackInGroupoids.Hom W (MapQuotient).X)
    {L₁ L₂ : StackFiniteLocallyFreeModule (MapQuotient).X}
    (h₁ : IsStableMapQuotientMarkedLine Y T hT n β ρ i L₁)
    (h₂ : IsStableMapQuotientMarkedLine Y T hT n β ρ i L₂) :
    Nonempty
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p L₁) ≅
        stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p L₂)) := by
  obtain ⟨e⟩ := isStableMapQuotientMarkedLine_unique Y T hT n β ρ i h₁ h₂
  exact stackFiniteLocallyFree_toEtale_nonempty_iso
    (stackFiniteLocallyFree_pullbackCarrierIso p e)

set_option backward.isDefEq.respectTransparency false in
/-- On any separated finite-type Deligne-Mumford stack over `ℂ` mapping to the quotient stack,
two `IsStableMapQuotientMarkedLine` modules for the same marking induce the same single-step
first Chern operation on rational Chow groups. -/
theorem isStableMapQuotientMarkedLine_firstChernChowOperation_eq (i : Fin n)
    (W : StackOver (Spec (CommRingCat.of ℂ)))
    (hW : IsDeligneMumford W.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack W ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack W)
    (p : StackInGroupoids.Hom W.X (MapQuotient).X)
    {L₁ L₂ : StackFiniteLocallyFreeModule (MapQuotient).X}
    (h₁ : IsStableMapQuotientMarkedLine Y T hT n β ρ i L₁)
    (h₂ : IsStableMapQuotientMarkedLine Y T hT n β ρ i L₂)
    [TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf W.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p L₁))]
    [TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf W.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p L₂))]
    (m : ℤ) :
    firstChernChowOperation W hW
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p L₁)) m =
      firstChernChowOperation W hW
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p L₂)) m := by
  obtain ⟨e⟩ := isStableMapQuotientMarkedLine_pullback_toEtale_iso Y T hT n β ρ i p h₁ h₂
  exact firstChernChowOperation_iso W hW _ _ e m

end MarkedLineUnique

end HodgeAtoms.Stack
