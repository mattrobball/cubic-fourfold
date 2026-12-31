module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.map_comp_cartesianLift
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_restriction_public.totalStackMapCompInv.api

@[expose] public noncomputable section

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι cartesianLift forget map map_comp_eq)

namespace HodgeAtoms.Stack

universe vc uc v u

variable {C : Type uc} [Category.{vc} C]
  {X : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, u}}
  (P : LocallyDiscrete X.CoGrothendieckᵒᵖ ⥤ᵖ Cat.{v, u})

/-- Regard an object of the total stack over a test object as an object of the total category
over the category of elements of the base. -/
abbrev totalStackComparisonObj (e : (totalStack P).CoGrothendieck) : P.CoGrothendieck :=
  ⟨⟨e.base, e.fiber.base⟩, e.fiber.fiber⟩

set_option backward.isDefEq.respectTransparency false in
/-- Combine the vertical part of a total-stack arrow with its horizontal cartesian lift. -/
def totalStackComparisonHom {e e' : (totalStack P).CoGrothendieck} (f : e ⟶ e') :
    totalStackComparisonObj P e ⟶ totalStackComparisonObj P e' :=
  let k := (ι X e.base).map f.fiber.base
  let c := cartesianLift (F := X) e'.fiber.base f.base
  ⟨k ≫ c, f.fiber.fiber ≫ (pbComp k c e'.fiber.fiber).inv⟩

set_option backward.isDefEq.respectTransparency false in
@[blueprint "scalar_total_stack_comparison_laws"]
theorem totalStackComparison_laws :
    (∀ e, totalStackComparisonHom P (𝟙 e) = 𝟙 (totalStackComparisonObj P e)) ∧
    (∀ {a b c : (totalStack P).CoGrothendieck} (f : a ⟶ b) (g : b ⟶ c),
      totalStackComparisonHom P (f ≫ g) =
        totalStackComparisonHom P f ≫ totalStackComparisonHom P g) := by
  constructor
  · intro e
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _
      (ι_mapId_inv_cart e.base e.fiber.base) ?_
    simp only [totalStackComparisonHom, Pseudofunctor.CoGrothendieck.categoryStruct_id_fiber]
    change (totalStackMapIdInv P e.base e.fiber).fiber ≫
        (pbComp ((ι X e.base).map (totalStackMapIdInv P e.base e.fiber).base)
          (cartesianLift (F := X) e.fiber.base (𝟙 e.base)) e.fiber.fiber).inv = _
    simp only [totalStackMapIdInv, pbId, pbEq, pbComp, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
    rfl
  · intro a b c f g
    have hcart :
        (ι X a.base).map
            ((Cat.Hom.toNatIso (X.mapComp g.base.op.toLoc f.base.op.toLoc)).inv.app
              c.fiber.base) ≫
          cartesianLift (F := X) c.fiber.base (f.base ≫ g.base) =
        cartesianLift (F := X) ((X.map g.base.op.toLoc).toFunctor.obj c.fiber.base) f.base ≫
          cartesianLift (F := X) c.fiber.base g.base := by
      have hcomp := cartesianLift_comp_cartesianLift (G := X) (z := c.fiber.base) f.base g.base
        (f.base ≫ g.base) rfl
      erw [Pseudofunctor.mapComp'_eq_mapComp] at hcomp
      exact (ι_map_comp_cartesianLift (G := X) (f.base ≫ g.base)
        ((Cat.Hom.toNatIso (X.mapComp g.base.op.toLoc f.base.op.toLoc)).inv.app
          c.fiber.base)).trans hcomp.symm
    let ci : (totalStackMap P f.base).obj ((totalStackMap P g.base).obj c.fiber) ⟶
        (totalStackMap P (f.base ≫ g.base)).obj c.fiber :=
      { base := (Cat.Hom.toNatIso (X.mapComp g.base.op.toLoc f.base.op.toLoc)).inv.app c.fiber.base
        fiber :=
          (pbComp (cartesianLift (F := X) ((X.map g.base.op.toLoc).toFunctor.obj c.fiber.base) f.base)
              (cartesianLift (F := X) c.fiber.base g.base) c.fiber.fiber).inv ≫
            pbEq hcart.symm c.fiber.fiber ≫
            (pbComp ((ι X a.base).map ((Cat.Hom.toNatIso (X.mapComp g.base.op.toLoc f.base.op.toLoc)).inv.app c.fiber.base))
              (cartesianLift (F := X) c.fiber.base (f.base ≫ g.base)) c.fiber.fiber).hom }
    let fg : a ⟶ c :=
      { base := f.base ≫ g.base
        fiber := f.fiber ≫ (totalStackMap P f.base).map g.fiber ≫ ci }
    have hfg_eq : f ≫ g = fg := by
      have hci : totalStackMapCompInv P g.base f.base c.fiber = ci :=
        totalStackMapCompInv_eq P g.base f.base c.fiber hcart
      change Pseudofunctor.CoGrothendieck.Hom.mk (f.base ≫ g.base)
        (f.fiber ≫ (totalStackMap P f.base).map g.fiber ≫
          totalStackMapCompInv P g.base f.base c.fiber) = fg
      rw [hci]
    rw [hfg_eq]
    have hsq :
        cartesianLift (F := X) b.fiber.base f.base ≫ (ι X b.base).map g.fiber.base =
        (ι X a.base).map ((X.map f.base.op.toLoc).toFunctor.map g.fiber.base) ≫
          cartesianLift (F := X) ((X.map g.base.op.toLoc).toFunctor.obj c.fiber.base) f.base :=
      cartesianLift_comp_ι_map f.base g.fiber.base
    have hbase :
        (totalStackComparisonHom P fg).base =
          (totalStackComparisonHom P f ≫ totalStackComparisonHom P g).base := by
      dsimp only [totalStackComparisonHom]
      change (ι X a.base).map (f.fiber.base ≫
          (X.map f.base.op.toLoc).toFunctor.map g.fiber.base ≫
          (Cat.Hom.toNatIso (X.mapComp g.base.op.toLoc f.base.op.toLoc)).inv.app c.fiber.base) ≫
        cartesianLift (F := X) c.fiber.base (f.base ≫ g.base) = _
      simp only [Functor.map_comp, Category.assoc]
      rw [hcart, ← reassoc_of% hsq]
      simp only [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base, Category.assoc]
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ hbase ?_
    have hpbEq_left : ∀ {u₀ u₁ u₂ : X.CoGrothendieck} {α α' : u₀ ⟶ u₁} (hα : α = α')
        (β : u₁ ⟶ u₂) (p : P.obj ⟨op u₂⟩),
        pbEq hα ((P.map β.op.toLoc).toFunctor.obj p) ≫ (pbComp α' β p).inv =
          (pbComp α β p).inv ≫ pbEq (congrArg (· ≫ β) hα) p := by
      intro u₀ u₁ u₂ α α' hα β p; subst hα; simp [pbEq]
    have hpbEq_right : ∀ {u₀ u₁ u₂ : X.CoGrothendieck} (α : u₀ ⟶ u₁) {β β' : u₁ ⟶ u₂}
        (hβ : β = β') (p : P.obj ⟨op u₂⟩),
        (P.map α.op.toLoc).toFunctor.map (pbEq hβ p) ≫ (pbComp α β' p).inv =
          (pbComp α β p).inv ≫ pbEq (congrArg (α ≫ ·) hβ) p := by
      intro u₀ u₁ u₂ α β β' hβ p; subst hβ; simp [pbEq]
    have hpbComp_nat : ∀ {u₀ u₁ u₂ : X.CoGrothendieck} (α : u₀ ⟶ u₁) (β : u₁ ⟶ u₂)
        {p q : P.obj ⟨op u₂⟩} (ψ : p ⟶ q),
        (pbComp α β p).inv ≫ (P.map (α ≫ β).op.toLoc).toFunctor.map ψ =
          (P.map α.op.toLoc).toFunctor.map ((P.map β.op.toLoc).toFunctor.map ψ) ≫
            (pbComp α β q).inv := by
      intro u₀ u₁ u₂ α β p q ψ
      exact ((Cat.Hom.toNatIso (P.mapComp β.op.toLoc α.op.toLoc)).inv.naturality ψ).symm
    have hpbComp_assoc : ∀ {u₀ u₁ u₂ u₃ : X.CoGrothendieck} (α : u₀ ⟶ u₁) (β : u₁ ⟶ u₂)
        (γ : u₂ ⟶ u₃) (p : P.obj ⟨op u₃⟩),
        (pbComp α β ((P.map γ.op.toLoc).toFunctor.obj p)).inv ≫ (pbComp (α ≫ β) γ p).inv =
          (P.map α.op.toLoc).toFunctor.map (pbComp β γ p).inv ≫
            (pbComp α (β ≫ γ) p).inv ≫ pbEq (Category.assoc α β γ).symm p := by
      intro u₀ u₁ u₂ u₃ α β γ p
      have h := P.mapComp_assoc_right_inv_app γ.op.toLoc β.op.toLoc α.op.toLoc p
      have hass :
          (P.map₂ (α_ γ.op.toLoc β.op.toLoc α.op.toLoc).hom).toNatTrans.app p =
            pbEq (Category.assoc α β γ).symm p := by
        rw [Strict.associator_eqToIso]
        simp [PrelaxFunctor.map₂_eqToHom, pbEq]
      erw [hass] at h
      exact h
    have hpbComp_assoc' : ∀ {u₀ u₁ u₂ u₃ : X.CoGrothendieck} (α : u₀ ⟶ u₁) (β : u₁ ⟶ u₂)
        (γ : u₂ ⟶ u₃) (p : P.obj ⟨op u₃⟩),
        (P.map α.op.toLoc).toFunctor.map (pbComp β γ p).inv ≫ (pbComp α (β ≫ γ) p).inv =
          (pbComp α β ((P.map γ.op.toLoc).toFunctor.obj p)).inv ≫
            (pbComp (α ≫ β) γ p).inv ≫ pbEq (Category.assoc α β γ) p := by
      intro u₀ u₁ u₂ u₃ α β γ p
      rw [reassoc_of% (hpbComp_assoc α β γ p)]
      simp [pbEq]
    have hpbComp_hom_assoc : ∀ {u₀ u₁ u₂ u₃ : X.CoGrothendieck} (α : u₀ ⟶ u₁) (β : u₁ ⟶ u₂)
        (γ : u₂ ⟶ u₃) (p : P.obj ⟨op u₃⟩),
        (P.map α.op.toLoc).toFunctor.map (pbComp β γ p).hom ≫
            (pbComp α β ((P.map γ.op.toLoc).toFunctor.obj p)).inv ≫
            (pbComp (α ≫ β) γ p).inv =
          (pbComp α (β ≫ γ) p).inv ≫ pbEq (Category.assoc α β γ).symm p := by
      intro u₀ u₁ u₂ u₃ α β γ p
      rw [hpbComp_assoc α β γ p, ← Functor.map_comp_assoc, Iso.hom_inv_id,
        CategoryTheory.Functor.map_id, Category.id_comp]
    have hQmapComp : ∀ {S : C} {x y z : X.obj ⟨op S⟩} (u : x ⟶ y) (v : y ⟶ z)
        (p : P.obj ⟨op ⟨S, z⟩⟩),
        ((((ι X S).op.toPseudofunctor.comp P).mapComp v.op.toLoc u.op.toLoc).inv.toNatTrans.app p) =
          (pbComp ((ι X S).map u) ((ι X S).map v) p).inv ≫
            pbEq (Functor.map_comp (ι X S) u v).symm p := by
      intro S x y z u v p
      rw [Pseudofunctor.comp_mapComp]
      simp only [Iso.trans_inv, Cat.Hom₂.comp_app]
      change (pbComp ((ι X S).map u) ((ι X S).map v) p).inv ≫
        (P.map₂ (((ι X S).op.toPseudofunctor.mapComp v.op.toLoc u.op.toLoc).inv)).toNatTrans.app p = _
      congr 1
      have hmap : (((ι X S).op.toPseudofunctor.mapComp v.op.toLoc u.op.toLoc).inv) =
          eqToHom (by
            change ((ι X S).map u ≫ (ι X S).map v).op.toLoc = ((ι X S).map (u ≫ v)).op.toLoc
            rw [Functor.map_comp]) := by
        apply Subsingleton.elim
      rw [hmap, PrelaxFunctor.map₂_eqToHom]
      simp [pbEq]
    let k₁ := (ι X a.base).map f.fiber.base
    let c₁ := cartesianLift (F := X) b.fiber.base f.base
    let k₂ := (ι X b.base).map g.fiber.base
    let c₂ := cartesianLift (F := X) c.fiber.base g.base
    let k₂' := (ι X a.base).map ((X.map f.base.op.toLoc).toFunctor.map g.fiber.base)
    let c₂' := cartesianLift (F := X) ((X.map g.base.op.toLoc).toFunctor.obj c.fiber.base) f.base
    let m := (ι X a.base).map
      ((Cat.Hom.toNatIso (X.mapComp g.base.op.toLoc f.base.op.toLoc)).inv.app c.fiber.base)
    let c₁₂ := cartesianLift (F := X) c.fiber.base (f.base ≫ g.base)
    let p₀ := c.fiber.fiber
    have hinner_eq : c₁ ≫ (k₂ ≫ c₂) = (k₂' ≫ m) ≫ c₁₂ := by
      rw [← Category.assoc, hsq, Category.assoc, ← hcart, Category.assoc]
    have hinner :
        (pbComp c₁ k₂ ((P.map c₂.op.toLoc).toFunctor.obj p₀)).inv ≫
          pbEq hsq ((P.map c₂.op.toLoc).toFunctor.obj p₀) ≫
          (pbComp k₂' c₂' ((P.map c₂.op.toLoc).toFunctor.obj p₀)).hom ≫
          (P.map k₂'.op.toLoc).toFunctor.map (pbComp c₂' c₂ p₀).inv ≫
          (P.map k₂'.op.toLoc).toFunctor.map (pbEq hcart.symm p₀) ≫
          (P.map k₂'.op.toLoc).toFunctor.map (pbComp m c₁₂ p₀).hom ≫
          (pbComp k₂' m ((P.map c₁₂.op.toLoc).toFunctor.obj p₀)).inv ≫
          (pbComp (k₂' ≫ m) c₁₂ p₀).inv =
        (P.map c₁.op.toLoc).toFunctor.map (pbComp k₂ c₂ p₀).inv ≫
          (pbComp c₁ (k₂ ≫ c₂) p₀).inv ≫ pbEq hinner_eq p₀ := by
      rw [hpbComp_hom_assoc k₂' m c₁₂ p₀]
      rw [reassoc_of% (hpbEq_right k₂' hcart.symm p₀)]
      rw [reassoc_of% (hpbComp_assoc' k₂' c₂' c₂ p₀)]
      rw [Iso.hom_inv_id_assoc]
      rw [reassoc_of% (hpbEq_left hsq c₂ p₀)]
      rw [reassoc_of% (hpbComp_assoc c₁ k₂ c₂ p₀)]
      simp [pbEq]
    have hRHS :
        (totalStackComparisonHom P f ≫ totalStackComparisonHom P g).fiber =
          f.fiber.fiber ≫
            (P.map k₁.op.toLoc).toFunctor.map ((P.map c₁.op.toLoc).toFunctor.map g.fiber.fiber) ≫
            (P.map k₁.op.toLoc).toFunctor.map
              ((P.map c₁.op.toLoc).toFunctor.map (pbComp k₂ c₂ p₀).inv) ≫
            (pbComp k₁ c₁ ((P.map (k₂ ≫ c₂).op.toLoc).toFunctor.obj p₀)).inv ≫
            (pbComp (k₁ ≫ c₁) (k₂ ≫ c₂) p₀).inv := by
      change (f.fiber.fiber ≫ (pbComp k₁ c₁ b.fiber.fiber).inv) ≫
        (P.map (k₁ ≫ c₁).op.toLoc).toFunctor.map (g.fiber.fiber ≫ (pbComp k₂ c₂ p₀).inv) ≫
        (pbComp (k₁ ≫ c₁) (k₂ ≫ c₂) p₀).inv = _
      simp only [Functor.map_comp, Category.assoc]
      rw [reassoc_of% (hpbComp_nat k₁ c₁ g.fiber.fiber)]
      erw [reassoc_of% (hpbComp_nat k₁ c₁ (pbComp k₂ c₂ p₀).inv)]
    have hLHS :
        (totalStackComparisonHom P fg).fiber =
          f.fiber.fiber ≫
            (P.map k₁.op.toLoc).toFunctor.map ((P.map c₁.op.toLoc).toFunctor.map g.fiber.fiber) ≫
            (P.map k₁.op.toLoc).toFunctor.map
              ((pbComp c₁ k₂ ((P.map c₂.op.toLoc).toFunctor.obj p₀)).inv ≫
                pbEq hsq ((P.map c₂.op.toLoc).toFunctor.obj p₀) ≫
                (pbComp k₂' c₂' ((P.map c₂.op.toLoc).toFunctor.obj p₀)).hom ≫
                (P.map k₂'.op.toLoc).toFunctor.map (pbComp c₂' c₂ p₀).inv ≫
                (P.map k₂'.op.toLoc).toFunctor.map (pbEq hcart.symm p₀) ≫
                (P.map k₂'.op.toLoc).toFunctor.map (pbComp m c₁₂ p₀).hom ≫
                (pbComp k₂' m ((P.map c₁₂.op.toLoc).toFunctor.obj p₀)).inv) ≫
            (P.map k₁.op.toLoc).toFunctor.map
              (pbEq (Functor.map_comp (ι X a.base)
                ((X.map f.base.op.toLoc).toFunctor.map g.fiber.base)
                ((Cat.Hom.toNatIso (X.mapComp g.base.op.toLoc f.base.op.toLoc)).inv.app
                  c.fiber.base)).symm ((P.map c₁₂.op.toLoc).toFunctor.obj p₀)) ≫
            (pbComp k₁ ((ι X a.base).map
              ((X.map f.base.op.toLoc).toFunctor.map g.fiber.base ≫
                (Cat.Hom.toNatIso (X.mapComp g.base.op.toLoc f.base.op.toLoc)).inv.app
                  c.fiber.base)) ((P.map c₁₂.op.toLoc).toFunctor.obj p₀)).inv ≫
            pbEq (Functor.map_comp (ι X a.base) f.fiber.base
              ((X.map f.base.op.toLoc).toFunctor.map g.fiber.base ≫
                (Cat.Hom.toNatIso (X.mapComp g.base.op.toLoc f.base.op.toLoc)).inv.app
                  c.fiber.base)).symm ((P.map c₁₂.op.toLoc).toFunctor.obj p₀) ≫
            (pbComp ((ι X a.base).map (f.fiber.base ≫
              (X.map f.base.op.toLoc).toFunctor.map g.fiber.base ≫
                (Cat.Hom.toNatIso (X.mapComp g.base.op.toLoc f.base.op.toLoc)).inv.app
                  c.fiber.base)) c₁₂ p₀).inv := by
      change (f.fiber.fiber ≫
        (((ι X a.base).op.toPseudofunctor.comp P).map f.fiber.base.op.toLoc).toFunctor.map
          (((totalStackMap P f.base).map g.fiber).fiber ≫
            (((ι X a.base).op.toPseudofunctor.comp P).map
              ((X.map f.base.op.toLoc).toFunctor.map g.fiber.base).op.toLoc).toFunctor.map
              ci.fiber ≫
            ((((ι X a.base).op.toPseudofunctor.comp P).mapComp
              ((Cat.Hom.toNatIso (X.mapComp g.base.op.toLoc f.base.op.toLoc)).inv.app
                c.fiber.base).op.toLoc
              ((X.map f.base.op.toLoc).toFunctor.map g.fiber.base).op.toLoc).inv.toNatTrans.app _)) ≫
        ((((ι X a.base).op.toPseudofunctor.comp P).mapComp
          (((X.map f.base.op.toLoc).toFunctor.map g.fiber.base ≫
            (Cat.Hom.toNatIso (X.mapComp g.base.op.toLoc f.base.op.toLoc)).inv.app
              c.fiber.base).op.toLoc)
          f.fiber.base.op.toLoc).inv.toNatTrans.app _)) ≫
        (pbComp ((ι X a.base).map (f.fiber.base ≫
          (X.map f.base.op.toLoc).toFunctor.map g.fiber.base ≫
            (Cat.Hom.toNatIso (X.mapComp g.base.op.toLoc f.base.op.toLoc)).inv.app
              c.fiber.base)) c₁₂ p₀).inv = _
      rw [hQmapComp, hQmapComp]
      change (f.fiber.fiber ≫
        (P.map k₁.op.toLoc).toFunctor.map
          ((((P.map c₁.op.toLoc).toFunctor.map g.fiber.fiber ≫
            (pbComp c₁ k₂ ((P.map c₂.op.toLoc).toFunctor.obj p₀)).inv ≫
            pbEq hsq ((P.map c₂.op.toLoc).toFunctor.obj p₀) ≫
            (pbComp k₂' c₂' ((P.map c₂.op.toLoc).toFunctor.obj p₀)).hom) ≫
            (P.map k₂'.op.toLoc).toFunctor.map
              ((pbComp c₂' c₂ p₀).inv ≫ pbEq hcart.symm p₀ ≫ (pbComp m c₁₂ p₀).hom) ≫
            ((pbComp k₂' m ((P.map c₁₂.op.toLoc).toFunctor.obj p₀)).inv ≫
              pbEq (Functor.map_comp (ι X a.base) _ _).symm
                ((P.map c₁₂.op.toLoc).toFunctor.obj p₀)))) ≫
        ((pbComp k₁ _ ((P.map c₁₂.op.toLoc).toFunctor.obj p₀)).inv ≫
          pbEq (Functor.map_comp (ι X a.base) _ _).symm
            ((P.map c₁₂.op.toLoc).toFunctor.obj p₀))) ≫ _ = _
      simp only [Functor.map_comp, Category.assoc]
    rw [hLHS, hRHS]
    simp only [Category.assoc]
    congr 1
    congr 1
    rw [reassoc_of% (hpbEq_right k₁ _ ((P.map c₁₂.op.toLoc).toFunctor.obj p₀))]
    have hEqMerge :
        pbEq (congrArg (k₁ ≫ ·)
          (Functor.map_comp (ι X a.base)
            ((X.map f.base.op.toLoc).toFunctor.map g.fiber.base)
            ((Cat.Hom.toNatIso (X.mapComp g.base.op.toLoc f.base.op.toLoc)).inv.app
              c.fiber.base)).symm) ((P.map c₁₂.op.toLoc).toFunctor.obj p₀) ≫
        pbEq (Functor.map_comp (ι X a.base) f.fiber.base
          ((X.map f.base.op.toLoc).toFunctor.map g.fiber.base ≫
            (Cat.Hom.toNatIso (X.mapComp g.base.op.toLoc f.base.op.toLoc)).inv.app
              c.fiber.base)).symm ((P.map c₁₂.op.toLoc).toFunctor.obj p₀) =
        pbEq (show k₁ ≫ (k₂' ≫ m) =
            (ι X a.base).map (f.fiber.base ≫
              (X.map f.base.op.toLoc).toFunctor.map g.fiber.base ≫
                (Cat.Hom.toNatIso (X.mapComp g.base.op.toLoc f.base.op.toLoc)).inv.app
                  c.fiber.base) by
          simp only [k₁, k₂', m, Functor.map_comp]) ((P.map c₁₂.op.toLoc).toFunctor.obj p₀) := by
      simp [pbEq]
    rw [reassoc_of% hEqMerge]
    rw [hpbEq_left _ c₁₂ p₀]
    rw [reassoc_of% (hpbComp_assoc k₁ (k₂' ≫ m) c₁₂ p₀)]
    rw [← Functor.map_comp_assoc]
    simp only [Category.assoc]
    rw [hinner]
    simp only [Functor.map_comp, Category.assoc]
    rw [reassoc_of% (hpbEq_right k₁ hinner_eq p₀)]
    rw [reassoc_of% (hpbComp_assoc' k₁ c₁ (k₂ ≫ c₂) p₀)]
    simp [pbEq]

end HodgeAtoms.Stack
