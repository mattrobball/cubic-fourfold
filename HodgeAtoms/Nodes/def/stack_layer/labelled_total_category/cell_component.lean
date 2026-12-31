module

public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.fibre_arrows.api
public import Mathlib.CategoryTheory.FiberedCategory.HomLift

/-!
# The components of an equivariance cell

An arrow between two objects of the restricted total category is the composite `u`, labelled
naturality of `α`, action on `v`, if and only if it satisfies the corresponding identity with the
arrows with label `g` in the labelled total category.
-/

public section

open CategoryTheory Opposite Bicategory
open CategoryTheory.Pseudofunctor
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe v w v₁ u₁ r

set_option backward.isDefEq.respectTransparency false

/-- An arrow over the identity comes from an arrow of the fibre. -/
private theorem exists_ι_map_eq {C : Type u₁} [Category.{v₁} C]
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, w}} {U : C} {x y : F.obj ⟨op U⟩}
    (f : (⟨U, x⟩ : F.CoGrothendieck) ⟶ ⟨U, y⟩)
    (hf : (CoGrothendieck.forget F).IsHomLift (𝟙 U) f) :
    ∃ u : x ⟶ y, (CoGrothendieck.ι F U).map u = f := by
  have hb : f.base = 𝟙 U := by
    have h : f.base = eqToHom rfl ≫ 𝟙 U ≫ eqToHom rfl :=
      IsHomLift.fac' (CoGrothendieck.forget F) (𝟙 U) f
    rw [h]
    simp
  obtain ⟨f₀, f₁⟩ := f
  obtain rfl : f₀ = 𝟙 U := hb
  refine ⟨f₁ ≫ (F.mapId ⟨op U⟩).hom.toNatTrans.app y, ?_⟩
  refine CoGrothendieck.Hom.ext _ _ rfl ?_
  refine Eq.trans ?_ (Category.comp_id _).symm
  refine (Category.assoc _ _ _).trans ?_
  have h : (F.mapId ⟨op U⟩).hom.toNatTrans.app y ≫ (F.mapId ⟨op U⟩).inv.toNatTrans.app y =
      𝟙 _ := by
    rw [← Cat.Hom₂.comp_app, Iso.hom_inv_id, Cat.Hom₂.id_app]
  exact (congrArg (fun k => f₁ ≫ k) h).trans (Category.comp_id _)

variable {C : Type u₁} [Category.{v₁} C] {P : Cᵒᵖ ⥤ GrpCat.{r}}
  {B B' : LocallyDiscrete (Grothendieck (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ
    Cat.{v, w}} (α : B ⟶ B')

/-- The value of a cell at a point is `u`, followed by the labelled naturality of `α`, followed by
the action on `v`, exactly if it satisfies the identity with the arrows with label `g`. -/
theorem cellComponent_iff {U : C} (g : P.obj (op U))
    (b : B.obj ⟨P.singleObjSection.toFunctor.obj (op U)⟩)
    {W₀ : (P.singleObjSection.toFunctor.toPseudofunctor.comp B).CoGrothendieck}
    (h₀ : W₀ = ⟨U, (B.map (singleObjSectionLabel (op U) g).toLoc).toFunctor.obj b⟩)
    {W₁ W₂ W₃ : (P.singleObjSection.toFunctor.toPseudofunctor.comp B').CoGrothendieck}
    (e₁ : W₁ ⟶ (CoGrothendieck.map
      (P.singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α)).obj W₀)
    (h₁ : (CoGrothendieck.forget _).IsHomLift (𝟙 W₀.base) e₁)
    (e₂ : (CoGrothendieck.map
      (P.singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α)).obj ⟨U, b⟩ ⟶ W₂)
    (h₂ : (CoGrothendieck.forget _).IsHomLift (𝟙 U) e₂)
    (g' : P.obj (op W₂.base)) (hg : HEq g' g)
    (h₃ : W₃ = ⟨W₂.base, (B'.map (singleObjSectionLabel (op W₂.base) g').toLoc).toFunctor.obj
      W₂.fiber⟩) (κ : W₁ ⟶ W₃) :
    (∃ (c d : B'.obj ⟨P.singleObjSection.toFunctor.obj (op U)⟩) (_ : HEq c W₁.fiber)
        (_ : HEq d W₂.fiber)
        (u : c ⟶ (α.app ⟨P.singleObjSection.toFunctor.obj (op U)⟩).toFunctor.obj
          ((B.map (singleObjSectionLabel (op U) g).toLoc).toFunctor.obj b))
        (v : (α.app ⟨P.singleObjSection.toFunctor.obj (op U)⟩).toFunctor.obj b ⟶ d),
      HEq ((CoGrothendieck.ι (P.singleObjSection.toFunctor.toPseudofunctor.comp B') U).map u) e₁ ∧
      HEq ((CoGrothendieck.ι (P.singleObjSection.toFunctor.toPseudofunctor.comp B') U).map v) e₂ ∧
      HEq κ ((CoGrothendieck.ι (P.singleObjSection.toFunctor.toPseudofunctor.comp B') U).map
        (u ≫ (α.naturality (singleObjSectionLabel (op U) g).toLoc).hom.toNatTrans.app b ≫
          (B'.map (singleObjSectionLabel (op U) g).toLoc).toFunctor.map v))) ↔
    (labelledTotalInclusion B' P.singleObjSection.toFunctor).map κ ≫
        (labelledTotalInclusion B' P.singleObjSection.toFunctor).map (eqToHom h₃) ≫
          labelArrow B' g' W₂.fiber =
      (labelledTotalInclusion B' P.singleObjSection.toFunctor).map e₁ ≫
        labelledArrowMap α ((labelledTotalInclusion B P.singleObjSection.toFunctor).map
          (eqToHom h₀) ≫ labelArrow B g b) ≫
        (labelledTotalInclusion B' P.singleObjSection.toFunctor).map e₂ := by
  subst h₀
  obtain ⟨U₁, c₁⟩ := W₁
  obtain ⟨U₂, d₂⟩ := W₂
  have hU₁ : U₁ = U := IsHomLift.domain_eq (CoGrothendieck.forget _) (𝟙 U) e₁
  have hU₂ : U₂ = U := IsHomLift.codomain_eq (CoGrothendieck.forget _) (𝟙 U) e₂
  subst hU₁
  subst hU₂
  obtain rfl := eq_of_heq hg
  subst h₃
  obtain ⟨u₁, rfl⟩ := exists_ι_map_eq e₁ h₁
  obtain ⟨v₁, rfl⟩ := exists_ι_map_eq e₂ h₂
  have hl := labelArrow_naturality α g' b u₁ v₁
  have hid : ∀ (B₀ : LocallyDiscrete (Grothendieck (P ⋙ forget₂ GrpCat MonCat ⋙
      MonCat.toCat)) ⥤ᵖ Cat.{v, w}) (d₀ : B₀.obj ⟨P.singleObjSection.toFunctor.obj (op U₂)⟩),
      (labelledTotalInclusion B₀ P.singleObjSection.toFunctor).map (𝟙 _) ≫ labelArrow B₀ g' d₀ =
        labelArrow B₀ g' d₀ := fun B₀ d₀ =>
    (congrArg (fun k => k ≫ _) (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp _)
  rw [eqToHom_refl, eqToHom_refl, hid B b]
  have hid' := hid B' d₂
  constructor
  · rintro ⟨c, d, hc, hd, u, v, hu, hv, hκ⟩
    obtain rfl := eq_of_heq hc
    obtain rfl := eq_of_heq hd
    have hu' := eq_of_heq hu
    have hv' := eq_of_heq hv
    have hκ' := eq_of_heq hκ
    subst hκ'
    rw [← hu', ← hv']
    exact (congrArg (fun k => _ ≫ k) hid').trans (labelArrow_naturality α g' b u v)
  · intro h
    refine ⟨c₁, d₂, HEq.rfl, HEq.rfl, u₁, v₁, HEq.rfl, HEq.rfl, heq_of_eq ?_⟩
    have hi := isIso_labelArrow B' g' d₂
    refine (labelledTotalInclusion B' P.singleObjSection.toFunctor).map_injective ?_
    refine (cancel_mono (labelArrow B' g' d₂)).mp ?_
    exact ((congrArg (fun k => _ ≫ k) hid').symm.trans h).trans hl.symm

end HodgeAtoms.Stack
