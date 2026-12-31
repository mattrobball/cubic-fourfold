module

public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.api
public import Mathlib.CategoryTheory.FiberedCategory.HomLift

/-!
# Vertical arrows with a given label

Over a slice category, an arrow of the labelled total category lying over the identity of `V` has
its label in the sections of a presheaf of groups over an object over `V`. The labels of such arrows
are compared along the unique vertical arrows of the slice.
-/

public section

open CategoryTheory Opposite Bicategory
open CategoryTheory.Pseudofunctor

namespace HodgeAtoms.Stack

universe v w v₁ u₁ r

set_option backward.isDefEq.respectTransparency false

variable {C : Type u₁} [Category.{v₁} C] {S : C} {P : (Over S)ᵒᵖ ⥤ GrpCat.{r}}
  {B : LocallyDiscrete (Grothendieck (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{v, w}}
  {x y z : (P.singleObjSection.toFunctor.toPseudofunctor.comp B).CoGrothendieck}

/-- Two arrows of a slice between the same objects lying over the identity are equal. -/
theorem over_vertical_unique {V : C} {a b : Over S} (β β' : a ⟶ b)
    (h : (Over.forget S).IsHomLift (𝟙 V) β) (h' : (Over.forget S).IsHomLift (𝟙 V) β') : β = β' :=
  (Over.forget S).map_injective
    ((IsHomLift.fac' (Over.forget S) (𝟙 V) β).trans (IsHomLift.fac' (Over.forget S) (𝟙 V) β').symm)

theorem over_vertical_comp {V : C} {a b c : Over S} (β : a ⟶ b) (β' : b ⟶ c)
    (h : (Over.forget S).IsHomLift (𝟙 V) β) (h' : (Over.forget S).IsHomLift (𝟙 V) β') :
    (Over.forget S).IsHomLift (𝟙 V) (β ≫ β') :=
  IsHomLift.comp_lift_id_left (Over.forget S) (𝟙 V) β' β

/-- The arrow `φ` lies over the identity of `V`, and its label is the restriction of the section
`g` over `b` along the arrow over the identity of `V`. -/
def HasVerticalLabel (V : C) {b : Over S} (g : P.obj (op b))
    (φ : (labelledTotalInclusion B P.singleObjSection.toFunctor).obj x ⟶
      (labelledTotalInclusion B P.singleObjSection.toFunctor).obj y) : Prop :=
  (Over.forget S).IsHomLift (𝟙 V) (labelledArrowBase φ) ∧
    ∃ β : x.base ⟶ b, (Over.forget S).IsHomLift (𝟙 V) β ∧
      labelledArrowLabel φ = P.map β.op g

theorem hasVerticalLabel_iff (V : C) {b : Over S} (g : P.obj (op b))
    (φ : (labelledTotalInclusion B P.singleObjSection.toFunctor).obj x ⟶
      (labelledTotalInclusion B P.singleObjSection.toFunctor).obj y) :
    HasVerticalLabel V g φ ↔ (Over.forget S).IsHomLift (𝟙 V) (labelledArrowBase φ) ∧
      ∃ β : x.base ⟶ b, (Over.forget S).IsHomLift (𝟙 V) β ∧
        labelledArrowLabel φ = P.map β.op g :=
  Iff.rfl

private theorem map_comp_apply {a b c : Over S} (β : a ⟶ b) (β' : b ⟶ c) (g : P.obj (op c)) :
    P.map (β ≫ β').op g = P.map β.op (P.map β'.op g) :=
  congrArg (fun k => k g) (congrArg GrpCat.Hom.hom (P.map_comp β'.op β.op))

private theorem map_id_apply {a : Over S} (g : P.obj (op a)) : P.map (𝟙 a).op g = g :=
  congrArg (fun k => k g) (congrArg GrpCat.Hom.hom (P.map_id (op a)))

variable {V : C} {b : Over S}

/-- The label of a composite is the product of the labels. -/
theorem HasVerticalLabel.comp {g h : P.obj (op b)}
    {φ : (labelledTotalInclusion B P.singleObjSection.toFunctor).obj x ⟶
      (labelledTotalInclusion B P.singleObjSection.toFunctor).obj y}
    {ψ : (labelledTotalInclusion B P.singleObjSection.toFunctor).obj y ⟶
      (labelledTotalInclusion B P.singleObjSection.toFunctor).obj z}
    (hφ : HasVerticalLabel V g φ) (hψ : HasVerticalLabel V h ψ) :
    HasVerticalLabel V (g * h) (φ ≫ ψ) := by
  obtain ⟨h₁, β, hβ, e₁⟩ := hφ
  obtain ⟨h₂, β', hβ', e₂⟩ := hψ
  refine ⟨?_, β, hβ, ?_⟩
  · rw [labelledArrowBase_comp]
    exact over_vertical_comp _ _ h₁ h₂
  · rw [labelledArrowLabel_comp, e₁, e₂, map_mul, ← map_comp_apply]
    rw [over_vertical_unique (labelledArrowBase φ ≫ β') β (over_vertical_comp _ _ h₁ hβ') hβ]

/-- The image of a vertical arrow has trivial label. -/
theorem HasVerticalLabel.map (f : x ⟶ y) (hf : (Over.forget S).IsHomLift (𝟙 V) f.base)
    (β : x.base ⟶ b) (hβ : (Over.forget S).IsHomLift (𝟙 V) β) :
    HasVerticalLabel V (1 : P.obj (op b))
      ((labelledTotalInclusion B P.singleObjSection.toFunctor).map f) := by
  refine ⟨?_, β, hβ, ?_⟩
  · rw [labelledArrowBase_map]
    exact hf
  · rw [labelledArrowLabel_map, map_one]

/-- Composing with the image of a vertical arrow does not change the label. -/
theorem HasVerticalLabel.comp_map {g : P.obj (op b)}
    {φ : (labelledTotalInclusion B P.singleObjSection.toFunctor).obj x ⟶
      (labelledTotalInclusion B P.singleObjSection.toFunctor).obj y}
    (hφ : HasVerticalLabel V g φ) (f : y ⟶ z) (hf : (Over.forget S).IsHomLift (𝟙 V) f.base) :
    HasVerticalLabel V g (φ ≫ (labelledTotalInclusion B P.singleObjSection.toFunctor).map f) := by
  obtain ⟨h₁, β, hβ, e₁⟩ := hφ
  refine ⟨?_, β, hβ, ?_⟩
  · rw [labelledArrowBase_comp, labelledArrowBase_map]
    exact over_vertical_comp _ _ h₁ hf
  · rw [labelledArrowLabel_comp, labelledArrowLabel_map, map_one, mul_one, e₁]

/-- Composing with the image of a vertical arrow does not change the label. -/
theorem HasVerticalLabel.map_comp {g : P.obj (op b)}
    {ψ : (labelledTotalInclusion B P.singleObjSection.toFunctor).obj y ⟶
      (labelledTotalInclusion B P.singleObjSection.toFunctor).obj z}
    (hψ : HasVerticalLabel V g ψ) (f : x ⟶ y) (hf : (Over.forget S).IsHomLift (𝟙 V) f.base) :
    HasVerticalLabel V g ((labelledTotalInclusion B P.singleObjSection.toFunctor).map f ≫ ψ) := by
  obtain ⟨h₁, β, hβ, e₁⟩ := hψ
  refine ⟨?_, f.base ≫ β, over_vertical_comp _ _ hf hβ, ?_⟩
  · rw [labelledArrowBase_comp, labelledArrowBase_map]
    exact over_vertical_comp _ _ hf h₁
  · rw [labelledArrowLabel_comp, labelledArrowLabel_map, one_mul, labelledArrowBase_map, e₁,
      map_comp_apply]

/-- Labels may be compared over any object over `V`. -/
theorem HasVerticalLabel.of_map {b' : Over S} (β : b' ⟶ b)
    (hβ : (Over.forget S).IsHomLift (𝟙 V) β) {g : P.obj (op b)} {g' : P.obj (op b')}
    (hg : g' = P.map β.op g)
    {φ : (labelledTotalInclusion B P.singleObjSection.toFunctor).obj x ⟶
      (labelledTotalInclusion B P.singleObjSection.toFunctor).obj y}
    (hφ : HasVerticalLabel V g' φ) : HasVerticalLabel V g φ := by
  obtain ⟨h₁, β', hβ', e₁⟩ := hφ
  exact ⟨h₁, β' ≫ β, over_vertical_comp _ _ hβ' hβ, by rw [e₁, hg, map_comp_apply]⟩

/-- A vertical arrow with trivial label comes from a vertical arrow of the restricted total
category. -/
theorem HasVerticalLabel.exists_map_eq
    {φ : (labelledTotalInclusion B P.singleObjSection.toFunctor).obj x ⟶
      (labelledTotalInclusion B P.singleObjSection.toFunctor).obj y}
    (hφ : HasVerticalLabel V (1 : P.obj (op b)) φ) :
    ∃ f : x ⟶ y, (Over.forget S).IsHomLift (𝟙 V) f.base ∧
      (labelledTotalInclusion B P.singleObjSection.toFunctor).map f = φ := by
  obtain ⟨h₁, β, hβ, e₁⟩ := hφ
  obtain ⟨f, hf, hf'⟩ := exists_labelledTotalInclusion_map_eq_of_label φ (e₁.trans (map_one _))
  exact ⟨f, hf ▸ h₁, hf'⟩

/-- The inverse of a vertical arrow has the inverse label. -/
theorem HasVerticalLabel.inv {g : P.obj (op b)}
    {φ : (labelledTotalInclusion B P.singleObjSection.toFunctor).obj x ⟶
      (labelledTotalInclusion B P.singleObjSection.toFunctor).obj y}
    {ψ : (labelledTotalInclusion B P.singleObjSection.toFunctor).obj y ⟶
      (labelledTotalInclusion B P.singleObjSection.toFunctor).obj x}
    (h : φ ≫ ψ = 𝟙 _) (h' : ψ ≫ φ = 𝟙 _) (hφ : HasVerticalLabel V g φ) :
    HasVerticalLabel V g⁻¹ ψ := by
  obtain ⟨h₁, β, hβ, e₁⟩ := hφ
  have hid : ∀ x : (P.singleObjSection.toFunctor.toPseudofunctor.comp B).CoGrothendieck,
      labelledArrowBase (𝟙 ((labelledTotalInclusion B P.singleObjSection.toFunctor).obj x)) =
        𝟙 x.base := fun x =>
    (congrArg labelledArrowBase (CategoryTheory.Functor.map_id _ x).symm).trans
      (labelledArrowBase_map (𝟙 x))
  have hid' : ∀ x : (P.singleObjSection.toFunctor.toPseudofunctor.comp B).CoGrothendieck,
      labelledArrowLabel (𝟙 ((labelledTotalInclusion B P.singleObjSection.toFunctor).obj x)) =
        1 := fun x =>
    (congrArg labelledArrowLabel (CategoryTheory.Functor.map_id _ x).symm).trans
      (labelledArrowLabel_map (𝟙 x))
  have hb : labelledArrowBase φ ≫ labelledArrowBase ψ = 𝟙 x.base :=
    (labelledArrowBase_comp φ ψ).symm.trans ((congrArg labelledArrowBase h).trans (hid x))
  have hb' : labelledArrowBase ψ ≫ labelledArrowBase φ = 𝟙 y.base :=
    (labelledArrowBase_comp ψ φ).symm.trans ((congrArg labelledArrowBase h').trans (hid y))
  have hl : labelledArrowLabel ψ * P.map (labelledArrowBase ψ).op (labelledArrowLabel φ) = 1 :=
    (labelledArrowLabel_comp ψ φ).symm.trans ((congrArg labelledArrowLabel h').trans (hid' y))
  have hv : (Over.forget S).IsHomLift (𝟙 V) (labelledArrowBase ψ) := by
    let e : x.base ≅ y.base := ⟨labelledArrowBase φ, labelledArrowBase ψ, hb, hb'⟩
    have he : (Over.forget S).IsHomLift (𝟙 V) e.hom := h₁
    exact IsHomLift.lift_id_inv (Over.forget S) V e
  refine ⟨hv, labelledArrowBase ψ ≫ β, over_vertical_comp _ _ hv hβ, ?_⟩
  rw [map_inv, map_comp_apply, ← e₁]
  exact eq_inv_of_mul_eq_one_left hl

end HodgeAtoms.Stack
