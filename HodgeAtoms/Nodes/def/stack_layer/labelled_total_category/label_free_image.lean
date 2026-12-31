module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.fixing_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api

/-!
# Images of labelled arrows after forgetting the labels
-/

public section

open CategoryTheory Opposite
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w w' v₁ u₁ r

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option autoImplicit false

variable {C : Type u₁} [Category.{v₁} C] {S : C} {P : (Over S)ᵒᵖ ⥤ GrpCat.{r}}

local notation "Lab(" P ")" => Grothendieck (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)
local notation "Drop(" P ", " K ")" => (Grothendieck.forget
  (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor.comp K
local notation "Ext(" P ", " B ")" =>
  sliceExtension ((P).singleObjSection.toFunctor.toPseudofunctor.comp B)
local notation "Inc(" P ", " B ")" => labelledTotalInclusion B (P).singleObjSection.toFunctor
local notation "Fgt(" P ", " K ")" =>
  labelledTotalForget (Grothendieck.forget (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) K
local notation "Cmp(" P ", " α "; " i ")" =>
  Pseudofunctor.CoGrothendieck.map i ⋙ sliceExtensionTotalComparison _ ≅
    sliceExtensionTotalComparison _ ⋙ Pseudofunctor.CoGrothendieck.map
      ((P).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α)
local notation "Pt(" P ", " K' ", " V "; " y ")" =>
  Functor.obj Fgt(P, K') (Functor.obj Inc(P, Drop(P, K'))
    (Functor.obj (sliceExtensionTotalComparison _) ⟨V, y⟩))
local notation "F(" a ", " V "; " y ")" =>
  (Pseudofunctor.StrongTrans.app a ⟨op V⟩).toFunctor.obj y

/-- The image of an arrow of the labelled total category under a map `q` to a stack without labels,
after forgetting the labels. -/
@[blueprint "label_free_image"]
noncomputable def labelFreeImage {B : LocallyDiscrete Lab(P) ⥤ᵖ Cat.{w, w'}}
    {K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}
    (q : B ⟶ Drop(P, K)) {t : Ext(P, B) ⟶ Ext(P, Drop(P, K))} (e : Cmp(P, q; t)) {V : C}
    {y y' : (Ext(P, B)).obj ⟨op V⟩}
    (ψ : Inc(P, B).obj ((sliceExtensionTotalComparison _).obj ⟨V, y⟩) ⟶
      Inc(P, B).obj ((sliceExtensionTotalComparison _).obj ⟨V, y'⟩)) :
    Pt(P, K, V; F(t, V; y)) ⟶ Pt(P, K, V; F(t, V; y')) :=
  Fgt(P, K).map (conjugateArrow q e ψ)

/-- The definition of the image without labels. -/
theorem labelFreeImage_eq {B : LocallyDiscrete Lab(P) ⥤ᵖ Cat.{w, w'}}
    {K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}
    (q : B ⟶ Drop(P, K)) {t : Ext(P, B) ⟶ Ext(P, Drop(P, K))} (e : Cmp(P, q; t)) {V : C}
    {y y' : (Ext(P, B)).obj ⟨op V⟩}
    (ψ : Inc(P, B).obj ((sliceExtensionTotalComparison _).obj ⟨V, y⟩) ⟶
      Inc(P, B).obj ((sliceExtensionTotalComparison _).obj ⟨V, y'⟩)) :
    labelFreeImage q e ψ = Fgt(P, K).map (conjugateArrow q e ψ) := by rfl

/-- The image without labels respects composition. -/
theorem labelFreeImage_comp {B : LocallyDiscrete Lab(P) ⥤ᵖ Cat.{w, w'}}
    {K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}
    (q : B ⟶ Drop(P, K)) {t : Ext(P, B) ⟶ Ext(P, Drop(P, K))} (e : Cmp(P, q; t)) {V : C}
    {y y' y'' : (Ext(P, B)).obj ⟨op V⟩}
    (ψ : Inc(P, B).obj ((sliceExtensionTotalComparison _).obj ⟨V, y⟩) ⟶
      Inc(P, B).obj ((sliceExtensionTotalComparison _).obj ⟨V, y'⟩))
    (ψ' : Inc(P, B).obj ((sliceExtensionTotalComparison _).obj ⟨V, y'⟩) ⟶
      Inc(P, B).obj ((sliceExtensionTotalComparison _).obj ⟨V, y''⟩)) :
    labelFreeImage q e ψ ≫ labelFreeImage q e ψ' = labelFreeImage q e (ψ ≫ ψ') :=
  (Fgt(P, K).map_comp _ _).symm.trans (congrArg Fgt(P, K).map (conjugateArrow_comp q e ψ ψ'))

/-- The image without labels of an arrow without a label is its image under the map of stacks. -/
theorem labelFreeImage_map {B : LocallyDiscrete Lab(P) ⥤ᵖ Cat.{w, w'}}
    {K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}
    (q : B ⟶ Drop(P, K)) {t : Ext(P, B) ⟶ Ext(P, Drop(P, K))} (e : Cmp(P, q; t)) {V : C}
    {y y' : (Ext(P, B)).obj ⟨op V⟩}
    (k : (⟨V, y⟩ : (Ext(P, B)).CoGrothendieck) ⟶ ⟨V, y'⟩) :
    labelFreeImage q e (Inc(P, B).map ((sliceExtensionTotalComparison _).map k)) =
      Fgt(P, K).map (Inc(P, Drop(P, K)).map ((sliceExtensionTotalComparison _).map
        ((Pseudofunctor.CoGrothendieck.map t).map k))) := by
  refine congrArg Fgt(P, K).map ?_
  have h : (Pseudofunctor.CoGrothendieck.map t ⋙ sliceExtensionTotalComparison _).map k =
      e.hom.app _ ≫ (sliceExtensionTotalComparison _ ⋙ Pseudofunctor.CoGrothendieck.map
        ((P).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft q)).map k ≫ e.inv.app _ := by
    have h := (congrArg (fun k => k ≫ e.inv.app _) (e.hom.naturality k)).symm.trans
      ((Category.assoc _ _ _).trans ((congrArg (fun k => _ ≫ k) (e.hom_inv_id_app _)).trans
        (Category.comp_id _)))
    exact h.symm.trans (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg Inc(P, Drop(P, K)).map h).symm
  refine Eq.trans ?_ (Inc(P, Drop(P, K)).map_comp _ _).symm
  refine congrArg (fun k => _ ≫ k) ?_
  refine Eq.trans ?_ (Inc(P, Drop(P, K)).map_comp _ _).symm
  exact congrArg (fun k => k ≫ _) (labelledArrowMap_map q ((sliceExtensionTotalComparison _).map k))

/-- The component of a cell between maps to a stack without labels, after forgetting the labels. -/
@[blueprint "label_free_cell"]
noncomputable def labelFreeCell {K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}
    {W : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}} {a b : W ⟶ Ext(P, Drop(P, K))}
    (m : a ≅ b) (V : C) (z : W.obj ⟨op V⟩) :
    Pt(P, K, V; F(a, V; z)) ⟶ Pt(P, K, V; F(b, V; z)) :=
  Fgt(P, K).map (cellTotal Inc(P, Drop(P, K)) m V z)

/-- The definition of the component without labels. -/
theorem labelFreeCell_eq {K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}
    {W : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}} {a b : W ⟶ Ext(P, Drop(P, K))}
    (m : a ≅ b) (V : C) (z : W.obj ⟨op V⟩) :
    labelFreeCell m V z = Fgt(P, K).map (cellTotal Inc(P, Drop(P, K)) m V z) := by rfl

/-- A cell which is natural for given arrows stays natural after forgetting the labels. -/
theorem labelFreeCell_comp_labelFreeImage {B : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}
    {B₁ B₂ : LocallyDiscrete Lab(P) ⥤ᵖ Cat.{w, w'}} {K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}
    {t : sliceExtension B ⟶ Ext(P, B₁)} {i : sliceExtension B ⟶ Ext(P, B₂)}
    (φ : B₁ ⟶ Drop(P, K)) {f : Ext(P, B₁) ⟶ Ext(P, Drop(P, K))} (eᵩ : Cmp(P, φ; f))
    (q : B₂ ⟶ Drop(P, K)) {t' : Ext(P, B₂) ⟶ Ext(P, Drop(P, K))} (e : Cmp(P, q; t'))
    (κ : t ≫ f ≅ i ≫ t') {V : C} {y y' : (sliceExtension B).obj ⟨op V⟩}
    (ζ : Inc(P, B₁).obj ((sliceExtensionTotalComparison _).obj ⟨V, F(t, V; y)⟩) ⟶
      Inc(P, B₁).obj ((sliceExtensionTotalComparison _).obj ⟨V, F(t, V; y')⟩))
    (ξ : Inc(P, B₂).obj ((sliceExtensionTotalComparison _).obj ⟨V, F(i, V; y)⟩) ⟶
      Inc(P, B₂).obj ((sliceExtensionTotalComparison _).obj ⟨V, F(i, V; y')⟩))
    (h : cellTotal Inc(P, Drop(P, K)) κ V y ≫ conjugateArrow q e ξ =
      conjugateArrow φ eᵩ ζ ≫ cellTotal Inc(P, Drop(P, K)) κ V y') :
    (show Pt(P, K, V; F(f, V; F(t, V; y))) ⟶ Pt(P, K, V; F(t', V; F(i, V; y)))
        from labelFreeCell κ V y) ≫ labelFreeImage q e ξ =
      labelFreeImage φ eᵩ ζ ≫
        (show Pt(P, K, V; F(f, V; F(t, V; y'))) ⟶ Pt(P, K, V; F(t', V; F(i, V; y')))
          from labelFreeCell κ V y') :=
  (Fgt(P, K).map_comp _ _).symm.trans ((congrArg Fgt(P, K).map h).trans (Fgt(P, K).map_comp _ _))

end HodgeAtoms.Stack
