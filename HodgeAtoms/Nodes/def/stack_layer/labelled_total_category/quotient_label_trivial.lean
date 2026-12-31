module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.quotient_label_cell
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.forget_label.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.quotient_labelled_inertia
import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.label_free_loop
import HodgeAtoms.Nodes.«def».stack_layer.two_cell_of_faithful_total

/-!
# The label cell of the quotient of a stack with trivial action
-/

public section

open CategoryTheory Opposite
open CategoryTheory.Pseudofunctor
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w w' v₁ u₁ r

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option autoImplicit false

variable {C : Type u₁} [Category.{v₁} C] {S : C} {P : (Over S)ᵒᵖ ⥤ GrpCat.{r}}

local notation "Drop(" P ", " K ")" => (Grothendieck.forget
  (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor.comp K
local notation "Inc(" P ", " B ")" => labelledTotalInclusion B (P).singleObjSection.toFunctor
local notation "One(" P ")" => (P).singleObjSection.toFunctor.toPseudofunctor
local notation "Fgt(" P ", " K ")" =>
  labelledTotalForget (Grothendieck.forget (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) K

local notation "Ext(" P ", " B ")" => sliceExtension (One(P).comp B)
local notation "Cmp(" P ", " α "; " i ")" =>
  Pseudofunctor.CoGrothendieck.map i ⋙ sliceExtensionTotalComparison _ ≅
    sliceExtensionTotalComparison _ ⋙ Pseudofunctor.CoGrothendieck.map (One(P).whiskerLeft α)
local notation "F(" a ", " V "; " y ")" =>
  (Pseudofunctor.StrongTrans.app a ⟨op V⟩).toFunctor.obj y

/-- An arrow over an identity is the inclusion of its fibre component. -/
private theorem eq_ι_map {D : Type*} [Category* D] {F : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{w, w'}} {U : D}
    {b b' : F.obj ⟨op U⟩} (k : (⟨U, b⟩ : F.CoGrothendieck) ⟶ ⟨U, b'⟩) (h : k.base = 𝟙 U) (m : b ⟶ b')
    (hm : HEq k.fiber (m ≫ (F.mapId ⟨op U⟩).inv.toNatTrans.app b')) :
    k = (CoGrothendieck.ι F U).map m := by
  obtain ⟨β, φ⟩ := k
  obtain rfl : β = 𝟙 U := h
  exact CoGrothendieck.Hom.ext _ _ rfl ((eq_of_heq hm).trans (Category.comp_id _).symm)

private theorem conj_loop {T : Type*} [Category* T] {a b : T} (E : a ≅ b) (L : b ≅ b) {o : a ⟶ a}
    (h : E.inv ≫ o ≫ E.hom = L.inv) : o ≫ E.hom ≫ L.hom ≫ E.inv = 𝟙 _ := by
  have h₁ : o ≫ E.hom = E.hom ≫ L.inv := (Iso.inv_comp_eq E).1 h
  rw [← Category.assoc, h₁, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id]

/-- Let `q` be a transformation between stacks without labels, given on all labels, over a map `t`. Let
`w₀` be an automorphism of `pr ≫ t` which at a point is inverse to the automorphism given by the label of
the translation, and let `u` be a cell from the projection to the action which undoes the translation
without its label. Then `w₀` followed by `u` satisfies at this point the identity of a label cell. -/
theorem quotientLabelCell_of_labelIso {K₀ K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}
    (q : Drop(P, K₀) ⟶ Drop(P, K)) {t : Ext(P, Drop(P, K₀)) ⟶ Ext(P, Drop(P, K))} (e : Cmp(P, q; t))
    (vertical : ∀ z, (Pseudofunctor.CoGrothendieck.forget _).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison _).obj z).base) (e.hom.app z))
    {W : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}} {act pr : W ⟶ Ext(P, Drop(P, K₀))}
    (tr : totalAfter Inc(P, Drop(P, K₀)) act ≅ totalAfter Inc(P, Drop(P, K₀)) pr)
    (u : pr ≅ act) (w₀ : pr ≫ t ≅ pr ≫ t) (V : C) (z : W.obj ⟨op V⟩)
    (g : P.obj (op (pointTotal pr V z).base))
    (hg : HasVerticalLabel (x := pointTotal act V z) (y := pointTotal pr V z) V g (tr.hom.app ⟨V, z⟩))
    (hu : Fgt(P, K₀).map (fixingArrow tr u V z) = 𝟙 _)
    (hw : HEq (e.inv.app ⟨V, F(pr, V; z)⟩ ≫
          (show (sliceExtensionTotalComparison _).obj ⟨V, F(t, V; F(pr, V; z))⟩ ⟶
              (sliceExtensionTotalComparison _).obj ⟨V, F(t, V; F(pr, V; z))⟩ from
            ((w₀.hom.as.app ⟨op V⟩).toNatTrans.app z).1) ≫ e.hom.app ⟨V, F(pr, V; z)⟩).fiber
        ((trivialActionLabelIso P K₀ K q (pointTotal pr V z).base g (pointTotal pr V z).fiber).inv ≫
          (K.mapId ⟨op (pointTotal pr V z).base⟩).inv.toNatTrans.app _)) :
    Fgt(P, K).map (cellTotal Inc(P, Drop(P, K)) (a := pr ≫ t) (b := act ≫ t)
        (w₀ ≪≫ Bicategory.whiskerRightIso
          (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) u t) V z ≫
      conjugateArrow q e (tr.hom.app ⟨V, z⟩)) = 𝟙 _ := by
  let I := Inc(P, Drop(P, K)) ⋙ Fgt(P, K)
  let y : (Ext(P, Drop(P, K₀))).CoGrothendieck := ⟨V, F(pr, V; z)⟩
  let U := (pointTotal pr V z).base
  let a := (pointTotal pr V z).fiber
  let b : (One(P).comp Drop(P, K)).obj ⟨op U⟩ := ((One(P).whiskerLeft q).app ⟨op U⟩).toFunctor.obj a
  let ψ := fixingArrow tr u V z
  let ω : (sliceExtensionTotalComparison _).obj ⟨V, F(t, V; F(pr, V; z))⟩ ⟶
    (sliceExtensionTotalComparison _).obj ⟨V, F(t, V; F(pr, V; z))⟩ :=
      ((w₀.hom.as.app ⟨op V⟩).toNatTrans.app z).1
  let l : b ≅ b := trivialActionLabelIso P K₀ K q U g a
  let J := CoGrothendieck.ι (One(P).comp Drop(P, K)) U
  have hU : U.left = V := pointTotal_base_left pr V z
  have hloop : Fgt(P, K).map (labelledArrowMap q ψ) = I.map (J.map l.hom) :=
    labelledTotalForget_labelledArrowMap_loop q hU a g ψ (hasVerticalLabel_fixingArrow tr u hg) hu
  have hW : e.inv.app y ≫ ω ≫ e.hom.app y = J.map l.inv := by
    refine eq_ι_map _ ?_ l.inv (hw.trans (heq_of_eq (congrArg (fun k => l.inv ≫ k)
      (mapId_inv_app_dropLabel P K U b).symm)))
    exact over_vertical_unique _ _ (over_vertical_comp _ _ (comparison_inv_base_vertical q e vertical V _)
      (over_vertical_comp _ _ (totalProj_vertical_base _ ((w₀.hom.as.app ⟨op V⟩).toNatTrans.app z).2)
        (comparison_base_vertical q e vertical V _))) (over_vertical_id hU)
  have h₁ : cellTotal Inc(P, Drop(P, K)) (a := pr ≫ t) (b := act ≫ t)
      (w₀ ≪≫ Bicategory.whiskerRightIso
        (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) u t) V z ≫
      conjugateArrow q e (tr.hom.app ⟨V, z⟩) =
      Inc(P, Drop(P, K)).map ω ≫ conjugateArrow q e ψ := by
    refine (congrArg (fun k => k ≫ _) (cellTotal_trans _ w₀ _ V z)).trans ((Category.assoc _ _ _).trans
      (congrArg (fun k => _ ≫ k) ?_))
    exact (congrArg (fun k => k ≫ _) (cellTotal_whiskerRight_eq_conjugateArrow q e u V z)).trans
      (conjugateArrow_comp q e _ _)
  let E := I.mapIso (e.app y)
  let L := I.mapIso (J.mapIso l)
  have h₂ : E.inv ≫ I.map ω ≫ E.hom = L.inv :=
    ((I.map_comp _ _).trans (congrArg (fun k => _ ≫ k) (I.map_comp _ _))).symm.trans (congrArg I.map hW)
  refine (congrArg Fgt(P, K).map h₁).trans (Eq.trans ?_ (conj_loop E L h₂))
  refine (Fgt(P, K).map_comp _ _).trans (congrArg (fun k => _ ≫ k) ?_)
  exact (Fgt(P, K).map_comp _ _).trans (congrArg (fun k => _ ≫ k)
    ((Fgt(P, K).map_comp _ _).trans (congrArg (fun k => k ≫ _) hloop)))

end HodgeAtoms.Stack
