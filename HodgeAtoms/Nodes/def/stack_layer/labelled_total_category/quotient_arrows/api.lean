module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.api
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.forget_label.api
import all HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.api
import all HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.forget_label.api
import all HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category

/-!
# Arrows between the images of points under a quotient map, as labelled arrows
-/

public section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w w' v₁ u₁ r

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option autoImplicit false

variable {C : Type u₁} [Category.{v₁} C] {P : Cᵒᵖ ⥤ GrpCat.{r}}

local notation "Lab(" P ")" => Grothendieck (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)
local notation "Drop(" P ", " K ")" => (Grothendieck.forget
  (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor.comp K
local notation "Inc(" P ", " B ")" => labelledTotalInclusion B (P).singleObjSection.toFunctor
local notation "Fgt(" P ", " K ")" =>
  labelledTotalForget (Grothendieck.forget (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) K
local notation "Pt(" P ", " U ")" => (P).singleObjSection.toFunctor.obj (op U)

variable {B : LocallyDiscrete Lab(P) ⥤ᵖ Cat.{w, w'}} {K : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, w'}}

/-- An arrow of the labelled total category over the identity is given by its label and an arrow of the
fibre to the translate. -/
private theorem exists_labelledArrow_eq {U : C} {a b : B.obj ⟨Pt(P, U)⟩}
    (ψ : Inc(P, B).obj ⟨U, a⟩ ⟶ Inc(P, B).obj ⟨U, b⟩) (h : labelledArrowBase ψ = 𝟙 U) :
    ∃ (g : P.obj (op U)) (v : a ⟶ (B.map (singleObjSectionLabel (op U) g).toLoc).toFunctor.obj b),
      ψ = ⟨(singleObjSectionLabel (op U) g).op, v⟩ := by
  obtain ⟨c, v⟩ := ψ
  obtain ⟨⟨c₀, c₁⟩, rfl⟩ : ∃ d, Quiver.Hom.op d = c := ⟨Quiver.Hom.unop c, rfl⟩
  obtain rfl : c₀ = 𝟙 (op U) := Quiver.Hom.unop_inj h
  exact ⟨c₁, v, rfl⟩

/-- The image, after forgetting labels, of the arrow given by a label and an arrow to the translate. -/
private theorem forget_labelledArrowMap_mk (q : B ⟶ Drop(P, K)) {U : C} {a b : B.obj ⟨Pt(P, U)⟩}
    (g : P.obj (op U)) (v : a ⟶ (B.map (singleObjSectionLabel (op U) g).toLoc).toFunctor.obj b) :
    Fgt(P, K).map (labelledArrowMap q (x := ⟨U, a⟩) (y := ⟨U, b⟩)
        ⟨(singleObjSectionLabel (op U) g).op, v⟩) =
      ⟨(𝟙 (op U)).op, (q.app ⟨Pt(P, U)⟩).toFunctor.map v ≫
        (q.naturality (singleObjSectionLabel (op U) g).toLoc).hom.toNatTrans.app b⟩ := by
  rfl

/-- Suppose that, for two points `a` and `b` over `U`, the arrows from `q a` to `q b` are the images of
the pairs of a label `g` and an arrow from `a` to the translate of `b`, each of exactly one pair. Then every
arrow with trivial label between their images over the identity is, after forgetting labels, the image of
exactly one labelled arrow over the identity. -/
theorem existsUnique_labelledArrow (q : B ⟶ Drop(P, K)) {U : C} {a b : B.obj ⟨Pt(P, U)⟩}
    (bij : Function.Bijective (fun v : Σ g : P.obj (op U),
        a ⟶ (B.map (singleObjSectionLabel (op U) g).toLoc).toFunctor.obj b =>
      (show (q.app ⟨Pt(P, U)⟩).toFunctor.obj a ⟶ (q.app ⟨Pt(P, U)⟩).toFunctor.obj b from
        (q.app ⟨Pt(P, U)⟩).toFunctor.map v.2 ≫
          (q.naturality (singleObjSectionLabel (op U) v.1).toLoc).hom.toNatTrans.app b ≫
            (K.mapId ⟨op U⟩).hom.toNatTrans.app ((q.app ⟨Pt(P, U)⟩).toFunctor.obj b))))
    (f : (Pseudofunctor.CoGrothendieck.map
        ((P).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft q)).obj ⟨U, a⟩ ⟶
      (Pseudofunctor.CoGrothendieck.map
        ((P).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft q)).obj ⟨U, b⟩)
    (hf : f.base = 𝟙 U) :
    ∃! ψ : Inc(P, B).obj ⟨U, a⟩ ⟶ Inc(P, B).obj ⟨U, b⟩,
      labelledArrowBase ψ = 𝟙 U ∧
        Fgt(P, K).map (labelledArrowMap q ψ) = Fgt(P, K).map (Inc(P, Drop(P, K)).map f) := by
  have hφ : (Fgt(P, K).map (Inc(P, Drop(P, K)).map f)).base.unop.unop = 𝟙 U := hf
  generalize Fgt(P, K).map (Inc(P, Drop(P, K)).map f) = φ at hφ ⊢
  obtain ⟨c, k⟩ := φ
  obtain rfl : c = (𝟙 (op U)).op := Quiver.Hom.unop_inj (Quiver.Hom.unop_inj hφ)
  let n := (K.mapId ⟨op U⟩).hom.toNatTrans.app (show K.obj ⟨op U⟩ from (q.app ⟨Pt(P, U)⟩).toFunctor.obj b)
  let n' := (K.mapId ⟨op U⟩).inv.toNatTrans.app (show K.obj ⟨op U⟩ from (q.app ⟨Pt(P, U)⟩).toFunctor.obj b)
  have hn : n ≫ n' = 𝟙 _ := by
    simp only [n, n', ← Cat.Hom₂.comp_app, Iso.hom_inv_id, Cat.Hom₂.id_app]
  have cancel : ∀ {X : K.obj ⟨op U⟩} (s s' : X ⟶ (K.map (𝟙 (⟨op U⟩ : LocallyDiscrete Cᵒᵖ))).toFunctor.obj
      (show K.obj ⟨op U⟩ from (q.app ⟨Pt(P, U)⟩).toFunctor.obj b)), s ≫ n = s' ≫ n → s = s' := by
    intro X s s' h
    have h' := congrArg (fun k => k ≫ n') h
    simpa only [Category.assoc, hn, Category.comp_id] using h'
  obtain ⟨⟨g, v⟩, hv⟩ := bij.surjective ((show (q.app ⟨Pt(P, U)⟩).toFunctor.obj a ⟶
    (K.map (𝟙 (⟨op U⟩ : LocallyDiscrete Cᵒᵖ))).toFunctor.obj
      (show K.obj ⟨op U⟩ from (q.app ⟨Pt(P, U)⟩).toFunctor.obj b) from k) ≫ n)
  have hv' : (q.app ⟨Pt(P, U)⟩).toFunctor.map v ≫
      (q.naturality (singleObjSectionLabel (op U) g).toLoc).hom.toNatTrans.app b = k :=
    cancel _ _ ((Category.assoc _ _ _).trans hv)
  refine ⟨⟨(singleObjSectionLabel (op U) g).op, v⟩, ⟨rfl, ?_⟩, ?_⟩
  · refine (forget_labelledArrowMap_mk q g v).trans ?_
    rw [hv']
  · rintro ψ ⟨h, h'⟩
    obtain ⟨g', w, rfl⟩ := exists_labelledArrow_eq ψ h
    have h₁ := (forget_labelledArrowMap_mk q g' w).symm.trans h'
    have h₂ : (q.app ⟨Pt(P, U)⟩).toFunctor.map w ≫
        (q.naturality (singleObjSectionLabel (op U) g').toLoc).hom.toNatTrans.app b = k :=
      (Pseudofunctor.CoGrothendieck.Hom.congr h₁).trans (Category.comp_id _)
    have h₃ : (⟨g', w⟩ : Σ g : P.obj (op U),
        a ⟶ (B.map (singleObjSectionLabel (op U) g).toLoc).toFunctor.obj b) = ⟨g, v⟩ := by
      refine bij.injective (Eq.trans ?_ hv.symm)
      exact (Category.assoc _ _ _).symm.trans (congrArg (fun k => k ≫ n) h₂)
    cases h₃
    rfl

end HodgeAtoms.Stack
