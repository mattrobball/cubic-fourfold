module

public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.api
import all HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.api
import all HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category

/-!
# Arrows of a fibre and the arrow with a given label

In the labelled total category, the arrow with label `g` from `g · x` to `x` is composed with
arrows of one fibre. For a strong transformation `α` this gives the formula for the labelled
naturality of `α`.
-/

public section

open CategoryTheory Opposite Bicategory
open CategoryTheory.Pseudofunctor
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe v w v₁ u₁ r

set_option backward.isDefEq.respectTransparency false

section General

variable {C : Type u₁} [Category.{v₁} C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, w}}

/-- An arrow of a fibre followed by an arrow with fibre component `f`. -/
private theorem ι_map_comp_mk {U : C} {x x' : F.obj ⟨op U⟩} (u : x' ⟶ x) {y : F.CoGrothendieck}
    (g : U ⟶ y.base) (f : x ⟶ (F.map g.op.toLoc).toFunctor.obj y.fiber) :
    ((CoGrothendieck.ι F U).map u : (⟨U, x'⟩ : F.CoGrothendieck) ⟶ ⟨U, x⟩) ≫
        (⟨g, f⟩ : (⟨U, x⟩ : F.CoGrothendieck) ⟶ y) = ⟨g, u ≫ f⟩ := by
  refine CoGrothendieck.Hom.ext _ _ (Category.id_comp g) ?_
  have h := CoGrothendieck.Hom.congr
    (Category.id_comp (⟨g, f⟩ : (⟨U, x⟩ : F.CoGrothendieck) ⟶ y))
  refine (Category.assoc _ _ _).trans ?_
  exact (congrArg (fun k => u ≫ k) h).trans (Category.assoc _ _ _).symm

/-- An arrow with fibre component `f` followed by an arrow of a fibre. -/
private theorem mk_comp_ι_map {x : F.CoGrothendieck} {U : C} {y y' : F.obj ⟨op U⟩} (v : y ⟶ y')
    (g : x.base ⟶ U) (f : x.fiber ⟶ (F.map g.op.toLoc).toFunctor.obj y) :
    (⟨g, f⟩ : x ⟶ (⟨U, y⟩ : F.CoGrothendieck)) ≫
        ((CoGrothendieck.ι F U).map v : (⟨U, y⟩ : F.CoGrothendieck) ⟶ ⟨U, y'⟩) =
      ⟨g, f ≫ (F.map g.op.toLoc).toFunctor.map v⟩ := by
  refine CoGrothendieck.Hom.ext _ _ (Category.comp_id g) ?_
  have h := CoGrothendieck.Hom.congr (Category.comp_id
    (⟨g, f ≫ (F.map g.op.toLoc).toFunctor.map v⟩ : x ⟶ (⟨U, y'⟩ : F.CoGrothendieck)))
  refine Eq.trans ?_ h
  have h' : (F.map g.op.toLoc).toFunctor.map (v ≫ (F.mapId ⟨op U⟩).inv.toNatTrans.app y') =
      (F.map g.op.toLoc).toFunctor.map v ≫
        (F.map g.op.toLoc).toFunctor.map ((F.mapId ⟨op U⟩).inv.toNatTrans.app y') :=
    (F.map g.op.toLoc).toFunctor.map_comp _ _
  refine (congrArg (fun k => f ≫ k ≫ _) h').trans ?_
  exact (congrArg (fun k => f ≫ k) (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm

end General

variable {C : Type u₁} [Category.{v₁} C] {P : Cᵒᵖ ⥤ GrpCat.{r}}

section Label

variable (B : LocallyDiscrete (Grothendieck (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ
  Cat.{v, w})

/-- The inclusion on an arrow of a fibre. -/
private theorem labelledTotalInclusion_map_ι {U : C}
    {x x' : B.obj ⟨P.singleObjSection.toFunctor.obj (op U)⟩} (u : x' ⟶ x) :
    (labelledTotalInclusion B P.singleObjSection.toFunctor).map
        ((CoGrothendieck.ι (P.singleObjSection.toFunctor.toPseudofunctor.comp B) U).map u) =
      (CoGrothendieck.ι ((unopUnop _).toPseudofunctor.comp B)
        (op (P.singleObjSection.toFunctor.obj (op U)))).map u := by
  refine CoGrothendieck.Hom.ext _ _
    (congrArg Quiver.Hom.op (P.singleObjSection.toFunctor.map_id (op U))) ?_
  have h := CoGrothendieck.Hom.congr ((labelledTotalInclusion B
    P.singleObjSection.toFunctor).map_id (⟨U, x⟩ :
      (P.singleObjSection.toFunctor.toPseudofunctor.comp B).CoGrothendieck))
  exact (congrArg (fun k => u ≫ k) h).trans (Category.assoc _ _ _).symm

/-- The arrow with label `g` from the translate of `x` by `g` to `x`. -/
def labelArrow {U : C} (g : P.obj (op U))
    (x : B.obj ⟨P.singleObjSection.toFunctor.obj (op U)⟩) :
    (labelledTotalInclusion B P.singleObjSection.toFunctor).obj
        ⟨U, (B.map (singleObjSectionLabel (op U) g).toLoc).toFunctor.obj x⟩ ⟶
      (labelledTotalInclusion B P.singleObjSection.toFunctor).obj ⟨U, x⟩ :=
  ⟨(singleObjSectionLabel (op U) g).op, 𝟙 _⟩

/-- The arrow with a given label is invertible. -/
theorem isIso_labelArrow {U : C} (g : P.obj (op U))
    (x : B.obj ⟨P.singleObjSection.toFunctor.obj (op U)⟩) : IsIso (labelArrow B g x) :=
  haveI := isIso_singleObjSectionLabel (op U) g
  isIso_of_cartesian ((unopUnop _).toPseudofunctor.comp B) (singleObjSectionLabel (op U) g).op x

end Label

variable {B B' : LocallyDiscrete (Grothendieck (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ
  Cat.{v, w}} (α : B ⟶ B')

/-- The labelled naturality of `α`: the component of `α` at the endomorphism with label `g`,
between two arrows `u`, `v` of the fibre, is the image under `α` of the arrow with label `g`. -/
theorem labelArrow_naturality {U : C} (g : P.obj (op U))
    (b : B.obj ⟨P.singleObjSection.toFunctor.obj (op U)⟩)
    {c d : B'.obj ⟨P.singleObjSection.toFunctor.obj (op U)⟩}
    (u : c ⟶ (α.app ⟨P.singleObjSection.toFunctor.obj (op U)⟩).toFunctor.obj
      ((B.map (singleObjSectionLabel (op U) g).toLoc).toFunctor.obj b))
    (v : (α.app ⟨P.singleObjSection.toFunctor.obj (op U)⟩).toFunctor.obj b ⟶ d) :
    (labelledTotalInclusion B' P.singleObjSection.toFunctor).map
        ((CoGrothendieck.ι (P.singleObjSection.toFunctor.toPseudofunctor.comp B') U).map
          (u ≫ (α.naturality (singleObjSectionLabel (op U) g).toLoc).hom.toNatTrans.app b ≫
            (B'.map (singleObjSectionLabel (op U) g).toLoc).toFunctor.map v)) ≫
      labelArrow B' g d =
    (labelledTotalInclusion B' P.singleObjSection.toFunctor).map
        ((CoGrothendieck.ι (P.singleObjSection.toFunctor.toPseudofunctor.comp B') U).map u) ≫
      labelledArrowMap α (labelArrow B g b) ≫
      (labelledTotalInclusion B' P.singleObjSection.toFunctor).map
        ((CoGrothendieck.ι (P.singleObjSection.toFunctor.toPseudofunctor.comp B') U).map v) := by
  have h₁ := labelledTotalInclusion_map_ι B' (u ≫
    (α.naturality (singleObjSectionLabel (op U) g).toLoc).hom.toNatTrans.app b ≫
      (B'.map (singleObjSectionLabel (op U) g).toLoc).toFunctor.map v)
  have h₂ := labelledTotalInclusion_map_ι B' u
  have h₃ := labelledTotalInclusion_map_ι B' v
  have hα : labelledArrowMap α (labelArrow B g b) =
      ⟨(singleObjSectionLabel (op U) g).op,
        (α.naturality (singleObjSectionLabel (op U) g).toLoc).hom.toNatTrans.app b⟩ := by
    refine CoGrothendieck.Hom.ext _ _ rfl ?_
    refine Eq.trans ?_ (Category.comp_id _).symm
    refine Eq.trans ?_ (Category.id_comp _)
    exact congrArg (fun k => k ≫ (α.naturality
      (singleObjSectionLabel (op U) g).toLoc).hom.toNatTrans.app b)
        ((α.app ⟨P.singleObjSection.toFunctor.obj (op U)⟩).toFunctor.map_id _)
  rw [h₁, h₂, h₃, hα]
  let q := op (P.singleObjSection.toFunctor.obj (op U))
  let ℓ : q ⟶ q := (singleObjSectionLabel (op U) g).op
  let L := (unopUnop (Grothendieck (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor.comp B'
  let n := (α.naturality (singleObjSectionLabel (op U) g).toLoc).hom.toNatTrans.app b
  let v' := (B'.map (singleObjSectionLabel (op U) g).toLoc).toFunctor.map v
  have h₄ := mk_comp_ι_map (F := L) (U := q) (x := ⟨q, _⟩) v ℓ n
  have h₅ := ι_map_comp_mk (F := L) (U := q) u (y := ⟨q, d⟩) ℓ (n ≫ v')
  have h₆ := ι_map_comp_mk (F := L) (U := q) (u ≫ n ≫ v') (y := ⟨q, d⟩) ℓ (𝟙 _)
  refine h₆.trans ?_
  refine Eq.trans ?_ (congrArg (fun k => (CoGrothendieck.ι L q).map u ≫ k) h₄).symm
  refine Eq.trans ?_ h₅.symm
  exact congrArg (fun k => (⟨ℓ, k⟩ : CoGrothendieck.Hom (F := L) ⟨q, _⟩ ⟨q, d⟩))
    (Category.comp_id _)

end HodgeAtoms.Stack
