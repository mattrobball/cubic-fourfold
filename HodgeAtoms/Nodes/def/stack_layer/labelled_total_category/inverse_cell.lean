module

public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.cells

/-!
# The cell of an inverse from labels

If `t` moves `act` to `pr` with labels, and the labels at the points of `bX` and `rX` are inverse to
each other, then acting on `bX` undoes acting on `rX`.
-/

public section

open CategoryTheory Opposite
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w w' v₁ u₁ r

set_option backward.isDefEq.respectTransparency false

variable {C : Type u₁} [Category.{v₁} C] {S : C} {P : (Over S)ᵒᵖ ⥤ GrpCat.{r}}
  {B : LocallyDiscrete (Grothendieck (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ
    Cat.{w, w'}}
  {Y X₁ : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}}
  {act pr : X₁ ⟶ sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp B)}

/-- If the point `bX` projects to the result of acting on `rX`, and the labels of `t` at `bX` and
`rX` are inverse to each other, then acting on `bX` gives back the projection of `rX`. -/
theorem exists_inverse_cell
    (t : totalAfter (labelledTotalInclusion B P.singleObjSection.toFunctor) act ≅
      totalAfter (labelledTotalInclusion B P.singleObjSection.toFunctor) pr)
    (pt : ∀ (V : C) (z : X₁.obj ⟨op V⟩), P.obj (op (pointTotal pr V z).base))
    (ht : ∀ (V : C) (z : X₁.obj ⟨op V⟩), HasVerticalLabel (x := pointTotal act V z)
      (y := pointTotal pr V z) V (pt V z) (t.hom.app ⟨V, z⟩))
    {bX rX : Y ⟶ X₁}
    {s : Y ⟶ sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp B)}
    (ηr : rX ≫ pr ≅ s) (ηb : bX ≫ pr ≅ rX ≫ act)
    (hinv : ∀ (V : C) (x : Y.obj ⟨op V⟩) (b : Over S)
      (β₁ : b ⟶ (pointTotal pr V ((bX.app ⟨op V⟩).toFunctor.obj x)).base)
      (β₂ : b ⟶ (pointTotal pr V ((rX.app ⟨op V⟩).toFunctor.obj x)).base),
      (Over.forget S).IsHomLift (𝟙 V) β₁ → (Over.forget S).IsHomLift (𝟙 V) β₂ →
      P.map β₁.op (pt V ((bX.app ⟨op V⟩).toFunctor.obj x)) *
        P.map β₂.op (pt V ((rX.app ⟨op V⟩).toFunctor.obj x)) = 1) :
    Nonempty (bX ≫ act ≅ s) := by
  obtain ⟨θb, hb⟩ := exists_natIso_precomp
    (labelledTotalInclusion B P.singleObjSection.toFunctor) t bX
  obtain ⟨θr, hr⟩ := exists_natIso_precomp
    (labelledTotalInclusion B P.singleObjSection.toFunctor) t rX
  obtain ⟨κ, hκ⟩ := exists_natIso_cellTotal
    (labelledTotalInclusion B P.singleObjSection.toFunctor) ηr
  obtain ⟨κ', hκ'⟩ := exists_natIso_cellTotal
    (labelledTotalInclusion B P.singleObjSection.toFunctor) ηb
  have hθ : ∀ (V : C) (x : Y.obj ⟨op V⟩), (θb ≪≫ κ' ≪≫ θr ≪≫ κ).hom.app ⟨V, x⟩ =
      t.hom.app ⟨V, (bX.app ⟨op V⟩).toFunctor.obj x⟩ ≫
        cellTotal (labelledTotalInclusion B P.singleObjSection.toFunctor) ηb V x ≫
        t.hom.app ⟨V, (rX.app ⟨op V⟩).toFunctor.obj x⟩ ≫
        cellTotal (labelledTotalInclusion B P.singleObjSection.toFunctor) ηr V x := fun V x =>
    congrArg₂ (fun k l => k ≫ l) (hb V x)
      (congrArg₂ (fun k l => k ≫ l) (hκ' V x)
        (congrArg₂ (fun k l => k ≫ l) (hr V x) (hκ V x)))
  obtain ⟨τ, -⟩ := exists_cell_of_label_one (a := bX ≫ act) (b := s)
    (θb ≪≫ κ' ≪≫ θr ≪≫ κ) (fun V x => by
      let b := (pointTotal pr V ((bX.app ⟨op V⟩).toFunctor.obj x)).base
      have hb₀ : b.left = V := pointTotal_base_left pr V _
      have ht_r := ht V ((rX.app ⟨op V⟩).toFunctor.obj x)
      have ht_b := ht V ((bX.app ⟨op V⟩).toFunctor.obj x)
      obtain ⟨γ, hγ⟩ : ∃ β : b ⟶ (pointTotal act V ((rX.app ⟨op V⟩).toFunctor.obj x)).base,
        (Over.forget S).IsHomLift (𝟙 V) β := cell_base_vertical ηb V x
      let β₂ : b ⟶ (pointTotal pr V ((rX.app ⟨op V⟩).toFunctor.obj x)).base :=
        γ ≫ labelledArrowBase (t.hom.app ⟨V, (rX.app ⟨op V⟩).toFunctor.obj x⟩)
      have hβ₂ : (Over.forget S).IsHomLift (𝟙 V) β₂ :=
        over_vertical_comp _ _ hγ ((hasVerticalLabel_iff _ _ _).mp ht_r).1
      obtain ⟨β₂', hβ₂', -, -⟩ := over_vertical_exists_inv β₂ hβ₂
      have h₁ := ht_b.pull (𝟙 b) (over_vertical_id hb₀)
      have h₂ := ht_r.pull β₂ hβ₂
      have hq := hasVerticalLabel_cellTotal ηb V x (𝟙 b) (over_vertical_id hb₀)
      have hp := hasVerticalLabel_cellTotal ηr V x β₂' hβ₂'
      have M := h₁.comp (hq.comp (h₂.comp hp))
      have hg := hinv V x b (𝟙 b) β₂ (over_vertical_id hb₀) hβ₂
      rw [one_mul, mul_one, hg] at M
      refine ⟨b, ?_⟩
      rw [hθ V x]
      exact M)
  exact ⟨τ⟩

end HodgeAtoms.Stack
