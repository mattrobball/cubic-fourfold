module

public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.equivariance_cell
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.forget_label.api
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.total_category
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api

/-!
# The fixing cell of an equivariant map from a trivial action

For a trivial action on the source, the equivariance cell preceded by the comparison of the
projection with the action is the image of an automorphism of the points of the source in the
labelled total category. Its label is the group component, and without the label it is the identity.
So it is trivial on unit points and multiplicative.
-/

public section

open CategoryTheory Opposite
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w w' v₁ u₁ r

set_option backward.isDefEq.respectTransparency false

variable {C : Type u₁} [Category.{v₁} C] {S : C} {P : (Over S)ᵒᵖ ⥤ GrpCat.{r}}

section Conjugation

variable {B B' : LocallyDiscrete (Grothendieck (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ
    Cat.{w, w'}} (α : B ⟶ B')
  {i : sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp B) ⟶
    sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp B')}
  (e : Pseudofunctor.CoGrothendieck.map i ⋙ sliceExtensionTotalComparison _ ≅
    sliceExtensionTotalComparison _ ⋙ Pseudofunctor.CoGrothendieck.map
      (P.singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α))

/-- An arrow of the labelled total category of the source, carried to the target by `α` and
conjugated by `e`. -/
noncomputable abbrev conjugateArrow {V : C}
    {y y' : (sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp B)).obj ⟨op V⟩}
    (φ : (labelledTotalInclusion B P.singleObjSection.toFunctor).obj
        ((sliceExtensionTotalComparison _).obj ⟨V, y⟩) ⟶
      (labelledTotalInclusion B P.singleObjSection.toFunctor).obj
        ((sliceExtensionTotalComparison _).obj ⟨V, y'⟩)) :
    (labelledTotalInclusion B' P.singleObjSection.toFunctor).obj
        ((Pseudofunctor.CoGrothendieck.map i ⋙ sliceExtensionTotalComparison _).obj ⟨V, y⟩) ⟶
      (labelledTotalInclusion B' P.singleObjSection.toFunctor).obj
        ((Pseudofunctor.CoGrothendieck.map i ⋙ sliceExtensionTotalComparison _).obj ⟨V, y'⟩) :=
  (labelledTotalInclusion B' P.singleObjSection.toFunctor).map (e.hom.app ⟨V, y⟩) ≫
    labelledArrowMap α φ ≫
      (labelledTotalInclusion B' P.singleObjSection.toFunctor).map (e.inv.app ⟨V, y'⟩)

private theorem conj_comp {T : Type*} [Category* T] {a b c a' b' c' : T} (p : a ⟶ a')
    (f : a' ⟶ b') (q : b' ⟶ b) (q' : b ⟶ b') (g : b' ⟶ c') (s : c' ⟶ c) (h : q ≫ q' = 𝟙 _) :
    (p ≫ f ≫ q) ≫ q' ≫ g ≫ s = p ≫ (f ≫ g) ≫ s := by
  simp only [Category.assoc, reassoc_of% h]

theorem conjugateArrow_comp {V : C}
    {y y' y'' : (sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp B)).obj ⟨op V⟩}
    (φ : (labelledTotalInclusion B P.singleObjSection.toFunctor).obj
        ((sliceExtensionTotalComparison _).obj ⟨V, y⟩) ⟶
      (labelledTotalInclusion B P.singleObjSection.toFunctor).obj
        ((sliceExtensionTotalComparison _).obj ⟨V, y'⟩))
    (ψ : (labelledTotalInclusion B P.singleObjSection.toFunctor).obj
        ((sliceExtensionTotalComparison _).obj ⟨V, y'⟩) ⟶
      (labelledTotalInclusion B P.singleObjSection.toFunctor).obj
        ((sliceExtensionTotalComparison _).obj ⟨V, y''⟩)) :
    conjugateArrow α e φ ≫ conjugateArrow α e ψ = conjugateArrow α e (φ ≫ ψ) := by
  have h := ((labelledTotalInclusion B' P.singleObjSection.toFunctor).map_comp
    (e.inv.app ⟨V, y'⟩) (e.hom.app ⟨V, y'⟩)).symm.trans
      ((congrArg _ (e.inv_hom_id_app ⟨V, y'⟩)).trans (CategoryTheory.Functor.map_id _ _))
  refine (conj_comp _ _ _ _ _ _ h).trans ?_
  exact congrArg (fun k => _ ≫ k ≫ _) (labelledArrowMap_comp α φ ψ).symm

theorem conjugateArrow_id {V : C}
    (y : (sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp B)).obj ⟨op V⟩) :
    conjugateArrow α e (𝟙 ((labelledTotalInclusion B P.singleObjSection.toFunctor).obj
      ((sliceExtensionTotalComparison _).obj ⟨V, y⟩))) = 𝟙 _ := by
  have h := ((labelledTotalInclusion B' P.singleObjSection.toFunctor).map_comp
    (e.hom.app ⟨V, y⟩) (e.inv.app ⟨V, y⟩)).symm.trans
      ((congrArg _ (e.hom_inv_id_app ⟨V, y⟩)).trans (CategoryTheory.Functor.map_id _ _))
  refine (congrArg (fun k => _ ≫ k ≫ _) (labelledArrowMap_id α _)).trans ?_
  exact (congrArg (fun k => _ ≫ k) (Category.id_comp _)).trans h

/-- A square of arrows of the source gives a square of their conjugates. -/
theorem conjugateArrow_square {V : C}
    {y₁ y₂ y₃ y₄ z₂ z₃ : (sliceExtension
      (P.singleObjSection.toFunctor.toPseudofunctor.comp B)).obj ⟨op V⟩}
    {a₁ : (labelledTotalInclusion B P.singleObjSection.toFunctor).obj
        ((sliceExtensionTotalComparison _).obj ⟨V, y₁⟩) ⟶
      (labelledTotalInclusion B P.singleObjSection.toFunctor).obj
        ((sliceExtensionTotalComparison _).obj ⟨V, y₂⟩)}
    {a₂ : (labelledTotalInclusion B P.singleObjSection.toFunctor).obj
        ((sliceExtensionTotalComparison _).obj ⟨V, y₂⟩) ⟶
      (labelledTotalInclusion B P.singleObjSection.toFunctor).obj
        ((sliceExtensionTotalComparison _).obj ⟨V, y₃⟩)}
    {a₃ : (labelledTotalInclusion B P.singleObjSection.toFunctor).obj
        ((sliceExtensionTotalComparison _).obj ⟨V, y₃⟩) ⟶
      (labelledTotalInclusion B P.singleObjSection.toFunctor).obj
        ((sliceExtensionTotalComparison _).obj ⟨V, y₄⟩)}
    {b₁ : (labelledTotalInclusion B P.singleObjSection.toFunctor).obj
        ((sliceExtensionTotalComparison _).obj ⟨V, y₁⟩) ⟶
      (labelledTotalInclusion B P.singleObjSection.toFunctor).obj
        ((sliceExtensionTotalComparison _).obj ⟨V, z₂⟩)}
    {b₂ : (labelledTotalInclusion B P.singleObjSection.toFunctor).obj
        ((sliceExtensionTotalComparison _).obj ⟨V, z₂⟩) ⟶
      (labelledTotalInclusion B P.singleObjSection.toFunctor).obj
        ((sliceExtensionTotalComparison _).obj ⟨V, z₃⟩)}
    {b₃ : (labelledTotalInclusion B P.singleObjSection.toFunctor).obj
        ((sliceExtensionTotalComparison _).obj ⟨V, z₃⟩) ⟶
      (labelledTotalInclusion B P.singleObjSection.toFunctor).obj
        ((sliceExtensionTotalComparison _).obj ⟨V, y₄⟩)}
    (h : a₁ ≫ a₂ ≫ a₃ = b₁ ≫ b₂ ≫ b₃) :
    conjugateArrow α e a₁ ≫ conjugateArrow α e a₂ ≫ conjugateArrow α e a₃ =
      conjugateArrow α e b₁ ≫ conjugateArrow α e b₂ ≫ conjugateArrow α e b₃ := by
  rw [conjugateArrow_comp α e a₂ a₃, conjugateArrow_comp α e a₁ (a₂ ≫ a₃), h,
    conjugateArrow_comp α e b₂ b₃, conjugateArrow_comp α e b₁ (b₂ ≫ b₃)]

variable {W : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}}

/-- A two-cell between maps into the source, followed by `i`. -/
theorem cellTotal_whiskerRight_eq_conjugateArrow
    {a b : W ⟶ sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp B)} (c : a ≅ b)
    (V : C) (z : W.obj ⟨op V⟩) :
    cellTotal (labelledTotalInclusion B' P.singleObjSection.toFunctor) (a := a ≫ i) (b := b ≫ i)
        (Bicategory.whiskerRightIso
          (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) c i) V z =
      conjugateArrow α e
        (cellTotal (labelledTotalInclusion B P.singleObjSection.toFunctor) c V z) := by
  let ζ := (c.hom.as.app ⟨op V⟩).toNatTrans.app z
  let f := (Pseudofunctor.CoGrothendieck.ι
    (sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp B)) V).map ζ
  have h₁ : cellTotal (labelledTotalInclusion B' P.singleObjSection.toFunctor) (a := a ≫ i)
      (b := b ≫ i) (Bicategory.whiskerRightIso
        (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) c i) V z =
      (labelledTotalInclusion B' P.singleObjSection.toFunctor).map
        ((Pseudofunctor.CoGrothendieck.map i ⋙ sliceExtensionTotalComparison _).map f) :=
    (cellTotal_eq_map_ι _ (Bicategory.whiskerRightIso
        (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) c i) V z).trans
      (congrArg (labelledTotalInclusion B' P.singleObjSection.toFunctor).map
        (congrArg (sliceExtensionTotalComparison _).map (total_map_vertical i V ζ)).symm)
  have h₂ : (Pseudofunctor.CoGrothendieck.map i ⋙ sliceExtensionTotalComparison _).map f =
      e.hom.app _ ≫ (sliceExtensionTotalComparison _ ⋙ Pseudofunctor.CoGrothendieck.map
        (P.singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α)).map f ≫ e.inv.app _ := by
    have h := (congrArg (fun k => k ≫ e.inv.app _) (e.hom.naturality f)).symm.trans
      ((Category.assoc _ _ _).trans ((congrArg (fun k => _ ≫ k) (e.hom_inv_id_app _)).trans
        (Category.comp_id _)))
    exact h.symm.trans (Category.assoc _ _ _)
  have h₃ : (sliceExtensionTotalComparison _).map f = ζ.1 :=
    sliceExtensionTotalComparison_map_vertical _ ζ
  refine h₁.trans ((congrArg _ h₂).trans ?_)
  refine ((labelledTotalInclusion B' P.singleObjSection.toFunctor).map_comp _ _).trans ?_
  refine congrArg (fun k => _ ≫ k) ?_
  refine ((labelledTotalInclusion B' P.singleObjSection.toFunctor).map_comp _ _).trans ?_
  refine congrArg (fun k => k ≫ _) ?_
  refine (labelledArrowMap_map α ((sliceExtensionTotalComparison _).map f)).symm.trans ?_
  exact congrArg (fun k => labelledArrowMap α
    ((labelledTotalInclusion B P.singleObjSection.toFunctor).map k)) h₃

variable {W' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}}
  {actY prY : W ⟶ sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp B)}
  {actX prX : W' ⟶ sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp B')}
  {j : W ⟶ W'} (H : prY ≫ i ≅ j ≫ prX)
  (tY : totalAfter (labelledTotalInclusion B P.singleObjSection.toFunctor) actY ≅
    totalAfter (labelledTotalInclusion B P.singleObjSection.toFunctor) prY)
  (tX : totalAfter (labelledTotalInclusion B' P.singleObjSection.toFunctor) actX ≅
    totalAfter (labelledTotalInclusion B' P.singleObjSection.toFunctor) prX)
  (c : prY ≅ actY) (cell : actY ≫ i ≅ j ≫ actX)

/-- The automorphism of the image of a point in the labelled total category of the source: the
comparison of the projection with the action, followed by the translation. -/
noncomputable abbrev fixingArrow (V : C) (z : W.obj ⟨op V⟩) :
    (labelledTotalInclusion B P.singleObjSection.toFunctor).obj
        ((sliceExtensionTotalComparison _).obj ⟨V, (prY.app ⟨op V⟩).toFunctor.obj z⟩) ⟶
      (labelledTotalInclusion B P.singleObjSection.toFunctor).obj
        ((sliceExtensionTotalComparison _).obj ⟨V, (prY.app ⟨op V⟩).toFunctor.obj z⟩) :=
  cellTotal (labelledTotalInclusion B P.singleObjSection.toFunctor) c V z ≫ tY.hom.app ⟨V, z⟩

/-- The fixing cell, followed by the translation of the target. -/
theorem fixingCell_comp
    (hcell : ∀ (V : C) (z : W.obj ⟨op V⟩),
      cellTotal (labelledTotalInclusion B' P.singleObjSection.toFunctor) cell V z ≫
          tX.hom.app ⟨V, (j.app ⟨op V⟩).toFunctor.obj z⟩ =
        equivarianceComposite α e H tY V z) (V : C) (z : W.obj ⟨op V⟩) :
    cellTotal (labelledTotalInclusion B' P.singleObjSection.toFunctor)
        ((Bicategory.whiskerRightIso
          (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) c i :
          prY ≫ i ≅ actY ≫ i) ≪≫ cell) V z ≫
          tX.hom.app ⟨V, (j.app ⟨op V⟩).toFunctor.obj z⟩ =
      conjugateArrow α e (fixingArrow tY c V z) ≫
        cellTotal (labelledTotalInclusion B' P.singleObjSection.toFunctor) H V z := by
  refine (congrArg (fun k => k ≫ _) (cellTotal_trans _ _ cell V z)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg₂ (fun k l => k ≫ l) (cellTotal_whiskerRight_eq_conjugateArrow α e c V z)
    (hcell V z)).trans ?_
  have h : equivarianceComposite α e H tY V z =
      conjugateArrow α e (tY.hom.app ⟨V, z⟩) ≫
        cellTotal (labelledTotalInclusion B' P.singleObjSection.toFunctor) H V z :=
    ((Category.assoc _ _ _).trans (congrArg (fun k => _ ≫ k) (Category.assoc _ _ _))).symm
  refine (congrArg (fun k => _ ≫ k) h).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  exact congrArg (fun k => k ≫ _) (conjugateArrow_comp α e _ _)

end Conjugation

section Labels

variable {B : LocallyDiscrete (Grothendieck (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ
    Cat.{w, w'}}
  {W : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}}
  {actY prY : W ⟶ sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp B)}
  (tY : totalAfter (labelledTotalInclusion B P.singleObjSection.toFunctor) actY ≅
    totalAfter (labelledTotalInclusion B P.singleObjSection.toFunctor) prY)
  (c : prY ≅ actY)

/-- The label of the automorphism is the label of the translation. -/
theorem hasVerticalLabel_fixingArrow {V : C} {z : W.obj ⟨op V⟩} {b : Over S} {g : P.obj (op b)}
    (h : HasVerticalLabel (x := pointTotal actY V z) (y := pointTotal prY V z) V g
      (tY.hom.app ⟨V, z⟩)) :
    HasVerticalLabel (x := pointTotal prY V z) (y := pointTotal prY V z) V g
      (fixingArrow tY c V z) :=
  h.map_comp ((c.hom.as.app ⟨op V⟩).toNatTrans.app z).1
    (totalProj_vertical_base _ ((c.hom.as.app ⟨op V⟩).toNatTrans.app z).2)

/-- Arrows with the same label over the same object of the base have equal labels. -/
theorem HasVerticalLabel.label_eq
    {x y : (P.singleObjSection.toFunctor.toPseudofunctor.comp B).CoGrothendieck} {V : C}
    {b : Over S} {g : P.obj (op b)}
    {φ ψ : (labelledTotalInclusion B P.singleObjSection.toFunctor).obj x ⟶
      (labelledTotalInclusion B P.singleObjSection.toFunctor).obj y}
    (hφ : HasVerticalLabel V g φ) (hψ : HasVerticalLabel V g ψ) :
    labelledArrowLabel φ = labelledArrowLabel ψ := by
  obtain ⟨-, β, hβ, h⟩ := (hasVerticalLabel_iff V g φ).mp hφ
  obtain ⟨-, β', hβ', h'⟩ := (hasVerticalLabel_iff V g ψ).mp hψ
  rw [h, h', over_vertical_unique β β' hβ hβ']

end Labels

section Trivial

variable {K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}
  {W Q : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}}
  {actY prY : W ⟶ sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp
    ((Grothendieck.forget (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor.comp K))}
  (tY : totalAfter (labelledTotalInclusion _ P.singleObjSection.toFunctor) actY ≅
    totalAfter (labelledTotalInclusion _ P.singleObjSection.toFunctor) prY)
  (c : prY ≅ actY)
  (hc : ∀ (V : C) (z : W.obj ⟨op V⟩), (labelledTotalForget (Grothendieck.forget
    (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) K).map (fixingArrow tY c V z) = 𝟙 _)

include hc

/-- On points with trivial label the automorphism is the identity. -/
theorem fixingArrow_eq_id {V : C} {z : W.obj ⟨op V⟩} {b : Over S}
    (h : HasVerticalLabel (x := pointTotal actY V z) (y := pointTotal prY V z) V
      (1 : P.obj (op b)) (tY.hom.app ⟨V, z⟩)) : fixingArrow tY c V z = 𝟙 _ := by
  have h₁ := hasVerticalLabel_fixingArrow tY c h
  obtain ⟨-, β, hβ, -⟩ := (hasVerticalLabel_iff _ _ _).mp h₁
  have h₂ := HasVerticalLabel.map (𝟙 (pointTotal prY V z))
    (over_vertical_id (pointTotal_base_left prY V z)) β hβ
  have hid := (labelledTotalInclusion ((Grothendieck.forget
    (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor.comp K)
      P.singleObjSection.toFunctor).map_id (pointTotal prY V z)
  rw [hid] at h₂
  exact labelled_hom_ext _ _ (h₁.label_eq h₂)
    ((hc V z).trans (CategoryTheory.Functor.map_id _ _).symm)

/-- If the labels are multiplicative, so are the automorphisms. -/
theorem fixingArrow_mul (pt : ∀ (V : C) (z : W.obj ⟨op V⟩), P.obj (op (pointTotal prY V z).base))
    (ht : ∀ (V : C) (z : W.obj ⟨op V⟩), HasVerticalLabel (x := pointTotal actY V z)
      (y := pointTotal prY V z) V (pt V z) (tY.hom.app ⟨V, z⟩))
    {mF bF rF : Q ⟶ W} (d₁ : rF ≫ prY ≅ mF ≫ prY) (d₂ : rF ≫ prY ≅ bF ≫ prY)
    (d₃ : bF ≫ prY ≅ mF ≫ prY) (hd : d₃ ≪≫ d₁.symm = d₂.symm)
    (hmul : ∀ (V : C) (x : Q.obj ⟨op V⟩) (b : Over S)
      (β₁ : b ⟶ (pointTotal prY V ((bF.app ⟨op V⟩).toFunctor.obj x)).base)
      (β₂ : b ⟶ (pointTotal prY V ((rF.app ⟨op V⟩).toFunctor.obj x)).base)
      (β₃ : b ⟶ (pointTotal prY V ((mF.app ⟨op V⟩).toFunctor.obj x)).base),
      (Over.forget S).IsHomLift (𝟙 V) β₁ → (Over.forget S).IsHomLift (𝟙 V) β₂ →
      (Over.forget S).IsHomLift (𝟙 V) β₃ →
      P.map β₃.op (pt V ((mF.app ⟨op V⟩).toFunctor.obj x)) =
        P.map β₁.op (pt V ((bF.app ⟨op V⟩).toFunctor.obj x)) *
          P.map β₂.op (pt V ((rF.app ⟨op V⟩).toFunctor.obj x))) (V : C) (x : Q.obj ⟨op V⟩) :
    cellTotal (labelledTotalInclusion _ P.singleObjSection.toFunctor) d₃ V x ≫
        fixingArrow tY c V ((mF.app ⟨op V⟩).toFunctor.obj x) ≫
        cellTotal (labelledTotalInclusion _ P.singleObjSection.toFunctor) d₁.symm V x =
      fixingArrow tY c V ((bF.app ⟨op V⟩).toFunctor.obj x) ≫
        cellTotal (labelledTotalInclusion _ P.singleObjSection.toFunctor) d₂.symm V x ≫
        fixingArrow tY c V ((rF.app ⟨op V⟩).toFunctor.obj x) := by
  let b := (pointTotal prY V ((bF.app ⟨op V⟩).toFunctor.obj x)).base
  have hb : b.left = V := pointTotal_base_left prY V _
  obtain ⟨β₃, hβ₃⟩ : ∃ β : b ⟶ (pointTotal prY V ((mF.app ⟨op V⟩).toFunctor.obj x)).base,
      (Over.forget S).IsHomLift (𝟙 V) β := cell_base_vertical d₃ V x
  obtain ⟨β₂, hβ₂⟩ : ∃ β : b ⟶ (pointTotal prY V ((rF.app ⟨op V⟩).toFunctor.obj x)).base,
      (Over.forget S).IsHomLift (𝟙 V) β := cell_base_vertical d₂.symm V x
  obtain ⟨β₃', hβ₃', -, -⟩ := over_vertical_exists_inv β₃ hβ₃
  have hm := (hasVerticalLabel_fixingArrow tY c (ht V ((mF.app ⟨op V⟩).toFunctor.obj x))).pull β₃ hβ₃
  have hr := (hasVerticalLabel_fixingArrow tY c (ht V ((rF.app ⟨op V⟩).toFunctor.obj x))).pull β₂ hβ₂
  have hb' := (hasVerticalLabel_fixingArrow tY c (ht V ((bF.app ⟨op V⟩).toFunctor.obj x))).pull
    (𝟙 b) (over_vertical_id hb)
  have h₁ := (hasVerticalLabel_cellTotal d₃ V x (𝟙 b) (over_vertical_id hb)).comp
    (hm.comp (hasVerticalLabel_cellTotal d₁.symm V x β₃' hβ₃'))
  have h₂ := hb'.comp ((hasVerticalLabel_cellTotal d₂.symm V x (𝟙 b) (over_vertical_id hb)).comp hr)
  have hg := hmul V x b (𝟙 b) β₂ β₃ (over_vertical_id hb) hβ₂ hβ₃
  rw [one_mul, mul_one, hg] at h₁
  rw [one_mul] at h₂
  refine labelled_hom_ext _ _ (h₁.label_eq h₂) ?_
  let R := labelledTotalForget (Grothendieck.forget
    (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) K
  have k₁ := hc V ((mF.app ⟨op V⟩).toFunctor.obj x)
  have k₂ := hc V ((rF.app ⟨op V⟩).toFunctor.obj x)
  have k₃ := hc V ((bF.app ⟨op V⟩).toFunctor.obj x)
  have kd := (cellTotal_trans (labelledTotalInclusion _ P.singleObjSection.toFunctor)
    d₃ d₁.symm V x).symm.trans (congrArg (fun k => cellTotal
      (labelledTotalInclusion _ P.singleObjSection.toFunctor) k V x) hd)
  refine (R.map_comp _ _).trans ((congrArg (fun k => _ ≫ k) ((R.map_comp _ _).trans
    ((congrArg (fun k => k ≫ _) k₁).trans (Category.id_comp _)))).trans ?_)
  refine Eq.trans ?_ ((R.map_comp _ _).trans ((congrArg₂ (fun k l => k ≫ l) k₃
    ((R.map_comp _ _).trans ((congrArg (fun k => _ ≫ k) k₂).trans (Category.comp_id _)))).trans
      (Category.id_comp _))).symm
  exact (R.map_comp _ _).symm.trans (congrArg R.map kd)

end Trivial

end HodgeAtoms.Stack
