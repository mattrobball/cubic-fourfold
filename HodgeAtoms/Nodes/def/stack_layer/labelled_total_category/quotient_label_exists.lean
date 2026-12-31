module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.fixing_cell
import HodgeAtoms.Nodes.«def».stack_layer.two_cell_of_faithful_total
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.quotient_label_cell
import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.forget_label.inclusion.api

/-!
# Existence of the label cell of a quotient map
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
variable {B : LocallyDiscrete Lab(P) ⥤ᵖ Cat.{w, w'}} {K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}
  (q : B ⟶ Drop(P, K)) {t : Ext(P, B) ⟶ Ext(P, Drop(P, K))} (e : Cmp(P, q; t))
  {W : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}} {act pr : W ⟶ Ext(P, B)}
  (tr : totalAfter Inc(P, B) act ≅ totalAfter Inc(P, B) pr)

/-- The label cell of a quotient map exists. -/
theorem exists_isQuotientLabelCell
    (vertical : ∀ z, (Pseudofunctor.CoGrothendieck.forget _).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison _).obj z).base) (e.hom.app z))
    (vert : ∀ (V : C) (z : W.obj ⟨op V⟩), (Over.forget S).IsHomLift (𝟙 V)
      (labelledArrowBase (x := pointTotal act V z) (y := pointTotal pr V z) (tr.hom.app ⟨V, z⟩))) :
    ∃ m : pr ≫ t ≅ act ≫ t, IsQuotientLabelCell q e tr m := by
  have hfaith : (Inc(P, Drop(P, K)) ⋙ Fgt(P, K)).Faithful := labelledTotalForget_inclusion_faithful
  obtain ⟨θ₁, h₁⟩ := exists_natIso_totalAfter_comp Inc(P, Drop(P, K)) act t
  obtain ⟨θ₂, h₂⟩ := exists_natIso_totalAfter_comp Inc(P, Drop(P, K)) pr t
  obtain ⟨θ₃, h₃⟩ := exists_labelledIsoMap q (K := Pseudofunctor.CoGrothendieck.map act ⋙
    sliceExtensionTotalComparison _) (K' := Pseudofunctor.CoGrothendieck.map pr ⋙
      sliceExtensionTotalComparison _) tr
  let e' := Functor.isoWhiskerRight e Inc(P, Drop(P, K))
  let θ : totalAfter Inc(P, Drop(P, K)) (act ≫ t) ≅ totalAfter Inc(P, Drop(P, K)) (pr ≫ t) :=
    θ₁ ≪≫ Functor.isoWhiskerLeft (Pseudofunctor.CoGrothendieck.map act) e' ≪≫ θ₃ ≪≫
      Functor.isoWhiskerLeft (Pseudofunctor.CoGrothendieck.map pr) e'.symm ≪≫ θ₂.symm
  have hθ₂ : ∀ y, θ₂.inv.app y = 𝟙 _ := fun y => by
    have h := θ₂.hom_inv_id_app y
    rw [h₂] at h
    exact (Category.id_comp _).symm.trans h
  have hθ : ∀ (V : C) (z : W.obj ⟨op V⟩),
      θ.hom.app ⟨V, z⟩ = conjugateArrow q e (tr.hom.app ⟨V, z⟩) := by
    intro V z
    refine (congrArg₂ (fun k l => k ≫ l) (h₁ ⟨V, z⟩) (congrArg (fun k => _ ≫ k)
      (congrArg₂ (fun k l => k ≫ l) (h₃ ⟨V, z⟩) (congrArg (fun k => _ ≫ k)
        (hθ₂ ⟨V, z⟩))))).trans ?_
    refine (Category.id_comp _).trans ?_
    exact congrArg (fun k => _ ≫ _ ≫ k) (Category.comp_id _)
  let θ' : totalAfter (Inc(P, Drop(P, K)) ⋙ Fgt(P, K)) (pr ≫ t) ≅
      totalAfter (Inc(P, Drop(P, K)) ⋙ Fgt(P, K)) (act ≫ t) :=
    (Functor.isoWhiskerRight θ Fgt(P, K)).symm
  obtain ⟨m, hm⟩ := exists_strongTransIso_of_faithful (Inc(P, Drop(P, K)) ⋙ Fgt(P, K))
    (pr ≫ t) (act ≫ t) θ' (fun x => by
      obtain ⟨V, z⟩ := x
      obtain ⟨f, hf, hfb⟩ := exists_forget_inclusion_map_eq (θ'.hom.app ⟨V, z⟩)
      obtain ⟨g, hg, hgb⟩ := exists_forget_inclusion_map_eq (θ'.inv.app ⟨V, z⟩)
      refine ⟨f, totalProj_vertical_of_base f ?_, hf⟩
      have hgf : g ≫ f = 𝟙 _ := by
        apply (Inc(P, Drop(P, K)) ⋙ Fgt(P, K)).map_injective
        refine Eq.trans (((Inc(P, Drop(P, K)) ⋙ Fgt(P, K)).map_comp g f).trans
          (congrArg₂ (fun k l => k ≫ l) hg hf)) ?_
        exact (θ'.inv_hom_id_app ⟨V, z⟩).trans
          ((Inc(P, Drop(P, K)) ⋙ Fgt(P, K)).map_id _).symm
      have hfg : f ≫ g = 𝟙 _ := by
        apply (Inc(P, Drop(P, K)) ⋙ Fgt(P, K)).map_injective
        refine Eq.trans (((Inc(P, Drop(P, K)) ⋙ Fgt(P, K)).map_comp f g).trans
          (congrArg₂ (fun k l => k ≫ l) hf hg)) ?_
        exact (θ'.hom_inv_id_app ⟨V, z⟩).trans
          ((Inc(P, Drop(P, K)) ⋙ Fgt(P, K)).map_id _).symm
      have hgv : (Over.forget S).IsHomLift (𝟙 V) g.base := by
        have h : g.base = (e.hom.app ⟨V, (act.app ⟨op V⟩).toFunctor.obj z⟩).base ≫
            labelledArrowBase (x := pointTotal act V z) (y := pointTotal pr V z)
              (tr.hom.app ⟨V, z⟩) ≫ (e.inv.app ⟨V, (pr.app ⟨op V⟩).toFunctor.obj z⟩).base :=
          (hgb (θ.hom.app ⟨V, z⟩) rfl).trans ((congrArg (labelledArrowBase (x := pointTotal (act ≫ t) V z)
            (y := pointTotal (pr ≫ t) V z)) (hθ V z)).trans ((labelledArrowBase_comp _ _).trans
              (congrArg₂ (fun k l => k ≫ l) (labelledArrowBase_map _) ((labelledArrowBase_comp _ _).trans
                (congrArg₂ (fun k l => k ≫ l) (labelledArrowBase_labelledArrowMap q _)
                  (labelledArrowBase_map _))))))
        rw [h]
        exact over_vertical_comp _ _ (comparison_base_vertical q e vertical V _)
          (over_vertical_comp _ _ (vert V z) (comparison_inv_base_vertical q e vertical V _))
      obtain ⟨β, hβ, h₅, h₆⟩ := over_vertical_exists_inv _ hgv
      have h₇ : f.base = β := by
        have h₈ : f.base ≫ g.base = 𝟙 _ := congrArg (fun k => k.base) hfg
        calc f.base = f.base ≫ g.base ≫ β := by rw [h₅, Category.comp_id]
          _ = β := by rw [← Category.assoc, h₈, Category.id_comp]
      rw [h₇]
      exact hβ) (fun x => by
      obtain ⟨g, hg, -⟩ := exists_forget_inclusion_map_eq (θ'.inv.app x)
      exact ⟨g, hg⟩)
  refine ⟨m, (isQuotientLabelCell_iff q e tr m).2 fun V z => ?_⟩
  refine (Functor.map_comp _ _ _).trans ?_
  refine (congrArg₂ (fun k l => k ≫ l) (hm V z)
    (congrArg Fgt(P, K).map (hθ V z).symm)).trans ?_
  exact θ'.hom_inv_id_app ⟨V, z⟩

end HodgeAtoms.Stack
