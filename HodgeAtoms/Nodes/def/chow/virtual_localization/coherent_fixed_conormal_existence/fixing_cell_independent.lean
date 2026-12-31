module

public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.fixing_cell
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.total_category
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api

/-!
# Two comparisons of a full map with an equivariant map give the same fixing cell

If `i` is full on the automorphisms of a point, two comparisons `e`, `e'` of `i` with `α` differ at
this point by an automorphism of the point. For a trivial action this automorphism commutes with
the arrow given by a label.
-/

public section

open CategoryTheory Opposite HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe w w' v₁ u₁ r

set_option backward.isDefEq.respectTransparency false

private theorem conj_change {T X : Type*} [Category* T] [Category* X] (I : X ⥤ T) {a b : X}
    (p p' : a ≅ b) (t : b ⟶ b) (θ : I.obj b ⟶ I.obj b) (ht : p'.hom = p.hom ≫ t)
    (hc : I.map t ≫ θ = θ ≫ I.map t) :
    I.map p.hom ≫ θ ≫ I.map p.inv = I.map p'.hom ≫ θ ≫ I.map p'.inv := by
  have h : t ≫ p'.inv = p.inv := by
    rw [← cancel_epi p.hom, ← Category.assoc, ← ht, p'.hom_inv_id, p.hom_inv_id]
  rw [ht, I.map_comp, Category.assoc, reassoc_of% hc, ← I.map_comp, h]

variable {C : Type u₁} [Category.{v₁} C] {S : C} {P : (Over S)ᵒᵖ ⥤ GrpCat.{r}}

/-- An arrow of the total category of a trivial action over the identity commutes with an
automorphism whose image without the label is the identity. -/
theorem labelled_comm_of_forget_eq_id {K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}
    {x : (P.singleObjSection.toFunctor.toPseudofunctor.comp ((Grothendieck.forget
      (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor.comp K)).CoGrothendieck}
    (θ : (labelledTotalInclusion _ P.singleObjSection.toFunctor).obj x ⟶
      (labelledTotalInclusion _ P.singleObjSection.toFunctor).obj x)
    (hθ : (labelledTotalForget (Grothendieck.forget
      (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) K).map θ = 𝟙 _)
    {V : C} {b : Over S} {g : P.obj (op b)} (hl : HasVerticalLabel V g θ) (τ : x ⟶ x)
    (hτ : (Over.forget S).IsHomLift (𝟙 V) τ.base) :
    (labelledTotalInclusion _ P.singleObjSection.toFunctor).map τ ≫ θ =
      θ ≫ (labelledTotalInclusion _ P.singleObjSection.toFunctor).map τ := by
  let R := labelledTotalForget (Grothendieck.forget
    (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) K
  refine labelled_hom_ext _ _ ((hl.map_comp τ hτ).label_eq (hl.comp_map τ hτ)) ?_
  refine (R.map_comp _ _).trans (Eq.trans ?_ (R.map_comp _ _).symm)
  refine (congrArg (fun k => _ ≫ k) hθ).trans ((Category.comp_id _).trans ?_)
  exact ((congrArg (fun k => k ≫ _) hθ).trans (Category.id_comp _)).symm

variable {B B' : LocallyDiscrete (Grothendieck (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ
    Cat.{w, w'}} (α : B ⟶ B')
  {i : sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp B) ⟶
    sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp B')}
  (e e' : Pseudofunctor.CoGrothendieck.map i ⋙ sliceExtensionTotalComparison _ ≅
    sliceExtensionTotalComparison _ ⋙ Pseudofunctor.CoGrothendieck.map
      (P.singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α))
  (vertical : ∀ z, (Pseudofunctor.CoGrothendieck.forget _).IsHomLift
    (𝟙 ((sliceExtensionTotalComparison _).obj z).base) (e.hom.app z))
  (vertical' : ∀ z, (Pseudofunctor.CoGrothendieck.forget _).IsHomLift
    (𝟙 ((sliceExtensionTotalComparison _).obj z).base) (e'.hom.app z))

include vertical vertical'

/-- If `i` is full on the automorphisms of a point, two comparisons differ at this point by an
automorphism of the point. -/
theorem exists_comparison_eq_comp {V : C}
    (y : (sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp B)).obj ⟨op V⟩)
    (hfull : ∀ φ : (i.app ⟨op V⟩).toFunctor.obj y ⟶ (i.app ⟨op V⟩).toFunctor.obj y,
      ∃ h : y ⟶ y, (i.app ⟨op V⟩).toFunctor.map h = φ) :
    ∃ τ : (sliceExtensionTotalComparison
        (P.singleObjSection.toFunctor.toPseudofunctor.comp B)).obj ⟨V, y⟩ ⟶
          (sliceExtensionTotalComparison _).obj ⟨V, y⟩,
      (Over.forget S).IsHomLift (𝟙 V) τ.base ∧
        e'.hom.app ⟨V, y⟩ = e.hom.app ⟨V, y⟩ ≫ (Pseudofunctor.CoGrothendieck.map
          (P.singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α)).map τ := by
  let f := e'.hom.app ⟨V, y⟩ ≫ e.inv.app ⟨V, y⟩
  have hf : (Over.forget S).IsHomLift (𝟙 V) f.base :=
    over_vertical_comp _ _ (comparison_base_vertical α e' vertical' V y)
      (comparison_inv_base_vertical α e vertical V y)
  have hf' := totalProj_vertical_of_base f hf
  let φ : (i.app ⟨op V⟩).toFunctor.obj y ⟶ (i.app ⟨op V⟩).toFunctor.obj y := ⟨f, hf'⟩
  obtain ⟨h, hh⟩ := hfull φ
  refine ⟨h.1, totalProj_vertical_base _ h.2, ?_⟩
  let a := (Pseudofunctor.CoGrothendieck.ι
    (sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp B)) V).map h
  have h₁ : (Pseudofunctor.CoGrothendieck.map i ⋙ sliceExtensionTotalComparison _).map a = f :=
    (congrArg (sliceExtensionTotalComparison _).map (total_map_vertical i V h)).trans
      ((congrArg (fun k => (sliceExtensionTotalComparison _).map
        ((Pseudofunctor.CoGrothendieck.ι (sliceExtension _) V).map k)) hh).trans
          (sliceExtensionTotalComparison_map_vertical _ φ))
  have h₂ : (sliceExtensionTotalComparison _).map a = h.1 :=
    sliceExtensionTotalComparison_map_vertical _ h
  have h₃ := (congrArg (fun k => k ≫ e.hom.app ⟨V, y⟩) h₁).symm.trans (e.hom.naturality a)
  have h₄ : f ≫ e.hom.app ⟨V, y⟩ = e'.hom.app ⟨V, y⟩ :=
    (Category.assoc _ _ _).trans ((congrArg (fun k => _ ≫ k) (e.inv_hom_id_app ⟨V, y⟩)).trans
      (Category.comp_id _))
  exact h₄.symm.trans (h₃.trans (congrArg (fun k => e.hom.app ⟨V, y⟩ ≫
    (Pseudofunctor.CoGrothendieck.map
      (P.singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α)).map k) h₂))

/-- The conjugates of an automorphism by two comparisons agree, if `i` is full on the automorphisms
of the point and the automorphism commutes with all arrows over the identity. -/
theorem conjugateArrow_eq_of_full {V : C}
    (y : (sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp B)).obj ⟨op V⟩)
    (hfull : ∀ φ : (i.app ⟨op V⟩).toFunctor.obj y ⟶ (i.app ⟨op V⟩).toFunctor.obj y,
      ∃ h : y ⟶ y, (i.app ⟨op V⟩).toFunctor.map h = φ)
    (θ : (labelledTotalInclusion B P.singleObjSection.toFunctor).obj
        ((sliceExtensionTotalComparison _).obj ⟨V, y⟩) ⟶
      (labelledTotalInclusion B P.singleObjSection.toFunctor).obj
        ((sliceExtensionTotalComparison _).obj ⟨V, y⟩))
    (hc : ∀ τ : (sliceExtensionTotalComparison
        (P.singleObjSection.toFunctor.toPseudofunctor.comp B)).obj ⟨V, y⟩ ⟶
          (sliceExtensionTotalComparison _).obj ⟨V, y⟩,
      (Over.forget S).IsHomLift (𝟙 V) τ.base →
        (labelledTotalInclusion B P.singleObjSection.toFunctor).map τ ≫ θ =
          θ ≫ (labelledTotalInclusion B P.singleObjSection.toFunctor).map τ) :
    conjugateArrow α e θ = conjugateArrow α e' θ := by
  obtain ⟨τ, hτ, h⟩ := exists_comparison_eq_comp α e e' vertical vertical' y hfull
  refine conj_change (labelledTotalInclusion B' P.singleObjSection.toFunctor)
    (e.app ⟨V, y⟩) (e'.app ⟨V, y⟩) ((Pseudofunctor.CoGrothendieck.map
      (P.singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α)).map τ)
    (labelledArrowMap α θ) h ?_
  refine (congrArg (fun k => k ≫ _) (labelledArrowMap_map α τ).symm).trans ?_
  refine (labelledArrowMap_comp α _ _).symm.trans ?_
  refine (congrArg (labelledArrowMap α) (hc τ hτ)).trans ?_
  exact (labelledArrowMap_comp α _ _).trans
    (congrArg (fun k => _ ≫ k) (labelledArrowMap_map α τ))

end HodgeAtoms
