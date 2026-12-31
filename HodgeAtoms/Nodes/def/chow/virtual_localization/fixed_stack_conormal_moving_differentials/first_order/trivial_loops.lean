module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.api
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.fibre_arrows.api
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.forget_label.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order.label_arrow.api

/-!
# The loops of a trivial action
-/

public section

open CategoryTheory Opposite CategoryTheory.Pseudofunctor HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe v w v₁ u₁ r

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

attribute [local instance] CategoryTheory.uliftCategory

variable {C : Type u₁} [Category.{v₁} C] {P : Cᵒᵖ ⥤ GrpCat.{r}}
  {K : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, w}}

/-- The restriction of the trivial action on `K`. -/
local notation "Triv" =>
  (P.singleObjSection.toFunctor.toPseudofunctor.comp
    ((Grothendieck.forget (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor.comp K))
local notation "J₀" =>
  labelledTotalInclusion
    ((Grothendieck.forget (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor.comp K)
    P.singleObjSection.toFunctor

/-- A trivial action has, at every point and for every label, a loop which is the identity after
forgetting the label. -/
theorem exists_trivial_loop (x : (Triv).CoGrothendieck) (g : P.obj (op x.base)) :
    ∃ l : (J₀).obj x ⟶ (J₀).obj x, labelledArrowLabel l = g ∧ labelledArrowBase l = 𝟙 _ ∧
      (labelledTotalForget (Grothendieck.forget (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) K).map
        l = 𝟙 _ := by
  obtain ⟨U, y⟩ := x
  have h₀ : (⟨U, (((Triv).map (𝟙 ⟨op U⟩)).toFunctor.obj y)⟩ : (Triv).CoGrothendieck) =
      ⟨U, ((((Grothendieck.forget (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor.comp
        K).map (singleObjSectionLabel (op U) g).toLoc).toFunctor.obj y)⟩ := rfl
  refine ⟨(J₀).map ((CoGrothendieck.ι (Triv) U).map (((Triv).mapId ⟨op U⟩).inv.toNatTrans.app y)) ≫
      (J₀).map (eqToHom h₀) ≫ labelArrow ((Grothendieck.forget
        (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor.comp K) g y, ?_, ?_,
    forget_unit_labelArrow g y h₀ _ HEq.rfl⟩
  all_goals
    have h₁ : ((CoGrothendieck.ι (Triv) U).map
        (((Triv).mapId ⟨op U⟩).inv.toNatTrans.app y)).base = 𝟙 U := rfl
    have h₂ : (eqToHom h₀).base = 𝟙 U := rfl
    have h : P.map (𝟙 U).op = 𝟙 (P.obj (op U)) := by rw [op_id, P.map_id]
  · rw [labelledArrowLabel_comp, labelledArrowLabel_comp, labelledArrowLabel_map,
      labelledArrowLabel_map, one_mul, one_mul, labelledArrowBase_map, labelledArrowBase_map,
      labelledArrowLabel_labelArrow, h₁, h₂, h]
    rfl
  · rw [labelledArrowBase_comp, labelledArrowBase_comp, labelledArrowBase_map,
      labelledArrowBase_map, labelledArrowBase_labelArrow, h₁, h₂]
    exact (Category.id_comp _).trans (Category.id_comp _)

/-- The loops of a trivial action are unital, multiplicative and natural. -/
theorem exists_trivial_loops :
    ∃ l : ∀ (x : (Triv).CoGrothendieck), P.obj (op x.base) → ((J₀).obj x ⟶ (J₀).obj x),
      (∀ x g, labelledArrowLabel (l x g) = g) ∧ (∀ x g, labelledArrowBase (l x g) = 𝟙 _) ∧
      (∀ x, l x 1 = 𝟙 _) ∧ (∀ x g g', l x g ≫ l x g' = l x (g * g')) ∧
      ∀ (x x' : (Triv).CoGrothendieck) (f : x ⟶ x') (g : P.obj (op x'.base)),
        l x (P.map f.base.op g) ≫ (J₀).map f = (J₀).map f ≫ l x' g := by
  choose l hl hb hf using exists_trivial_loop (P := P) (K := K)
  have hbo : ∀ x g h, P.map (labelledArrowBase (l x g)).op h = h := by
    intro x g h
    have e : P.map (labelledArrowBase (l x g)).op = 𝟙 (P.obj (op x.base)) := by
      rw [hb, op_id, P.map_id]
    rw [e]
    rfl
  refine ⟨l, hl, hb, fun x => ?_, fun x g g' => ?_, fun x x' f g => ?_⟩
  · refine labelled_hom_ext _ _ ?_ ((hf x 1).trans (CategoryTheory.Functor.map_id _ _).symm)
    rw [hl, ← CategoryTheory.Functor.map_id (J₀), labelledArrowLabel_map]
  · refine labelled_hom_ext _ _ ?_ ?_
    · rw [labelledArrowLabel_comp, hl, hl, hl, hbo]
    · rw [CategoryTheory.Functor.map_comp, hf, hf, hf, Category.id_comp]
  · refine labelled_hom_ext _ _ ?_ ?_
    · rw [labelledArrowLabel_comp, labelledArrowLabel_comp, hl, hl, labelledArrowLabel_map,
        labelledArrowBase_map, hbo, mul_one, one_mul]
    · rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, hf, hf,
        Category.id_comp, Category.comp_id]

/-- An action under a trivial action has, at every point of the trivial action and for every label,
a loop; the loops are unital, multiplicative and natural. -/
theorem exists_total_loops
    {B : LocallyDiscrete (Grothendieck (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ
      Cat.{v, w}}
    (α : (Grothendieck.forget (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor.comp K
      ⟶ B)
    {K₁ : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, w}} (h : Triv = K₁)
    (β : K₁ ⟶ P.singleObjSection.toFunctor.toPseudofunctor.comp B)
    (hβ : β = h ▸ P.singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α) :
    ∃ σ : ∀ (x : K₁.CoGrothendieck), P.obj (op x.base) →
        ((labelledTotalInclusion B P.singleObjSection.toFunctor).obj
            ((CoGrothendieck.map β).obj x) ⟶
          (labelledTotalInclusion B P.singleObjSection.toFunctor).obj
            ((CoGrothendieck.map β).obj x)),
      (∀ x g, labelledArrowLabel (σ x g) = g) ∧ (∀ x g, labelledArrowBase (σ x g) = 𝟙 _) ∧
      (∀ x, σ x 1 = 𝟙 _) ∧ (∀ x g g', σ x g ≫ σ x g' = σ x (g * g')) ∧
      ∀ (x x' : K₁.CoGrothendieck) (f : x ⟶ x') (g : P.obj (op x'.base)),
        σ x (P.map f.base.op g) ≫ (labelledTotalInclusion B P.singleObjSection.toFunctor).map
              ((CoGrothendieck.map β).map f) =
          (labelledTotalInclusion B P.singleObjSection.toFunctor).map
              ((CoGrothendieck.map β).map f) ≫ σ x' g := by
  subst h
  obtain rfl : β = P.singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α := hβ
  obtain ⟨l, hl, hb, h₁, hm, hn⟩ := exists_trivial_loops (P := P) (K := K)
  refine ⟨fun x g => labelledArrowMap α (l x g),
    fun x g => (labelledArrowLabel_labelledArrowMap α _).trans (hl x g),
    fun x g => (labelledArrowBase_labelledArrowMap α _).trans (hb x g), fun x => ?_,
    fun x g g' => ?_, fun x x' f g => ?_⟩
  · dsimp only
    rw [h₁, ← CategoryTheory.Functor.map_id (J₀), labelledArrowMap_map,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  · exact (labelledArrowMap_comp α _ _).symm.trans (congrArg (labelledArrowMap α) (hm x g g'))
  · dsimp only
    rw [← labelledArrowMap_map, ← labelledArrowMap_comp, ← labelledArrowMap_comp, hn]

end HodgeAtoms
