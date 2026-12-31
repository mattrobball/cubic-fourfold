module

public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.forget_label.api
import all HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.forget_label.api
import all HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.fibre_arrows.api
import all HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.api
import all HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category
import all TauCeti.CategoryTheory.Grothendieck.SingleObj

/-!
# Relabelling along a homomorphism of presheaves of groups

A homomorphism `ρ : P ⟶ Q` relabels the labelled total categories. The relabelling functor carries
the inclusion of the total category without labels to the inclusion, and the arrow with label `g` to
the arrow with label `ρ(g)`. The two pseudofunctors without labels are equal, but not by definition,
so these are heterogeneous equalities.
-/

public section

open CategoryTheory Opposite Bicategory
open CategoryTheory.Pseudofunctor

namespace HodgeAtoms.Stack

universe v w v₁ v₂ v₃ u₁ u₂ u₃ r

set_option backward.isDefEq.respectTransparency false

section General

variable {C : Type u₁} [Category.{v₁} C] {E : Type u₂} [Category.{v₂} E]

/-- Functors out of the total categories of two equal pseudofunctors are equal if they agree on
objects and arrows. -/
theorem coGrothendieck_functor_heq {F F' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, w}} (h : F = F')
    (I : F.CoGrothendieck ⥤ E) (I' : F'.CoGrothendieck ⥤ E)
    (ho : ∀ (U : C) (x : F.obj ⟨op U⟩) (x' : F'.obj ⟨op U⟩), HEq x x' →
      I.obj ⟨U, x⟩ = I'.obj ⟨U, x'⟩)
    (hm : ∀ {U V : C} (f : U ⟶ V) (x : F.obj ⟨op U⟩) (y : F.obj ⟨op V⟩) (x' : F'.obj ⟨op U⟩)
      (y' : F'.obj ⟨op V⟩) (φ : x ⟶ (F.map f.op.toLoc).toFunctor.obj y)
      (φ' : x' ⟶ (F'.map f.op.toLoc).toFunctor.obj y'), HEq x x' → HEq y y' → HEq φ φ' →
      HEq (I.map (⟨f, φ⟩ : (⟨U, x⟩ : F.CoGrothendieck) ⟶ ⟨V, y⟩))
        (I'.map (⟨f, φ'⟩ : (⟨U, x'⟩ : F'.CoGrothendieck) ⟶ ⟨V, y'⟩))) : HEq I I' := by
  subst h
  exact heq_of_eq (CategoryTheory.Functor.hext (fun x => ho x.base x.fiber x.fiber HEq.rfl)
    (fun x y f => hm f.base x.fiber y.fiber x.fiber y.fiber f.fiber f.fiber HEq.rfl HEq.rfl
      HEq.rfl))

variable {D : Type u₃} [Category.{v₃} D] {B : LocallyDiscrete D ⥤ᵖ Cat.{v, w}}

/-- Arrows of the labelled total category over equal arrows and with equal fibre arrows are
equal. -/
private theorem labelledTotal_mk_heq {a b : D} {l l' : b ⟶ a} (h : l = l') {x : B.obj ⟨a⟩}
    {y : B.obj ⟨b⟩} {φ : x ⟶ (B.map l.toLoc).toFunctor.obj y}
    {φ' : x ⟶ (B.map l'.toLoc).toFunctor.obj y} (hφ : HEq φ φ') :
    HEq (⟨l.op, φ⟩ : (⟨op a, x⟩ : LabelledTotal B) ⟶ ⟨op b, y⟩)
      (⟨l'.op, φ'⟩ : (⟨op a, x⟩ : LabelledTotal B) ⟶ ⟨op b, y⟩) := by
  subst h
  obtain rfl := eq_of_heq hφ
  exact HEq.rfl

/-- The arrows to `y` with identity fibre arrow over equal arrows are equal. -/
private theorem labelledTotal_mk_id_heq {a b : D} {l l' : b ⟶ a} (h : l = l') (y : B.obj ⟨b⟩) :
    HEq (⟨l.op, 𝟙 _⟩ : (⟨op a, (B.map l.toLoc).toFunctor.obj y⟩ : LabelledTotal B) ⟶ ⟨op b, y⟩)
      (⟨l'.op, 𝟙 _⟩ :
        (⟨op a, (B.map l'.toLoc).toFunctor.obj y⟩ : LabelledTotal B) ⟶ ⟨op b, y⟩) := by
  subst h
  exact HEq.rfl

end General

variable {C : Type u₁} [Category.{v₁} C] {P Q : Cᵒᵖ ⥤ GrpCat.{r}} (ρ : P ⟶ Q)

local notation "Rel" =>
  CategoryTheory.Grothendieck.map (Functor.whiskerRight ρ (forget₂ GrpCat MonCat ⋙ MonCat.toCat))

/-- Relabelling preserves arrows labelled by the unit. -/
theorem relabel_singleObjSection_map {U V : Cᵒᵖ} (f : U ⟶ V) :
    (Rel).map (P.singleObjSection.toFunctor.map f) = Q.singleObjSection.toFunctor.map f := by
  refine CategoryTheory.Grothendieck.ext _ _ rfl ?_
  rw [eqToHom_refl, Category.id_comp]
  have hl := CategoryTheory.Functor.singleObjFiber_map_whiskerRight
    (F := P) (F' := Q) (𝟭 Cᵒᵖ) (show (𝟭 Cᵒᵖ) ⋙ P ⟶ Q from ρ) (P.singleObjSection.toFunctor.map f)
  simp only [CategoryTheory.Functor.singleObjFiber_def] at hl
  exact hl.trans (map_one _)

/-- The label of a relabelled arrow. -/
theorem relabel_fiber {U : Cᵒᵖ}
    (g : P.singleObjSection.toFunctor.obj U ⟶ P.singleObjSection.toFunctor.obj U) (t : P.obj U)
    (h : HEq g.fiber t) : HEq ((Rel).map g).fiber (ρ.app U t) := by
  have hl := CategoryTheory.Functor.singleObjFiber_map_whiskerRight
    (F := P) (F' := Q) (𝟭 Cᵒᵖ) (show (𝟭 Cᵒᵖ) ⋙ P ⟶ Q from ρ) g
  simp only [CategoryTheory.Functor.singleObjFiber_def] at hl
  exact heq_of_eq (hl.trans (congrArg (ρ.app U) (eq_of_heq h)))

/-- Relabelling sends the endomorphism with label `g` to the one with label `ρ(g)`. -/
theorem relabel_singleObjSectionLabel {U : Cᵒᵖ} (g : P.obj U) :
    (Rel).map (singleObjSectionLabel U g) = singleObjSectionLabel U (ρ.app U g) := by
  refine CategoryTheory.Grothendieck.ext _ _ rfl ?_
  rw [eqToHom_refl, Category.id_comp]
  exact eq_of_heq (relabel_fiber ρ (singleObjSectionLabel U g) g HEq.rfl)

variable (B : LocallyDiscrete (CategoryTheory.Grothendieck (Q ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ
  Cat.{v, w})

/-- The inclusion for the relabelled pseudofunctor, followed by relabelling, is the inclusion. -/
theorem labelledTotalInclusion_relabel_heq
    (h : Q.singleObjSection.toFunctor.toPseudofunctor.comp B =
      P.singleObjSection.toFunctor.toPseudofunctor.comp ((Rel).toPseudofunctor.comp B)) :
    HEq (labelledTotalInclusion B Q.singleObjSection.toFunctor)
      (labelledTotalInclusion ((Rel).toPseudofunctor.comp B) P.singleObjSection.toFunctor ⋙
        labelledTotalForget (Rel) B) := by
  refine coGrothendieck_functor_heq h _ _ (fun U x x' hx => ?_)
    (fun {U V} f x y x' y' φ φ' hx hy hφ => ?_)
  · obtain rfl := eq_of_heq hx
    rfl
  · obtain rfl := eq_of_heq hx
    obtain rfl := eq_of_heq hy
    exact labelledTotal_mk_heq (B := B) (relabel_singleObjSection_map ρ f.op).symm hφ

/-- Relabelling sends the arrow with label `g` to the arrow with label `ρ(g)`. -/
theorem labelledTotalForget_labelArrow_heq {U : C} (g : P.obj (op U))
    (y : B.obj ⟨Q.singleObjSection.toFunctor.obj (op U)⟩) :
    HEq ((labelledTotalForget (Rel) B).map (labelArrow ((Rel).toPseudofunctor.comp B) g y))
      (labelArrow B (ρ.app (op U) g) y) :=
  labelledTotal_mk_id_heq (B := B) (relabel_singleObjSectionLabel ρ g) y

end HodgeAtoms.Stack
