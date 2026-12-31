module

public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category
import all HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category
public import TauCeti.CategoryTheory.Grothendieck.SingleObj
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

/-!
# Group labels of arrows of the labelled total category

Let `P` be a presheaf of groups on `C` and let `B` be a pseudofunctor on the category of elements
of its deloopings. An arrow between two objects of the total category of the restriction of `B`
along the identity section, taken in the total category of `B`, has an underlying arrow of `C` and
a group element, its label. Labels multiply under composition, and the arrows with trivial label
are the arrows of the restricted total category.
-/

public section

open CategoryTheory Opposite Bicategory
open CategoryTheory.Pseudofunctor
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe v w v₁ u₁ r

variable {C : Type u₁} [Category.{v₁} C] {P : Cᵒᵖ ⥤ GrpCat.{r}}

set_option backward.isDefEq.respectTransparency false

section Label

variable {B : LocallyDiscrete (Grothendieck (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ
  Cat.{v, w}}
  {x y z : (P.singleObjSection.toFunctor.toPseudofunctor.comp B).CoGrothendieck}

/-- The underlying arrow of the base of an arrow of the labelled total category. -/
def labelledArrowBase
    (φ : (labelledTotalInclusion B P.singleObjSection.toFunctor).obj x ⟶
      (labelledTotalInclusion B P.singleObjSection.toFunctor).obj y) : x.base ⟶ y.base :=
  φ.base.unop.base.unop

/-- The group label of an arrow of the labelled total category. -/
def labelledArrowLabel
    (φ : (labelledTotalInclusion B P.singleObjSection.toFunctor).obj x ⟶
      (labelledTotalInclusion B P.singleObjSection.toFunctor).obj y) : P.obj (op x.base) :=
  P.singleObjFiber φ.base.unop

theorem labelledArrowBase_comp
    (φ : (labelledTotalInclusion B P.singleObjSection.toFunctor).obj x ⟶
      (labelledTotalInclusion B P.singleObjSection.toFunctor).obj y)
    (ψ : (labelledTotalInclusion B P.singleObjSection.toFunctor).obj y ⟶
      (labelledTotalInclusion B P.singleObjSection.toFunctor).obj z) :
    labelledArrowBase (φ ≫ ψ) = labelledArrowBase φ ≫ labelledArrowBase ψ := (rfl)

/-- The label of a composite is the product of the labels. -/
theorem labelledArrowLabel_comp
    (φ : (labelledTotalInclusion B P.singleObjSection.toFunctor).obj x ⟶
      (labelledTotalInclusion B P.singleObjSection.toFunctor).obj y)
    (ψ : (labelledTotalInclusion B P.singleObjSection.toFunctor).obj y ⟶
      (labelledTotalInclusion B P.singleObjSection.toFunctor).obj z) :
    labelledArrowLabel (φ ≫ ψ) =
      labelledArrowLabel φ * P.map (labelledArrowBase φ).op (labelledArrowLabel ψ) :=
  P.singleObjFiber_comp ψ.base.unop φ.base.unop

theorem labelledArrowBase_map (f : x ⟶ y) :
    labelledArrowBase ((labelledTotalInclusion B P.singleObjSection.toFunctor).map f) = f.base :=
  (rfl)

/-- An arrow of the restricted total category has trivial label. -/
theorem labelledArrowLabel_map (f : x ⟶ y) :
    labelledArrowLabel ((labelledTotalInclusion B P.singleObjSection.toFunctor).map f) = 1 :=
  (P.singleObjFiber_def (P.singleObjSection.toFunctor.map f.base.op)).trans
    (P.singleObjSection_map f.base.op)

/-- An arrow with trivial label comes from the restricted total category. -/
theorem exists_labelledTotalInclusion_map_eq_of_label
    (φ : (labelledTotalInclusion B P.singleObjSection.toFunctor).obj x ⟶
      (labelledTotalInclusion B P.singleObjSection.toFunctor).obj y)
    (h : labelledArrowLabel φ = 1) :
    ∃ f : x ⟶ y, f.base = labelledArrowBase φ ∧
      (labelledTotalInclusion B P.singleObjSection.toFunctor).map f = φ := by
  refine exists_labelledTotalInclusion_map_eq B _ φ (labelledArrowBase φ) ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine Quiver.Hom.unop_inj (Grothendieck.ext _ _ rfl ?_)
  refine (Category.id_comp _).trans ?_
  exact ((P.singleObjFiber_def φ.base.unop).symm.trans h).trans
    (P.singleObjSection_map (labelledArrowBase φ).op).symm

/-- The identity section is faithful. -/
instance singleObjSection_toFunctor_faithful : P.singleObjSection.toFunctor.Faithful where
  map_injective {_ _} f g h := congrArg CategoryTheory.Grothendieck.Hom.base h

/-- The endomorphism of an object of the identity section with a given label. -/
abbrev singleObjSectionLabel (d : Cᵒᵖ) (g : P.obj d) :
    P.singleObjSection.toFunctor.obj d ⟶ P.singleObjSection.toFunctor.obj d :=
  (⟨𝟙 d, g⟩ : CategoryTheory.Grothendieck.Hom _ _)

/-- Endomorphisms with identity base multiply like their labels. -/
theorem singleObjSectionLabel_comp (d : Cᵒᵖ) (a b : P.obj d) :
    singleObjSectionLabel d b ≫ singleObjSectionLabel d a = singleObjSectionLabel d (a * b) := by
  refine CategoryTheory.Grothendieck.ext _ _ (Category.id_comp _) ?_
  refine (Category.id_comp _).trans ?_
  refine (P.singleObjFiber_def _).symm.trans ((P.singleObjFiber_comp _ _).trans ?_)
  exact (congrArg₂ (fun s t => s * t) (P.singleObjFiber_def (singleObjSectionLabel d a))
    ((congrArg (P.map (𝟙 d)) (P.singleObjFiber_def (singleObjSectionLabel d b))).trans
      (congrArg (fun k => k b) (congrArg GrpCat.Hom.hom (P.map_id d)))))

/-- The endomorphism with trivial label is the identity. -/
theorem singleObjSectionLabel_one (d : Cᵒᵖ) :
    singleObjSectionLabel d (1 : P.obj d) = 𝟙 _ := by
  refine CategoryTheory.Grothendieck.ext _ _ rfl ?_
  refine (Category.id_comp _).trans ?_
  exact ((P.singleObjFiber_def (𝟙 (P.singleObjSection.toFunctor.obj d))).symm.trans
    (P.singleObjFiber_id _)).symm

/-- An endomorphism with identity base is invertible, since labels are. -/
theorem isIso_singleObjSectionLabel (d : Cᵒᵖ) (g : P.obj d) :
    IsIso (singleObjSectionLabel d g) :=
  ⟨singleObjSectionLabel d g⁻¹,
    (singleObjSectionLabel_comp d g⁻¹ g).trans
      ((congrArg _ (inv_mul_cancel g)).trans (singleObjSectionLabel_one d)),
    (singleObjSectionLabel_comp d g g⁻¹).trans
      ((congrArg _ (mul_inv_cancel g)).trans (singleObjSectionLabel_one d))⟩

/-- An arrow of the labelled total category whose underlying arrow of the base is invertible is
invertible, provided its fibre component is. -/
private theorem isIso_of_cartesian {D : Type*} [Category* D] (B' : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{v, w})
    {R T : D} (f : R ⟶ T) [IsIso f] (a : B'.obj ⟨op T⟩) :
    IsIso (CoGrothendieck.cartesianLift a f) :=
  haveI := CoGrothendieck.isStronglyCartesian_homCartesianLift a f
  Functor.IsStronglyCartesian.isIso_of_base_isIso (CoGrothendieck.forget B') f _

end Label

section Map

variable {B B' : LocallyDiscrete (Grothendieck (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ
  Cat.{v, w}} (α : B ⟶ B')
  {x y z : (P.singleObjSection.toFunctor.toPseudofunctor.comp B).CoGrothendieck}

/-- A strong transformation `α : B ⟶ B'` acts on the arrows of the labelled total categories. -/
def labelledArrowMap
    (φ : (labelledTotalInclusion B P.singleObjSection.toFunctor).obj x ⟶
      (labelledTotalInclusion B P.singleObjSection.toFunctor).obj y) :
    (labelledTotalInclusion B' P.singleObjSection.toFunctor).obj
        ((CoGrothendieck.map (P.singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α)).obj x) ⟶
      (labelledTotalInclusion B' P.singleObjSection.toFunctor).obj
        ((CoGrothendieck.map (P.singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α)).obj y) :=
  (CoGrothendieck.map ((unopUnop _).toPseudofunctor.whiskerLeft α)).map φ

theorem labelledArrowMap_comp
    (φ : (labelledTotalInclusion B P.singleObjSection.toFunctor).obj x ⟶
      (labelledTotalInclusion B P.singleObjSection.toFunctor).obj y)
    (ψ : (labelledTotalInclusion B P.singleObjSection.toFunctor).obj y ⟶
      (labelledTotalInclusion B P.singleObjSection.toFunctor).obj z) :
    labelledArrowMap α (φ ≫ ψ) = labelledArrowMap α φ ≫ labelledArrowMap α ψ :=
  (CoGrothendieck.map ((unopUnop _).toPseudofunctor.whiskerLeft α)).map_comp φ ψ

/-- On the arrows of the restricted total category the action of `α` is the functor given by the
restriction of `α`. -/
theorem labelledArrowMap_map (f : x ⟶ y) :
    labelledArrowMap α ((labelledTotalInclusion B P.singleObjSection.toFunctor).map f) =
      (labelledTotalInclusion B' P.singleObjSection.toFunctor).map
        ((CoGrothendieck.map (P.singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α)).map f) :=
  (rfl)

theorem labelledArrowBase_labelledArrowMap
    (φ : (labelledTotalInclusion B P.singleObjSection.toFunctor).obj x ⟶
      (labelledTotalInclusion B P.singleObjSection.toFunctor).obj y) :
    labelledArrowBase (labelledArrowMap α φ) = labelledArrowBase φ := (rfl)

theorem labelledArrowLabel_labelledArrowMap
    (φ : (labelledTotalInclusion B P.singleObjSection.toFunctor).obj x ⟶
      (labelledTotalInclusion B P.singleObjSection.toFunctor).obj y) :
    labelledArrowLabel (labelledArrowMap α φ) = labelledArrowLabel φ := (rfl)

end Map

section Translation

variable {D : Type*} [Category* D] (B : LocallyDiscrete D ⥤ᵖ Cat.{v, w})

/-- The translation by an invertible natural transformation is invertible. -/
theorem isIso_labelledTotalTranslation_app {I I' : Cᵒᵖ ⥤ D} (t : I ⟶ I')
    (x : (I.toPseudofunctor.comp B).CoGrothendieck) [IsIso (t.app (op x.base))] :
    IsIso ((labelledTotalTranslation B t).app x) :=
  isIso_of_cartesian ((unopUnop D).toPseudofunctor.comp B) (t.app (op x.base)).op x.fiber

end Translation

end HodgeAtoms.Stack
