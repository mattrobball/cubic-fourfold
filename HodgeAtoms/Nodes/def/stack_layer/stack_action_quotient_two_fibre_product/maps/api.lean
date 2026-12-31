module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_two_fibre_product.maps
import all HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_two_fibre_product.maps
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_two_fibre_product_public.coherentActionTwoFibreProduct.api

public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}} (G : Grp (Over S))
  {F₀ F₁ F₂ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
  {A₀ : CoherentGroupPresheafAction (yonedaGrp.obj G) F₀}
  {A₁ : CoherentGroupPresheafAction (yonedaGrp.obj G) F₁}
  {A₂ : CoherentGroupPresheafAction (yonedaGrp.obj G) F₂}

/-- The underlying action pseudofunctor of `coherentActionTwoFibreProductAction` is
`coherentActionTwoFibreProduct`. -/
theorem coherentActionTwoFibreProductAction_action
    (f : A₁.action ⟶ A₀.action) (g : A₂.action ⟶ A₀.action) :
    (coherentActionTwoFibreProductAction G f g).action =
      coherentActionTwoFibreProduct.{_, _, u, u + 1} (yonedaGrp.obj G) f g := by
  rfl

/-- Unfolding equation for `coherentActionTwoFibreProductFst` (heterogeneous, across
`coherentActionTwoFibreProductAction_action`). -/
theorem coherentActionTwoFibreProductFst_heq
    (f : A₁.action ⟶ A₀.action) (g : A₂.action ⟶ A₀.action) :
    HEq (coherentActionTwoFibreProductFst G f g)
      ((CategoryTheory.opOp
        (Grothendieck ((yonedaGrp.obj G) ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor.whiskerLeft
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          ((CategoryTheory.unopUnop
            (Grothendieck ((yonedaGrp.obj G) ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor.whiskerLeft f)
          ((CategoryTheory.unopUnop
            (Grothendieck ((yonedaGrp.obj G) ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor.whiskerLeft g)) ≫
        coherentActionDoubleUnitor G A₁) := by
  rfl

/-- Unfolding equation for `coherentActionTwoFibreProductSnd` (heterogeneous, across
`coherentActionTwoFibreProductAction_action`). -/
theorem coherentActionTwoFibreProductSnd_heq
    (f : A₁.action ⟶ A₀.action) (g : A₂.action ⟶ A₀.action) :
    HEq (coherentActionTwoFibreProductSnd G f g)
      ((CategoryTheory.opOp
        (Grothendieck ((yonedaGrp.obj G) ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor.whiskerLeft
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          ((CategoryTheory.unopUnop
            (Grothendieck ((yonedaGrp.obj G) ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor.whiskerLeft f)
          ((CategoryTheory.unopUnop
            (Grothendieck ((yonedaGrp.obj G) ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor.whiskerLeft g)) ≫
        coherentActionDoubleUnitor G A₂) := by
  rfl

/-- On every label, `coherentActionDoubleUnitor` is the identity functor. -/
theorem coherentActionDoubleUnitor_app {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F) (a) :
    (coherentActionDoubleUnitor G A).app a = CategoryStruct.id _ := by
  rfl

/-- On every label morphism, the naturality isomorphism of `coherentActionDoubleUnitor` is
heterogeneously equal to the identity isomorphism. -/
theorem coherentActionDoubleUnitor_naturality_heq {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F) {a b} (u : a ⟶ b) :
    HEq ((coherentActionDoubleUnitor G A).naturality u) (Iso.refl (A.action.map u)) := by
  rfl

/-- Restricting the first projection `coherentActionTwoFibreProductFst` along the
identity-label section yields `twoFiberProduct.fst`. -/
theorem singleObjSection_whiskerLeft_coherentActionTwoFibreProductFst_eq
    (f : A₁.action ⟶ A₀.action) (g : A₂.action ⟶ A₀.action)
    (hL : (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp
        (coherentActionTwoFibreProductAction G f g).action =
      TauCeti.Stack.twoFiberProduct.{u + 1, u}
        ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft f)
        ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft g)) :
    (hL ▸ (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft
        (coherentActionTwoFibreProductFst G f g) :
      TauCeti.Stack.twoFiberProduct.{u + 1, u}
        ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft f)
        ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft g) ⟶
      (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp A₁.action) =
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
      ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft f)
      ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft g) := by
  have hEqRec :
      ∀ {P Q R : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
        (h : P = Q) (f₁ : Pseudofunctor.StrongTrans P R) (f₂ : Pseudofunctor.StrongTrans Q R),
        (∀ a, HEq (f₁.app a) (f₂.app a)) →
        (∀ {a b} (u : a ⟶ b), HEq (f₁.naturality u) (f₂.naturality u)) →
        (h ▸ f₁ : Pseudofunctor.StrongTrans Q R) = f₂ := by
    intro P Q R h f₁ f₂ happ hnat
    subst h
    dsimp only
    cases f₁ with
    | mk app₁ nat₁ _ _ _ =>
      cases f₂ with
      | mk app₂ nat₂ _ _ _ =>
        have h1 : app₁ = app₂ := funext fun a => eq_of_heq (happ a)
        subst h1
        congr 1
        funext a b u
        exact eq_of_heq (hnat u)
  apply hEqRec hL
  · intro a
    exact heq_of_eq (Category.comp_id _)
  · intro a b u
    refine heq_of_eq ?_
    apply Iso.ext
    apply Cat.Hom₂.ext
    ext x
    let J := (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor
    let L := Grothendieck ((yonedaGrp.obj G) ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)
    let x' : ((CategoryTheory.opOp L).toPseudofunctor.comp
      (TauCeti.Stack.twoFiberProduct.{u + 1, u}
        ((CategoryTheory.unopUnop L).toPseudofunctor.whiskerLeft f)
        ((CategoryTheory.unopUnop L).toPseudofunctor.whiskerLeft g))).obj (J.obj a) := x
    change (((coherentActionTwoFibreProductFst G f g).naturality (J.map u)).hom.toNatTrans.app x' :) = 𝟙 _
    unfold coherentActionTwoFibreProductFst
    exact (Pseudofunctor.StrongTrans.comp_naturality_hom_app _ _ (J.map u) x').trans
      (Category.comp_id _)

/-- Restricting the second projection `coherentActionTwoFibreProductSnd` along the
identity-label section yields `twoFiberProduct.snd`. -/
theorem singleObjSection_whiskerLeft_coherentActionTwoFibreProductSnd_eq
    (f : A₁.action ⟶ A₀.action) (g : A₂.action ⟶ A₀.action)
    (hL : (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp
        (coherentActionTwoFibreProductAction G f g).action =
      TauCeti.Stack.twoFiberProduct.{u + 1, u}
        ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft f)
        ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft g)) :
    (hL ▸ (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft
        (coherentActionTwoFibreProductSnd G f g) :
      TauCeti.Stack.twoFiberProduct.{u + 1, u}
        ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft f)
        ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft g) ⟶
      (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp A₂.action) =
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
      ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft f)
      ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft g) := by
  have hEqRec :
      ∀ {P Q R : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
        (h : P = Q) (f₁ : Pseudofunctor.StrongTrans P R) (f₂ : Pseudofunctor.StrongTrans Q R),
        (∀ a, HEq (f₁.app a) (f₂.app a)) →
        (∀ {a b} (u : a ⟶ b), HEq (f₁.naturality u) (f₂.naturality u)) →
        (h ▸ f₁ : Pseudofunctor.StrongTrans Q R) = f₂ := by
    intro P Q R h f₁ f₂ happ hnat
    subst h
    dsimp only
    cases f₁ with
    | mk app₁ nat₁ _ _ _ =>
      cases f₂ with
      | mk app₂ nat₂ _ _ _ =>
        have h1 : app₁ = app₂ := funext fun a => eq_of_heq (happ a)
        subst h1
        congr 1
        funext a b u
        exact eq_of_heq (hnat u)
  apply hEqRec hL
  · intro a
    exact heq_of_eq (Category.comp_id _)
  · intro a b u
    refine heq_of_eq ?_
    apply Iso.ext
    apply Cat.Hom₂.ext
    ext x
    let J := (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor
    let L := Grothendieck ((yonedaGrp.obj G) ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)
    let x' : ((CategoryTheory.opOp L).toPseudofunctor.comp
      (TauCeti.Stack.twoFiberProduct.{u + 1, u}
        ((CategoryTheory.unopUnop L).toPseudofunctor.whiskerLeft f)
        ((CategoryTheory.unopUnop L).toPseudofunctor.whiskerLeft g))).obj (J.obj a) := x
    change (((coherentActionTwoFibreProductSnd G f g).naturality (J.map u)).hom.toNatTrans.app x' :) = 𝟙 _
    unfold coherentActionTwoFibreProductSnd
    exact (Pseudofunctor.StrongTrans.comp_naturality_hom_app _ _ (J.map u) x').trans
      (Category.comp_id _)

end HodgeAtoms.Stack
