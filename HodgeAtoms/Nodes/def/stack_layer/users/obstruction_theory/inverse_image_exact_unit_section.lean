module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Functor.KanExtension.Basic
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction

public section

open CategoryTheory

namespace HodgeAtoms.Stack

universe u

/-- The unit-section morphism step in `inverse_image_exact`, isolated. Given `cStar`
exhibiting right Kan extensions along `p2.op` (counit `αStar`), there is a unique
`η : Z2 ⟶ cStar.obj Z1` between the constant integer sheaves whose whiskering along
`p2.op` after `toSheafify`, composed with `αStar Z1`, is the canonical identification
of the two constant presheaves on the square category followed by `toSheafify` on
the first site. No assertion that `η` is an isomorphism is made here, and no smallness
is assumed on `C1`, `C2` or `Sq`. -/
@[blueprint "def.stack_layer.users.obstruction_theory.inverse_image_exact_unit_section"]
theorem inverse_image_exact_unit_section
    {C1 C2 Sq : Type*} [Category C1] [Category C2] [Category Sq]
    {p1 : Sq ⥤ C1} {p2 : Sq ⥤ C2}
    {J1 : GrothendieckTopology C1} {J2 : GrothendieckTopology C2}
    [HasSheafify J1 AddCommGrpCat.{u}] [HasSheafify J2 AddCommGrpCat.{u}]
    {cStar : Sheaf J1 AddCommGrpCat.{u} ⥤ Sheaf J2 AddCommGrpCat.{u}}
    {αStar : ∀ G : Sheaf J1 AddCommGrpCat.{u},
        p2.op ⋙ (sheafToPresheaf J2 AddCommGrpCat.{u}).obj (cStar.obj G) ⟶
          p1.op ⋙ (sheafToPresheaf J1 AddCommGrpCat.{u}).obj G}
    [∀ G : Sheaf J1 AddCommGrpCat.{u},
        ((sheafToPresheaf J2 AddCommGrpCat.{u}).obj (cStar.obj G)).IsRightKanExtension
          (αStar G)] :
    ∃! η : (constantSheaf J2 AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶
        cStar.obj ((constantSheaf J1 AddCommGrpCat.{u}).obj
          (AddCommGrpCat.of (ULift.{u} ℤ))),
      Functor.whiskerLeft p2.op
          (toSheafify J2 ((Functor.const _).obj (AddCommGrpCat.of (ULift.{u} ℤ))) ≫
            (sheafToPresheaf J2 AddCommGrpCat.{u}).map η) ≫
          αStar ((constantSheaf J1 AddCommGrpCat.{u}).obj
            (AddCommGrpCat.of (ULift.{u} ℤ))) =
        ((Functor.constCompWhiskeringLeftIso Sqᵒᵖ p2.op).app
            (AddCommGrpCat.of (ULift.{u} ℤ))).hom ≫
          ((Functor.constCompWhiskeringLeftIso Sqᵒᵖ p1.op).app
            (AddCommGrpCat.of (ULift.{u} ℤ))).inv ≫
          Functor.whiskerLeft p1.op
            (toSheafify J1 ((Functor.const _).obj (AddCommGrpCat.of (ULift.{u} ℤ)))) := by
  set Z : AddCommGrpCat.{u} := AddCommGrpCat.of (ULift.{u} ℤ) with hZ
  set Z1 : Sheaf J1 AddCommGrpCat.{u} :=
    (constantSheaf J1 AddCommGrpCat.{u}).obj Z with hZ1
  set Z2 : Sheaf J2 AddCommGrpCat.{u} :=
    (constantSheaf J2 AddCommGrpCat.{u}).obj Z with hZ2
  -- The right hand side of the displayed equation, as a named morphism.
  set ρ : p2.op ⋙ (Functor.const C2ᵒᵖ).obj Z ⟶
      p1.op ⋙ (sheafToPresheaf J1 AddCommGrpCat.{u}).obj Z1 :=
    ((Functor.constCompWhiskeringLeftIso Sqᵒᵖ p2.op).app Z).hom ≫
      ((Functor.constCompWhiskeringLeftIso Sqᵒᵖ p1.op).app Z).inv ≫
      Functor.whiskerLeft p1.op (toSheafify J1 ((Functor.const C1ᵒᵖ).obj Z)) with hρ
  -- Its lift through the right Kan extension property at `Z1`.
  set θ : (Functor.const C2ᵒᵖ).obj Z ⟶
      (sheafToPresheaf J2 AddCommGrpCat.{u}).obj (cStar.obj Z1) :=
    (((sheafToPresheaf J2 AddCommGrpCat.{u}).obj (cStar.obj Z1)).homEquivOfIsRightKanExtension
      (αStar Z1) ((Functor.const C2ᵒᵖ).obj Z)).symm ρ with hθ
  have hθfac : Functor.whiskerLeft p2.op θ ≫ αStar Z1 = ρ := by
    have h := Equiv.apply_symm_apply
      (((sheafToPresheaf J2 AddCommGrpCat.{u}).obj (cStar.obj Z1)).homEquivOfIsRightKanExtension
        (αStar Z1) ((Functor.const C2ᵒᵖ).obj Z)) ρ
    rw [hθ]
    exact h
  -- Transpose `θ` through the sheafification adjunction on the second site.
  set η : Z2 ⟶ cStar.obj Z1 :=
    ((sheafificationAdjunction J2 AddCommGrpCat.{u}).homEquiv
      ((Functor.const C2ᵒᵖ).obj Z) (cStar.obj Z1)).symm θ with hη
  have hηθ : toSheafify J2 ((Functor.const C2ᵒᵖ).obj Z) ≫
        (sheafToPresheaf J2 AddCommGrpCat.{u}).map η = θ := by
    have h : (sheafificationAdjunction J2 AddCommGrpCat.{u}).homEquiv
        ((Functor.const C2ᵒᵖ).obj Z) (cStar.obj Z1) η = θ := by
      rw [hη]
      exact Equiv.apply_symm_apply _ _
    rw [Adjunction.homEquiv_apply] at h
    exact h
  refine ⟨η, ?_, ?_⟩
  · have h : Functor.whiskerLeft p2.op
        (toSheafify J2 ((Functor.const C2ᵒᵖ).obj Z) ≫
          (sheafToPresheaf J2 AddCommGrpCat.{u}).map η) ≫ αStar Z1 = ρ := by
      rw [hηθ]
      exact hθfac
    exact h.trans hρ
  · intro η' hη'
    have h1 : toSheafify J2 ((Functor.const C2ᵒᵖ).obj Z) ≫
        (sheafToPresheaf J2 AddCommGrpCat.{u}).map η' = θ := by
      apply (((sheafToPresheaf J2 AddCommGrpCat.{u}).obj (cStar.obj Z1)).homEquivOfIsRightKanExtension
        (αStar Z1) ((Functor.const C2ᵒᵖ).obj Z)).injective
      show Functor.whiskerLeft p2.op
          (toSheafify J2 ((Functor.const C2ᵒᵖ).obj Z) ≫
            (sheafToPresheaf J2 AddCommGrpCat.{u}).map η') ≫ αStar Z1 =
        Functor.whiskerLeft p2.op θ ≫ αStar Z1
      rw [hη', hθfac]
    have h2 : (sheafificationAdjunction J2 AddCommGrpCat.{u}).homEquiv
        ((Functor.const C2ᵒᵖ).obj Z) (cStar.obj Z1) η' =
      (sheafificationAdjunction J2 AddCommGrpCat.{u}).homEquiv
        ((Functor.const C2ᵒᵖ).obj Z) (cStar.obj Z1) η := by
      rw [Adjunction.homEquiv_apply, Adjunction.homEquiv_apply, h1, hηθ]
    exact ((sheafificationAdjunction J2 AddCommGrpCat.{u}).homEquiv
      ((Functor.const C2ᵒᵖ).obj Z) (cStar.obj Z1)).injective h2

end HodgeAtoms.Stack
