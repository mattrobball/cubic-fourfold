module

public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import Mathlib.CategoryTheory.Bicategory.Strict.Basic

/-!
# The cell of two pasted squares which commute on the nose
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Whiskering an identification on the left gives an identification. -/
private theorem whiskerLeftIso_eqToIso {𝓑 : Type*} [Bicategory 𝓑] {a b c : 𝓑} (g : a ⟶ b)
    {p q : b ⟶ c} (e : p = q) :
    Bicategory.whiskerLeftIso g (eqToIso e) = eqToIso (congrArg (g ≫ ·) e) := by
  subst e
  apply Iso.ext
  exact Bicategory.whiskerLeft_id _ _

/-- Whiskering an identification on the right gives an identification. -/
private theorem whiskerRightIso_eqToIso {𝓑 : Type*} [Bicategory 𝓑] {a b c : 𝓑}
    {p q : a ⟶ b} (e : p = q) (g : b ⟶ c) :
    Bicategory.whiskerRightIso (eqToIso e) g = eqToIso (congrArg (· ≫ g) e) := by
  subst e
  apply Iso.ext
  exact Bicategory.id_whiskerRight _ _

/-- Composites of identifications are identifications. -/
private theorem eqToIso_paste {𝒜 : Type*} [Category* 𝒜] {a b c d e f : 𝒜} (h₁ : a = b)
    (h₂ : b = c) (h₃ : d = c) (h₄ : d = e) (h₅ : e = f) (h : a = f) :
    (eqToIso h₁).trans ((eqToIso h₂).trans ((eqToIso h₃).symm.trans ((eqToIso h₄).trans
      (eqToIso h₅)))) = eqToIso h := by
  subst h₁ h₂ h₃ h₄ h₅
  apply Iso.ext
  simp

/-- The associators of strong transformations of category-valued pseudofunctors are
identifications. -/
private theorem associator_eqToIso {F G H K : SchPseudofunctor.{u}} (f : F ⟶ G) (g : G ⟶ H)
    (h : H ⟶ K) (e : (f ≫ g) ≫ h = f ≫ g ≫ h) :
    Bicategory.associator f g h = eqToIso e := by
  apply Iso.ext
  refine Pseudofunctor.StrongTrans.homCategory.ext fun b => ?_
  rw [eqToIso.hom, Pseudofunctor.StrongTrans.eqToHom_as_app,
    Pseudofunctor.StrongTrans.associator_hom_as_app, Bicategory.Strict.associator_eqToIso]
  rfl

/-- The unitors of a strong transformation of category-valued pseudofunctors compose to an
identification. -/
theorem unitors_eqToIso {F G : SchPseudofunctor.{u}} (f : F ⟶ G)
    (e : 𝟙 F ≫ f = f ≫ 𝟙 G) :
    (Bicategory.leftUnitor f).trans (Bicategory.rightUnitor f).symm = eqToIso e := by
  apply Iso.ext
  refine Pseudofunctor.StrongTrans.homCategory.ext fun b => ?_
  rw [eqToIso.hom, Pseudofunctor.StrongTrans.eqToHom_as_app]
  change (Bicategory.leftUnitor (f.app b)).hom ≫ (Bicategory.rightUnitor (f.app b)).inv = _
  rw [Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom,
    eqToIso.inv, eqToHom_trans]

/-- The cell of two pasted squares which commute on the nose is the identification. -/
theorem pastedCell_eqToIso {X S X' S' X'' S'' : SchPseudofunctor.{u}}
    {f : X ⟶ S} {f' : X' ⟶ S'} {f'' : X'' ⟶ S''} {g : X' ⟶ X} {h : S' ⟶ S} {g' : X'' ⟶ X'}
    {h' : S'' ⟶ S'} (e : g ≫ f = f' ≫ h) (e' : g' ≫ f' = f'' ≫ h')
    (E : (g' ≫ g) ≫ f = f'' ≫ h' ≫ h) :
    (Bicategory.associator g' g f).trans ((Bicategory.whiskerLeftIso g' (eqToIso e)).trans
      ((Bicategory.associator g' f' h).symm.trans
        ((Bicategory.whiskerRightIso (eqToIso e') h).trans
          (Bicategory.associator f'' h' h)))) = eqToIso E := by
  have as : ∀ {F G H K : SchPseudofunctor.{u}} (a : F ⟶ G) (b : G ⟶ H) (c : H ⟶ K),
      (a ≫ b) ≫ c = a ≫ b ≫ c := fun a b c => strongTrans_vcomp_assoc a b c
  rw [associator_eqToIso g' g f (as _ _ _), associator_eqToIso g' f' h (as _ _ _),
    associator_eqToIso f'' h' h (as _ _ _), whiskerLeftIso_eqToIso, whiskerRightIso_eqToIso]
  exact eqToIso_paste _ _ _ _ _ _

end HodgeAtoms.Stack
