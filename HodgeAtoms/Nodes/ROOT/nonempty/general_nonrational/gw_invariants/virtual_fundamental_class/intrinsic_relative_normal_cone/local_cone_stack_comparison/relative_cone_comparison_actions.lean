module


public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_actions_public.totalIdComp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
public import Mathlib.CategoryTheory.FiberedCategory.HomLift
public import Mathlib.CategoryTheory.Groupoid.Discrete
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal









lemma coGrothendieck_eqToHom_base {C : Type*} [Category* C]
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat} {a b : F.CoGrothendieck} (h : a = b) :
    (eqToHom h).base = eqToHom (congrArg Pseudofunctor.CoGrothendieck.base h) := by
  subst h
  rfl


lemma totalIdComp_overBase {T : Scheme.{0}}
    {F₀ F₁ F₂ : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {Z₀ Z₁ Z₂ : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (f₀₁ : F₀ ⟶ F₁) (f₁₂ : F₁ ⟶ F₂)
    (φ₀₁ : Z₀ ⟶ Z₁) (φ₁₂ : Z₁ ⟶ Z₂)
    (c₀ : Z₀.CoGrothendieck ⥤ F₀.CoGrothendieck)
    (c₁ : Z₁.CoGrothendieck ⥤ F₁.CoGrothendieck)
    (c₂ : Z₂.CoGrothendieck ⥤ F₂.CoGrothendieck)
    (e₁ : c₀ ⋙ Pseudofunctor.CoGrothendieck.map f₀₁ ≅
      Pseudofunctor.CoGrothendieck.map φ₀₁ ⋙ c₁)
    (e₂ : c₁ ⋙ Pseudofunctor.CoGrothendieck.map f₁₂ ≅
      Pseudofunctor.CoGrothendieck.map φ₁₂ ⋙ c₂)
    (he₁ : ∀ x, Functor.IsHomLift (Over.forget T) (𝟙 x.base) (e₁.hom.app x).base)
    (he₂ : ∀ x, Functor.IsHomLift (Over.forget T) (𝟙 x.base) (e₂.hom.app x).base)
    (hc₀ : ∀ x : Z₀.CoGrothendieck, (c₀.obj x).base.left = x.base)
    (hc₂ : ∀ x : Z₂.CoGrothendieck, (c₂.obj x).base.left = x.base)
    (x : Z₀.CoGrothendieck) :
    Functor.IsHomLift (Over.forget T) (𝟙 x.base)
      ((totalIdComp f₀₁ f₁₂ φ₀₁ φ₁₂ c₀ c₁ c₂ e₁ e₂).hom.app x).base := by
  dsimp only [totalIdComp, Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Pseudofunctor.CoGrothendieck.categoryStruct_comp_base,
    Pseudofunctor.CoGrothendieck.map_map_base]
  have h1 : Functor.IsHomLift (Over.forget T) (𝟙 x.base)
      ((Pseudofunctor.CoGrothendieck.mapCompIso f₀₁ f₁₂).hom.app (c₀.obj x)).base := by
    have hEq : (Pseudofunctor.CoGrothendieck.map (f₀₁ ≫ f₁₂)).obj (c₀.obj x) =
        (Pseudofunctor.CoGrothendieck.map f₀₁ ⋙ Pseudofunctor.CoGrothendieck.map f₁₂).obj
          (c₀.obj x) := by
      simp [Pseudofunctor.CoGrothendieck.map]
    have hmap : (Pseudofunctor.CoGrothendieck.mapCompIso f₀₁ f₁₂).hom.app (c₀.obj x) =
        eqToHom hEq := rfl
    rw [hmap, coGrothendieck_eqToHom_base]
    exact IsHomLift.eqToHom_domain_lift_id _ (hc₀ x)
  have h2 : Functor.IsHomLift (Over.forget T) (𝟙 x.base) (e₁.hom.app x).base := he₁ x
  have h3 : Functor.IsHomLift (Over.forget T) (𝟙 x.base)
      (e₂.hom.app ((Pseudofunctor.CoGrothendieck.map φ₀₁).obj x)).base :=
    he₂ ((Pseudofunctor.CoGrothendieck.map φ₀₁).obj x)
  have h4 : Functor.IsHomLift (Over.forget T) (𝟙 x.base)
      (c₂.map ((Pseudofunctor.CoGrothendieck.mapCompIso φ₀₁ φ₁₂).inv.app x)).base := by
    have hEq : (Pseudofunctor.CoGrothendieck.map φ₀₁ ⋙ Pseudofunctor.CoGrothendieck.map φ₁₂).obj x =
        (Pseudofunctor.CoGrothendieck.map (φ₀₁ ≫ φ₁₂)).obj x := by
      simp [Pseudofunctor.CoGrothendieck.map]
    have hmap : (Pseudofunctor.CoGrothendieck.mapCompIso φ₀₁ φ₁₂).inv.app x = eqToHom hEq := rfl
    rw [hmap, eqToHom_map c₂ hEq, coGrothendieck_eqToHom_base]
    exact IsHomLift.eqToHom_domain_lift_id _
      (hc₂ ((Pseudofunctor.CoGrothendieck.map φ₀₁ ⋙ Pseudofunctor.CoGrothendieck.map φ₁₂).obj x))
  have h34 : Functor.IsHomLift (Over.forget T) (𝟙 x.base)
      ((e₂.hom.app ((Pseudofunctor.CoGrothendieck.map φ₀₁).obj x)).base ≫
        (c₂.map ((Pseudofunctor.CoGrothendieck.mapCompIso φ₀₁ φ₁₂).inv.app x)).base) :=
    @IsHomLift.comp_of_lift_id _ _ _ _ (Over.forget T) x.base _ _ _ _ _ h3 h4
  have h234 : Functor.IsHomLift (Over.forget T) (𝟙 x.base)
      ((e₁.hom.app x).base ≫
        (e₂.hom.app ((Pseudofunctor.CoGrothendieck.map φ₀₁).obj x)).base ≫
        (c₂.map ((Pseudofunctor.CoGrothendieck.mapCompIso φ₀₁ φ₁₂).inv.app x)).base) :=
    @IsHomLift.comp_of_lift_id _ _ _ _ (Over.forget T) x.base _ _ _ _ _ h2 h34
  exact @IsHomLift.comp_of_lift_id _ _ _ _ (Over.forget T) x.base _ _ _ _ _ h1 h234







end HodgeAtoms.Stack
