module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_section_functor
import all HodgeAtoms.Nodes.«def».stack_layer.grothendieck_section_functor
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import Mathlib.CategoryTheory.FiberedCategory.HomLift

public section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

universe w z v u v' u'

/-- The section functor commutes with strong transformations over every label. -/
theorem grothSectionFunctor_naturality {B : Type u} [Category.{v} B]
    {P Q : LocallyDiscrete B ⥤ᵖ Cat.{w, z}}
    [ha : ∀ b, IsGroupoid (P.obj b)] [hg : ∀ b, IsGroupoid (Q.obj b)]
    {C : Type u'} [Category.{v'} C] (L : Cᵒᵖ ⥤ B) (α : P ⟶ Q) :
    ∃ e : grothSectionFunctor P L ⋙ Pseudofunctor.Grothendieck.map α ≅
        (Pseudofunctor.CoGrothendieck.map (L.toPseudofunctor.whiskerLeft α)).op ⋙
          grothSectionFunctor Q L,
      ∀ d, (Pseudofunctor.Grothendieck.forget Q).IsHomLift
        (𝟙 (L.obj (op d.unop.base))) (e.hom.app d) := by
  refine ⟨NatIso.ofComponents (fun d => Iso.refl _) (fun {a b} φ => ?_), fun d => ?_⟩
  · refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    change (Pseudofunctor.Grothendieck.map α).map ((grothSectionFunctor P L).map φ) =
      (grothSectionFunctor Q L).map
        ((Pseudofunctor.CoGrothendieck.map (L.toPseudofunctor.whiskerLeft α)).op.map φ)
    refine Pseudofunctor.Grothendieck.Hom.ext _ _ rfl ?_
    refine (Category.id_comp _).trans ?_
    symm
    refine @IsIso.inv_eq_of_hom_inv_id _ _ _ _ _ ((hg _).all_isIso _) _ ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) ((Cat.Hom.toNatIso (α.naturality _)).hom_inv_id_app_assoc _ _)).trans ?_
    refine (Functor.map_comp _ _ _).symm.trans ?_
    have : IsIso φ.unop.fiber := (ha _).all_isIso _
    exact (congrArg _ (IsIso.hom_inv_id φ.unop.fiber)).trans (CategoryTheory.Functor.map_id _ _)
  · refine IsHomLift.of_fac' _ _ _ rfl rfl ?_
    change 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
    simp

end HodgeAtoms.Stack
