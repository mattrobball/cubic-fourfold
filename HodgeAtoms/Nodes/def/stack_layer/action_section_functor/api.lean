module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.action_section_functor
public import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_section_functor
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import all HodgeAtoms.Nodes.«def».stack_layer.action_section_functor
import all HodgeAtoms.Nodes.«def».stack_layer.grothendieck_section_functor

public section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

universe w z v u r

namespace HodgeAtoms

variable {C : Type u} [Category.{v} C] {G : Cᵒᵖ ⥤ GrpCat.{r}}
  {F F' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}

/-- The section functor is natural for an equivariant map of coherent actions. -/
theorem actionSectionFunctor_naturality (A : CoherentGroupPresheafAction G F)
    (A' : CoherentGroupPresheafAction G F') (hF : ∀ U : Cᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hF' : ∀ U : Cᵒᵖ, IsGroupoid (F'.obj ⟨U⟩)) (α : A.action ⟶ A'.action) :
    ∃ e : actionSectionFunctor A hF ⋙ Pseudofunctor.Grothendieck.map α ≅
        (Pseudofunctor.CoGrothendieck.map (show F ⟶ F' from A.restrict ▸ A'.restrict ▸
          G.singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α)).op ⋙
          actionSectionFunctor A' hF',
      ∀ z, (Pseudofunctor.Grothendieck.forget A'.action).IsHomLift
        (𝟙 (G.singleObjSection.toFunctor.obj (op z.unop.base))) (e.hom.app z) := by
  obtain ⟨act, rfl⟩ := A
  obtain ⟨act', rfl⟩ := A'
  have ha : ∀ b, IsGroupoid (act.obj b) :=
    fun b => action_fiber_isGroupoid ⟨act, rfl⟩ hF b.as
  have hg : ∀ b, IsGroupoid (act'.obj b) :=
    fun b => action_fiber_isGroupoid ⟨act', rfl⟩ hF' b.as
  refine ⟨NatIso.ofComponents (fun z => Iso.refl _) (fun {a b} φ => ?_), fun z => ?_⟩
  · refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    change (Pseudofunctor.Grothendieck.map α).map
        ((Stack.grothSectionFunctor act G.singleObjSection.toFunctor).map φ) =
      (Stack.grothSectionFunctor act' G.singleObjSection.toFunctor).map
        ((Pseudofunctor.CoGrothendieck.map
          (G.singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α)).op.map φ)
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

/-- The action section functor of the coherent action with underlying pseudofunctor `act`
and identity restriction equality is the Grothendieck section functor of `act` along the
unit labels. -/
theorem actionSectionFunctor_mk_eq_grothSectionFunctor
    (act : LocallyDiscrete
      (Grothendieck (G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{w, z})
    (hF : ∀ U : Cᵒᵖ, IsGroupoid
      ((G.singleObjSection.toFunctor.toPseudofunctor.comp act).obj ⟨U⟩))
    [∀ b, IsGroupoid (act.obj b)] :
    actionSectionFunctor ⟨act, rfl⟩ hF =
      Stack.grothSectionFunctor act G.singleObjSection.toFunctor := by
  change Stack.grothSectionFunctor act G.singleObjSection.toFunctor =
    Stack.grothSectionFunctor act G.singleObjSection.toFunctor
  rfl

end HodgeAtoms
