module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.grothendieck_section_functor
import all HodgeAtoms.Nodes.def.stack_layer.grothendieck_section_functor
public import HodgeAtoms.Nodes.def.stack_layer.labelled_total_category
import all HodgeAtoms.Nodes.def.stack_layer.labelled_total_category

public noncomputable section

open CategoryTheory Opposite
open CategoryTheory.Pseudofunctor
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u v w z u' v' u'' v'' u₃ v₃

variable {D : Type u} [Category.{v} D]

/-- A contravariant total category with groupoid fibres is equivalent, after reversing the
arrow direction and inverting the fibre component, to the covariant Grothendieck construction
on the opposite of the base. -/
abbrev labelledTotalToGrothOpp (P : LocallyDiscrete D ⥤ᵖ Cat.{w, z})
    [∀ d, IsGroupoid (P.obj d)] :
    LabelledTotal P ⥤ (Pseudofunctor.Grothendieck P)ᵒᵖ :=
  (grothSectionFunctor P (unopUnop D)).rightOp

/-- Precomposing the opposite total-category functor with the inclusion of the identity
section gives the opposite of the section functor. -/
theorem labelledTotalInclusion_comp_labelledTotalToGrothOpp
    (P : LocallyDiscrete D ⥤ᵖ Cat.{w, z}) [∀ d, IsGroupoid (P.obj d)]
    {C : Type u'} [Category.{v'} C] (L : Cᵒᵖ ⥤ D) :
    labelledTotalInclusion P L ⋙ labelledTotalToGrothOpp P =
      (grothSectionFunctor P L).rightOp := by
  rfl

/-- Reversing composition with the opposite of a section functor recovers composition with
the section functor on the opposite of the source. -/
theorem leftOp_comp_rightOp {C : Type u'} [Category.{v'} C]
    {G : Type u₃} [Category.{v₃} G] (S : Cᵒᵖ ⥤ G)
    {E : Type u''} [Category.{v''} E] (V : E ⥤ C) :
    (V ⋙ S.rightOp).leftOp = V.op ⋙ S := by
  rfl

/-- A natural transformation in the labelled total category over the identity section, read
between two pullbacks, gives a natural transformation between the corresponding section
functors in the covariant Grothendieck construction. -/
abbrev translateOfLabelledHom
    (P : LocallyDiscrete D ⥤ᵖ Cat.{w, z}) [∀ d, IsGroupoid (P.obj d)]
    {C : Type u'} [Category.{v'} C] (L : Cᵒᵖ ⥤ D)
    {E : Type u''} [Category.{v''} E]
    (V₁ V₂ : E ⥤ (L.toPseudofunctor.comp P).CoGrothendieck)
    (trans : (V₂ ⋙ (grothSectionFunctor P L).rightOp) ⟶
             (V₁ ⋙ (grothSectionFunctor P L).rightOp)) :
    (V₁.op ⋙ grothSectionFunctor P L) ⟶ (V₂.op ⋙ grothSectionFunctor P L) :=
  NatTrans.leftOp trans

/-- The component of `translateOfLabelledHom` is the opposite of the given component. -/
theorem translateOfLabelledHom_app
    (P : LocallyDiscrete D ⥤ᵖ Cat.{w, z}) [∀ d, IsGroupoid (P.obj d)]
    {C : Type u'} [Category.{v'} C] (L : Cᵒᵖ ⥤ D)
    {E : Type u''} [Category.{v''} E]
    (V₁ V₂ : E ⥤ (L.toPseudofunctor.comp P).CoGrothendieck)
    (trans : (V₂ ⋙ (grothSectionFunctor P L).rightOp) ⟶
             (V₁ ⋙ (grothSectionFunctor P L).rightOp))
    (z : E) :
    (translateOfLabelledHom P L V₁ V₂ trans).app (op z) = (trans.app z).unop := by
  rfl

end HodgeAtoms.Stack
