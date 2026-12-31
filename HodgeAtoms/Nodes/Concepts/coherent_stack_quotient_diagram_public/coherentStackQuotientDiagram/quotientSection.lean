module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_stack_action_quotient
import TauCeti.CategoryTheory.Category.Cat

public section

open CategoryTheory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.CoherentStackActionQuotient

universe u v w z r

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {G : Cᵒᵖ ⥤ GrpCat.{r}} {X : StackInGroupoidsOn.{u, v, w, z} J}
    {A : CoherentGroupPresheafAction G X.val} (Q : CoherentStackActionQuotient A)

set_option quotPrecheck false in
local notation "proj" =>
  (Grothendieck.forget (G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor

/-- Isomorphic restrictions to the quotient cocone give isomorphic maps of stacks. -/
theorem iso_of_whiskerIso (Z : StackInGroupoidsOn.{u, v, w, z} J)
    (f g : Q.stack.val ⟶ Z.val)
    (isoQ : Q.quotient ≫ (proj).whiskerLeft f ≅ Q.quotient ≫ (proj).whiskerLeft g) :
    Nonempty (f ≅ g) := by
  obtain ⟨ν, -, -⟩ := Q.fullyFaithful Z f g isoQ.hom
  have isoApp (a : LocallyDiscrete Cᵒᵖ) : IsIso (ν.as.app a) := by
    have : IsGroupoid (Z.val.obj a) := Z.property.1 a.as
    exact Cat.Hom₂.isIso_of_isIso_app (ν.as.app a)
  have : IsIso ν := Pseudofunctor.StrongTrans.isIso_of_isIso_app ν
  exact ⟨asIso ν⟩

/-- A map from a cocone to the universal quotient has a section which itself
respects the cocones. -/
theorem exists_section_of_coconeIso (P : StackInGroupoidsOn.{u, v, w, z} J)
    (q : A.action ⟶ (proj).comp P.val) (d : P.val ⟶ Q.stack.val)
    (hd : q ≫ (proj).whiskerLeft d ≅ Q.quotient) :
    ∃ e : Q.stack.val ⟶ P.val, Nonempty (Q.quotient ≫ (proj).whiskerLeft e ≅ q) ∧
      Nonempty (e ≫ d ≅ 𝟙 Q.stack.val) := by
  obtain ⟨e, ⟨he⟩⟩ := Q.essSurj P q
  refine ⟨e, ⟨he⟩, Q.iso_of_whiskerIso Q.stack (e ≫ d) (𝟙 _) ?_⟩
  exact Bicategory.whiskerLeftIso Q.quotient ((proj).whiskerLeftComp e d) ≪≫
    (Bicategory.associator Q.quotient ((proj).whiskerLeft e) ((proj).whiskerLeft d)).symm ≪≫
    Bicategory.whiskerRightIso he ((proj).whiskerLeft d) ≪≫ hd ≪≫
    (Bicategory.rightUnitor Q.quotient).symm ≪≫
    Bicategory.whiskerLeftIso Q.quotient ((proj).whiskerLeftId Q.stack.val).symm

end HodgeAtoms.CoherentStackActionQuotient
