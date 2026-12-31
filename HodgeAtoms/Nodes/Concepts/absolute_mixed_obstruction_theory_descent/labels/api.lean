module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.coherent_action_unit_labelled_diagram
public import HodgeAtoms.Nodes.«def».stack_layer.action_section_functor
import all HodgeAtoms.Nodes.Concepts.grothendieck_lift_over_composite
import all HodgeAtoms.Nodes.Concepts.marked_grothendieck_transport
import all HodgeAtoms.Nodes.«def».stack_layer.action_section_functor
import all HodgeAtoms.Nodes.«def».stack_layer.grothendieck_section_functor

public section

open CategoryTheory Opposite
open scoped Bicategory

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- Transporting both endpoints and the fibre component over the
specified equality of base functors recovers the original arrow. -/
theorem markedGrothendieck_roundtrip {C D : Type*} [Category* C] [Category* D]
    {A : LocallyDiscrete C ⥤ᵖ Cat} (L : D ⥤ A.Grothendieck) (b : D ⥤ C)
    (h : L ⋙ Pseudofunctor.Grothendieck.forget A = b) :
    let V (x : D) : A.Grothendieck :=
      ⟨b.obj x, (eqToHom (congrArg (fun c : C => A.obj ⟨c⟩)
        (Functor.congr_obj h x))).toFunctor.obj (L.obj x).fiber⟩
    (∀ x, V x = L.obj x) ∧ ∀ {x y : D} (f : x ⟶ y),
      HEq (show V x ⟶ V y from ⟨b.map f, markedGrothendieckTransport L b h f⟩) (L.map f) := by
  subst b
  exact ⟨fun _ => rfl, fun _ => HEq.rfl⟩

/-- Applying the unit-label section to the underlying diagram of
an evaluation with unit labels recovers the entire evaluation functor. -/
theorem unitLabelledDiagram_actionSection {C D : Type*} [Category* C] [Category* D]
    {G : Cᵒᵖ ⥤ GrpCat} {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat}
    (A : CoherentGroupPresheafAction G F) (hF : ∀ x : Cᵒᵖ, IsGroupoid (F.obj ⟨x⟩))
    (b : D ⥤ C) (e : Dᵒᵖ ⥤ A.action.Grothendieck)
    (h : e ⋙ Pseudofunctor.Grothendieck.forget A.action = b.op ⋙ G.singleObjSection.toFunctor) :
    (coherentActionUnitLabelledDiagram A hF b e h).val.op ⋙ actionSectionFunctor A hF = e := by
  obtain ⟨a, rfl⟩ := A
  let j := G.singleObjSection.toFunctor
  letI : ∀ c, IsGroupoid (a.obj c) := fun c =>
    action_fiber_isGroupoid (⟨a, rfl⟩ : CoherentGroupPresheafAction G _) hF c.as
  obtain ⟨ho, hm⟩ := markedGrothendieck_roundtrip e (b.op ⋙ j) h
  refine Functor.hext ho ?_
  intro x y f
  refine HEq.trans (heq_of_eq ?_) (hm f)
  refine Pseudofunctor.Grothendieck.Hom.ext _ _ rfl ?_
  rw [eqToHom_refl, Category.id_comp]
  change inv (inv (markedGrothendieckTransport e (b.op ⋙ j) h f)) =
    markedGrothendieckTransport e (b.op ⋙ j) h f
  exact IsIso.inv_inv

end HodgeAtoms
