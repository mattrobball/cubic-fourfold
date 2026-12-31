module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_function_field
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.def.chow.stack_coarse_generic_section_descends_on_substack_field_tests_pointwise
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen_properties
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.substackFunctionField

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- Equality of compatible functions on all field-valued generic tests implies equality on
every reduced generic test scheme. -/
@[blueprint "stack_coarse_generic_section_descends_on_substack_from_field_tests"]
theorem coarseGenericSectionDescendsOnSubstack_fromFieldTests {B : Scheme.{u}} [B.IsSeparated]
    [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X) (ξ : StackPoints X.X) :
    let c := selectedCoarseDenseAffineOpen X W
    let V := c.2.2.1
    letI : IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
    let i := (ClosedSubstack.inclusionOver X W.W).left
    ∀ (s : functionField X.X ξ) (f : substackFunctionField X W),
      (∀ (T : Scheme.{u}) (x : W.W.toStack.toSchPseudofunctor.obj (.mk (op T)))
        (hT : IsReduced T)
        (hx : ∀ t : T, StackPoints.ofObj ((i.app (.mk (op T))).toFunctor.obj x) t = ξ)
        (g : T ⟶ Spec V.functionField),
        IsSpecOfField T →
        c.2.2.2.1.app (op T) (g ≫ V.fromSpecStalk (genericPoint V)) =
          pt c.1.left.obj ((c.2.1.left.app (.mk (op T))).toFunctor.obj x) →
        s.1 ⟨⟨T, (i.app (.mk (op T))).toFunctor.obj x⟩, hT, hx⟩ =
          g.appTop ((Scheme.ΓSpecIso V.functionField).inv f)) →
      ∀ (T : Scheme.{u}) (x : W.W.toStack.toSchPseudofunctor.obj (.mk (op T)))
        (hT : IsReduced T)
        (hx : ∀ t : T, StackPoints.ofObj ((i.app (.mk (op T))).toFunctor.obj x) t = ξ)
        (g : T ⟶ Spec V.functionField),
        c.2.2.2.1.app (op T) (g ≫ V.fromSpecStalk (genericPoint V)) =
          pt c.1.left.obj ((c.2.1.left.app (.mk (op T))).toFunctor.obj x) →
        s.1 ⟨⟨T, (i.app (.mk (op T))).toFunctor.obj x⟩, hT, hx⟩ =
          g.appTop ((Scheme.ΓSpecIso V.functionField).inv f) := by
  dsimp only
  intro s f hfieldTests T x hT hx g hgeneric
  have hpointwise :=
    coarseGenericSectionDescendsOnSubstack_fieldTests_pointwise
      X W ξ s f hfieldTests T x hT hx g hgeneric
  apply sub_eq_zero.mp
  apply (basicOpen_eq_bot_iff _).mp
  rw [Scheme.basicOpen_eq_bot_iff_forall_evaluation_eq_zero]
  intro t
  rw [map_sub, hpointwise t.1, sub_self]

end HodgeAtoms.Stack
