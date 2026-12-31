module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_function_field
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_section_descends_on_substack_generic_field_test_exists
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_section_descends_on_substack_field_test_value
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_section_descends_on_substack_field_test_propagation
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen_properties
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.substackFunctionField

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- A compatible function on the generic residual gerbe is represented by one rational
function when tested on field-valued objects. -/
@[blueprint "stack_coarse_generic_section_descends_on_substack_field_tests"]
theorem coarseGenericSectionDescendsOnSubstack_fieldTests {B : Scheme.{u}} [B.IsSeparated]
    [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X) (ξ : StackPoints X.X)
    (hξ : ∃ (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) W.W.toStack),
      IsRepresentableWith (HoldsViaSome @Etale) t ∧
      IsRepresentableWith (HoldsViaSome @Surjective) t ∧
      closure {ξ} = Set.range (StackPoints.ofScheme
        (t.vcomp (ClosedSubstack.inclusionOver X W.W).left))) :
    let c := selectedCoarseDenseAffineOpen X W
    let V := c.2.2.1
    letI : IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
    let i := (ClosedSubstack.inclusionOver X W.W).left
    ∀ s : functionField X.X ξ,
      ∃ f : substackFunctionField X W,
        ∀ (T : Scheme.{u}) (x : W.W.toStack.toSchPseudofunctor.obj (.mk (op T)))
          (hT : IsReduced T)
          (hx : ∀ t : T, StackPoints.ofObj ((i.app (.mk (op T))).toFunctor.obj x) t = ξ)
          (g : T ⟶ Spec V.functionField),
          IsSpecOfField T →
          c.2.2.2.1.app (op T) (g ≫ V.fromSpecStalk (genericPoint V)) =
            pt c.1.left.obj ((c.2.1.left.app (.mk (op T))).toFunctor.obj x) →
          s.1 ⟨⟨T, (i.app (.mk (op T))).toFunctor.obj x⟩, hT, hx⟩ =
            g.appTop ((Scheme.ΓSpecIso V.functionField).inv f) := by
  classical
  dsimp only
  intro s
  obtain ⟨T₀, x₀, hT₀, hx₀, g₀, hField₀, hGeneric₀⟩ :=
    coarseGenericSectionDescendsOnSubstack_genericFieldTestExists X W ξ hξ
  obtain ⟨f, hValue₀⟩ :=
    coarseGenericSectionDescendsOnSubstack_fieldTestValue X W ξ hξ
      s T₀ x₀ hT₀ hx₀ g₀ hField₀ hGeneric₀
  refine ⟨f, ?_⟩
  exact coarseGenericSectionDescendsOnSubstack_fieldTestPropagation
    X W ξ s T₀ x₀ hT₀ hx₀ g₀ f hField₀ hGeneric₀ hValue₀

end HodgeAtoms.Stack
