module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_function_field
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_section_descends_on_substack_field_tests
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_section_descends_on_substack_from_field_tests
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen_properties
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.substackFunctionField

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- A compatible family of functions on the residual gerbe of `ξ` is induced by one element
of the function field `κ(W)`, on objects of `W` sent to `ξ` whose coarse image factors
through the generic point of the selected coarse dense affine open of `W`. The closure of
`ξ` is the image, in the points of `X`, of a surjective étale atlas of `W` via the
inclusion `W → X`. -/
@[blueprint "stack_coarse_generic_section_descends_on_substack"]
theorem coarseGenericSectionDescendsOnSubstack {B : Scheme.{u}} [B.IsSeparated]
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
          c.2.2.2.1.app (op T) (g ≫ V.fromSpecStalk (genericPoint V)) =
            pt c.1.left.obj ((c.2.1.left.app (.mk (op T))).toFunctor.obj x) →
      s.1 ⟨⟨T, (i.app (.mk (op T))).toFunctor.obj x⟩, hT, hx⟩ =
            g.appTop ((Scheme.ΓSpecIso V.functionField).inv f) := by
  dsimp only
  intro s
  obtain ⟨f, hf⟩ := coarseGenericSectionDescendsOnSubstack_fieldTests X W ξ hξ s
  refine ⟨f, ?_⟩
  exact coarseGenericSectionDescendsOnSubstack_fromFieldTests X W ξ s f hf

end HodgeAtoms.Stack
