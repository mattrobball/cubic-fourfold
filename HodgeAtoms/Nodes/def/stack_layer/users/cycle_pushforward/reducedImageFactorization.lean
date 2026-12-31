module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_mk
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.exists_integral_closed_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.liftOver
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

/-!
# The reduced image of an integral closed substack under a proper morphism

New-layer restatement (stacks over any base scheme `B`, any universe `u`) of the old
`…cycle_pushforward.reducedImageFactorization` (stated there over `Spec ℂ`; nothing in it uses the
complex numbers). Closed substacks are stacks over `B` through `ClosedSubstack.toStackOver`, their
inclusions morphisms over `B` through `ClosedSubstack.inclusionOver`.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For Deligne–Mumford stacks `X`, `Y`, separated and of finite type over `B`, a proper morphism
`p : X ⟶ Y` over `B` and an integral closed substack `W` of `X`, there are an integral closed
substack `V` of `Y` and a morphism `W ⟶ V` over `B` (with `W`, `V` Deligne–Mumford, separated
and of finite type over `B`) that is proper, whose composite with the inclusion `V ⟶ Y` is
isomorphic to the inclusion `W ⟶ X` followed by `p`, and whose image on point spaces is dense in
`|V|`: a point `(S, x)` of `W` goes to `(S, factor(x))`. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.reducedImageFactorization"]
theorem reducedImageFactorization {B : Scheme.{u}} {X Y : StackOver B}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p)
    (W : IntegralSubstack.IntegralClosedSubstack X) :
    ∃ (V : IntegralSubstack.IntegralClosedSubstack Y)
      (hW : IsDeligneMumford (W.W.toStackOver X).X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack (W.W.toStackOver X) ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack (W.W.toStackOver X))
      (hV : IsDeligneMumford (V.W.toStackOver Y).X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack (V.W.toStackOver Y) ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack (V.W.toStackOver Y))
      (factor : StackOver.Hom (W.W.toStackOver X) (V.W.toStackOver Y)),
      IsProperMorphismDMStacks hW hV factor ∧
      Nonempty (((show W.W.toStack.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from
          factor.left) ≫
          (show V.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
            (V.W.inclusionOver Y).left)) ≅
        (show W.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
          (W.W.inclusionOver X).left) ≫
          (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from p.left)) ∧
      @Dense (dmFiniteTypeProperStacks.points V.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
        {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points V.W.toStack from
            Quot.mk _ ⟨a.S, a.isSpecOfField,
              (factor.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} := by
  have hWp := closedSubstack_inherits_stack_properties X W
  let ιW : StackInGroupoids.Hom W.W.toStack X.X := (W.W.inclusionOver X).left
  let φ : StackInGroupoids.Hom W.W.toStack Y.X := Pseudofunctor.StrongTrans.vcomp ιW p.left
  obtain ⟨g, hgc, hg⟩ := exists_continuous_points_map_mk φ
  let tW : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology _
  let tY : TopologicalSpace (dmFiniteTypeProperStacks.points Y.X) :=
    dmFiniteTypeProperStacks.pointsTopology _
  have hirr : IrreducibleSpace (dmFiniteTypeProperStacks.points W.W.toStack) := W.irreducible
  have hTirr : IsIrreducible (closure (Set.range g)) := by
    have h1 := (IrreducibleSpace.isIrreducible_univ
      (dmFiniteTypeProperStacks.points W.W.toStack)).image g hgc.continuousOn
    rw [Set.image_univ] at h1
    exact h1.closure
  obtain ⟨V, hV⟩ := exists_integralClosedSubstack_of_isClosed_of_isIrreducible Y hY _
    isClosed_closure hTirr
  have hVp := closedSubstack_inherits_stack_properties Y V
  have hmem := IntegralClosedSubstack.map_mem_of_fieldPoints W φ V.W (fun a =>
    (hV ⟨a.S, a.isSpecOfField, (φ.app ⟨op a.S⟩).toFunctor.obj a.x⟩).2
      (subset_closure ⟨_, hg a⟩))
  let factor : StackOver.Hom (W.W.toStackOver X) (V.W.toStackOver Y) :=
    W.W.liftOver V.W p hmem
  have hfac := V.W.lift_comp_inclusion φ hmem
  have e : Nonempty (((show W.W.toStack.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from
        factor.left) ≫
        (show V.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
          (V.W.inclusionOver Y).left)) ≅
      (show W.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
        (W.W.inclusionOver X).left) ≫
        (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from p.left)) :=
    ⟨eqToIso hfac⟩
  refine ⟨V, hWp, hVp, factor,
    isProperMorphismDMStacks_of_closedSubstacks hX hY p hp W.W V.W hWp hVp factor e, e, ?_⟩
  let tV : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology _
  obtain ⟨i, hi, hi'⟩ := V.W.exists_isClosedEmbedding_points
  have hrange : ∀ z, i z ∈ closure (Set.range g) := by
    intro z
    induction z using Quot.ind with
    | mk b =>
      have h2 := hi' ⟨b.S, b.isSpecOfField, b.x⟩
      refine h2 ▸ ?_
      exact (hV ⟨b.S, b.isSpecOfField, b.x.obj⟩).1 b.x.property
  refine dense_iff_closure_eq.2 (Set.eq_univ_of_forall fun z => ?_)
  rw [hi.isEmbedding.closure_eq_preimage_closure_image]
  refine closure_mono ?_ (hrange z)
  rintro _ ⟨y, rfl⟩
  induction y using Quot.ind with
  | mk b =>
    refine ⟨_, ⟨⟨b.S, b.isSpecOfField, b.x⟩, rfl⟩, ?_⟩
    exact (hi' ⟨b.S, b.isSpecOfField, (factor.left.app ⟨op b.S⟩).toFunctor.obj b.x⟩).trans
      (hg ⟨b.S, b.isSpecOfField, b.x⟩).symm

end HodgeAtoms.Stack
