module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack.top
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.closed_substack_properties.closed_substack_is_separated
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.closed_substack_properties.closed_substack_is_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.closed_substack_properties.closed_substack_is_delignemumford
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.integral_closed_substack_whole_properties
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open CategoryTheory.Limits
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.IntegralSubstack

universe u



/-- For an integral closed substack `W` of a stack `Y` over a scheme `B`, viewing `W` itself as a
stack over `B` via `ClosedSubstack.toStackOver`, `W` is separated, of finite type and
Deligne–Mumford over `B`, and its whole closed substack has irreducible point space, admits an étale
surjective scheme atlas, and has every étale surjective scheme atlas reduced of topological Krull
dimension equal to `W.dimension`. -/
@[blueprint "integral_closed_substack_whole_properties"]
theorem integralClosedSubstack_whole_properties {B : Scheme.{u}} (Y : StackOver B)
    (W : IntegralClosedSubstack Y) :
    let Wtop : ClosedSubstack (W.W.toStackOver Y).X :=
      ClosedSubstack.top W.W.toStack
    dmFiniteTypeProperStacks.IsSeparatedStack (W.W.toStackOver Y) ∧
    dmFiniteTypeProperStacks.IsFiniteTypeStack (W.W.toStackOver Y) ∧
    IsDeligneMumford (W.W.toStackOver Y).X ∧
    (letI : TopologicalSpace (dmFiniteTypeProperStacks.points Wtop.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology Wtop.toStack
    IrreducibleSpace (dmFiniteTypeProperStacks.points Wtop.toStack)) ∧
    (∃ (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) Wtop.toStack),
      IsRepresentableWith (HoldsViaSome @Etale) p ∧
      IsRepresentableWith (HoldsViaSome @Surjective) p) ∧
    (∀ (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) Wtop.toStack),
      IsRepresentableWith (HoldsViaSome @Etale) p →
      IsRepresentableWith (HoldsViaSome @Surjective) p →
        IsReduced U) ∧
    (∀ (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) Wtop.toStack),
      IsRepresentableWith (HoldsViaSome @Etale) p →
      IsRepresentableWith (HoldsViaSome @Surjective) p →
        topologicalKrullDim U = W.dimension) := by
  have hsep : dmFiniteTypeProperStacks.IsSeparatedStack (W.W.toStackOver Y) :=
    closedSubstack_is_separated Y W
  have hft : dmFiniteTypeProperStacks.IsFiniteTypeStack (W.W.toStackOver Y) :=
    closedSubstack_is_finite_type Y W
  have hdm : IsDeligneMumford (W.W.toStackOver Y).X :=
    closedSubstack_is_delignemumford Y W
  intro Wtop
  have hV : Wtop.objects.prop = ⊤ := ClosedSubstack.top_objects_prop _
  haveI hI : (Wtop.objects : W.W.toStack.toSchPseudofunctor.ObjectProperty).IsClosedUnderMapObj :=
    Wtop.isClosedUnderMapObj
  refine ⟨hsep, hft, hdm, ?_, ?_, ?_, ?_⟩
  · exact closedSubstackTop_pointsIrreducible hV W.irreducible
  · obtain ⟨u, p, hpe, hps⟩ := W.etaleAtlas_exists
    have hmem : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (w : (schemeStack u).toSchPseudofunctor.obj T),
        Wtop.objects.prop T ((p.app T).toFunctor.obj w) := by
      intro T w
      rw [hV]
      trivial
    refine ⟨u, Wtop.lift p hmem, ?_, ?_⟩
    · exact (closedSubstackTop_repIff hI hV (Wtop.lift_comp_inclusion p hmem).symm _).mp hpe
    · exact (closedSubstackTop_repIff hI hV (Wtop.lift_comp_inclusion p hmem).symm _).mp hps
  · intro u p' hpe' hps'
    exact W.etaleAtlases_reduced u
      (Pseudofunctor.StrongTrans.vcomp p'
        (Pseudofunctor.ObjectProperty.ι
          (Wtop.objects : W.W.toStack.toSchPseudofunctor.ObjectProperty)))
      ((closedSubstackTop_repIff hI hV rfl _).mpr hpe')
      ((closedSubstackTop_repIff hI hV rfl _).mpr hps')
  · intro u p' hpe' hps'
    exact W.dimension_eq_atlas u
      (Pseudofunctor.StrongTrans.vcomp p'
        (Pseudofunctor.ObjectProperty.ι
          (Wtop.objects : W.W.toStack.toSchPseudofunctor.ObjectProperty)))
      ((closedSubstackTop_repIff hI hV rfl _).mpr hpe')
      ((closedSubstackTop_repIff hI hV rfl _).mpr hps')

end HodgeAtoms.Stack.IntegralSubstack

