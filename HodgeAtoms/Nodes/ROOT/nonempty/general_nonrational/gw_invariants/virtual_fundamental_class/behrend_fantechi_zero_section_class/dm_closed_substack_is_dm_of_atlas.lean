module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.integral_closed_substack
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.is_algebraic_stack_of_representable
import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion.api
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A closed substack of an algebraic stack is Deligne–Mumford when it has an étale surjective
scheme atlas. -/
@[blueprint "dm_closed_substack_is_dm_of_atlas"]
theorem closedSubstack_isDeligneMumford_of_atlas
    {X : StackInGroupoids.{u}} (hX : IsAlgebraicStack X) (W : ClosedSubstack X)
    (A : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack A) W.toStack)
    (hpe : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hps : IsRepresentableWith (HoldsViaSome @Surjective) p) :
    IsDeligneMumford W.toStack := by
  letI : W.objects.IsClosedUnderMapObj := W.isClosedUnderMapObj
  have hc : IsClosedImmersion (X := W.toStack) (Y := X)
      (W.objects.ι : StackInGroupoids.Hom W.toStack X) := W.isClosedImmersion
  have hrep : IsRepresentableWith (fun _ _ _ => True)
      (W.objects.ι : StackInGroupoids.Hom W.toStack X) := by
    obtain ⟨h₁, h₂, h⟩ := (isClosedImmersion_iff_isRepresentableWith _).mp hc
    refine (isRepresentableWith_iff _).mpr ⟨h₁, h₂, fun T t => ?_⟩
    obtain ⟨R, -⟩ := h T t
    exact ⟨R, trivial⟩
  exact ⟨isAlgebraicStack_of_representable _ hrep hX, A, p, hpe, hps⟩

end HodgeAtoms.Stack
