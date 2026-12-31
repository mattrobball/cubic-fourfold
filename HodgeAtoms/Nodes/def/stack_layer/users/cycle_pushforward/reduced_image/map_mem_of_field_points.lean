module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.scheme_case
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.atlas_descent
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Let `W` be an integral closed substack of a stack `X` over `B`, `f : W ⟶ Y` a morphism of stacks
in groupoids and `V` a closed substack of `Y`. If `f` sends every field point of `W` into `V`, then
`f` sends every object of `W`, over every scheme, into `V`: a reduced stack whose points land in a
closed substack factors through it. -/
@[blueprint "reduced_image.map_mem_of_field_points"]
theorem IntegralClosedSubstack.map_mem_of_fieldPoints {B : Scheme.{u}} {X : StackOver B}
    (W : IntegralClosedSubstack X) {Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom W.W.toStack Y) (V : ClosedSubstack Y)
    (h : ∀ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
      V.objects.prop ⟨op a.S⟩ ((f.app ⟨op a.S⟩).toFunctor.obj a.x))
    (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (w : W.W.toStack.toSchPseudofunctor.obj T) :
    V.objects.prop T ((f.app T).toFunctor.obj w) := by
  obtain ⟨U, p, hpE, hpS⟩ := W.etaleAtlas_exists
  have : IsReduced U := W.etaleAtlases_reduced U p hpE hpS
  refine ClosedSubstack.map_mem_of_etaleAtlas p hpE hpS f V (fun T' t => ?_) T w
  exact ClosedSubstack.map_mem_of_isReduced_of_fieldPoints
    (Pseudofunctor.StrongTrans.vcomp p f) V
    (fun S hS g => h ⟨S, hS, (p.app ⟨op S⟩).toFunctor.obj g⟩) T' t

end HodgeAtoms.Stack
