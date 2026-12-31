module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Cancellation for the inclusion of a closed substack at the level of fibre functors:
if two morphisms into `W` become isomorphic as strong transformations after composing
with the inclusion of `W` into `Y`, then for every scheme `T` their fibre functors
over `T` are naturally isomorphic. -/
@[blueprint "closed_substack_nonempty_functor_iso_of_vcomp_incl_iso"]
theorem nonempty_functorIso_of_vcomp_incl_iso {B : Scheme.{u}} {G : StackInGroupoids.{u}}
    {Y : StackOver B} (W : ClosedSubstack Y.X) {φ ψ : StackInGroupoids.Hom G W.toStack}
    (h : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      (φ.vcomp (W.inclusionOver Y).left) (ψ.vcomp (W.inclusionOver Y).left))) (T : Scheme.{u}) :
    Nonempty ((φ.app ⟨op T⟩).toFunctor ≅ (ψ.app ⟨op T⟩).toFunctor) := by
  obtain ⟨e⟩ := h
  exact ⟨NatIso.ofComponents (fun x =>
    (W.objects.prop ⟨op T⟩).fullyFaithfulι.preimageIso
      (@asIso _ _ _ _ ((e.hom.as.app ⟨op T⟩).toNatTrans.app x)
        ((Y.X.isGroupoid T).all_isIso _)))
    (fun {x y} f => by
      apply (W.objects.prop ⟨op T⟩).fullyFaithfulι.map_injective
      exact (e.hom.as.app ⟨op T⟩).toNatTrans.naturality f)⟩

end HodgeAtoms.Stack
