module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.etale_associated_module_functor
import all HodgeAtoms.Nodes.«def».stack_layer.users.concepts.etale_associated_module_functor

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u v w

/-- The étale associated module sheaf does not depend on the universe in which the module is
given: linearly equivalent modules in two universes have isomorphic associated sheaves. -/
theorem etaleAssociatedModuleFunctor_obj_iso_of_linearEquiv
    [UnivLE.{v, u + 1}] [UnivLE.{w, u + 1}]
    (R : CommRingCat.{u}) (U : Scheme.{u}) (eU : U ≅ Spec R)
    (J : ModuleCat.{v} R) (J' : ModuleCat.{w} R) (e : J ≃ₗ[R] J') :
    Nonempty ((etaleAssociatedModuleFunctor.{u, v} R U eU).obj J ≅
      (etaleAssociatedModuleFunctor.{u, w} R U eU).obj J') := by
  let k : Shrink.{u + 1} J ≃ₗ[R] Shrink.{u + 1} J' :=
    (Shrink.linearEquiv R J).trans (e.trans (Shrink.linearEquiv R J').symm)
  refine ⟨?_⟩
  dsimp only [etaleAssociatedModuleFunctor, Functor.comp_obj]
  refine Functor.mapIso _ (Functor.mapIso _ (Functor.mapIso _ (Functor.mapIso _ ?_)))
  exact k.toModuleIso

end HodgeAtoms.Stack
