module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.etale_associated_module_functor
import all HodgeAtoms.Nodes.«def».stack_layer.users.concepts.etale_associated_module_functor
public import Mathlib.Algebra.Category.ModuleCat.Ulift

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The associated module construction commutes naturally with lifting the module universe. -/
theorem etaleAssociatedModuleFunctor_iso_ulift (R : CommRingCat.{u}) (U : Scheme.{u}) (eU : U ≅ Spec R) :
    Nonempty (etaleAssociatedModuleFunctor.{u, u} R U eU ≅
      ModuleCat.uliftFunctor.{u + 1, u, u} R ⋙ etaleAssociatedModuleFunctor.{u, u + 1} R U eU) := by
  refine ⟨NatIso.ofComponents (fun J => ?_) (fun {J K} f => ?_)⟩
  · dsimp only [etaleAssociatedModuleFunctor, Functor.comp_obj]
    refine Functor.mapIso _ (Functor.mapIso _ (Functor.mapIso _ (Functor.mapIso _ ?_)))
    exact ((Shrink.linearEquiv.{u + 1} R J).trans (ULift.moduleEquiv.symm.trans
      (Shrink.linearEquiv.{u + 1} R (ULift.{u + 1} J)).symm)).toModuleIso
  · dsimp only [etaleAssociatedModuleFunctor, Functor.comp_obj, Functor.comp_map,
      Functor.mapIso_hom, id_eq]
    refine CommSq.w (CommSq.map _ (CommSq.map _ (CommSq.map _ (CommSq.map _ ⟨?_⟩))))
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    let j := Shrink.linearEquiv.{u + 1} R J
    let k := Shrink.linearEquiv.{u + 1} R K
    let j' := Shrink.linearEquiv.{u + 1} R (ULift.{u + 1} J)
    let k' := Shrink.linearEquiv.{u + 1} R (ULift.{u + 1} K)
    change k'.symm (ULift.up (k (k.symm (f.hom (j x))))) =
      k'.symm (ULift.up (f.hom (j' (j'.symm (ULift.up (j x)))).down))
    rw [k.apply_symm_apply, j'.apply_symm_apply]
end HodgeAtoms.Stack
