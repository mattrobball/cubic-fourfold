module

public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_swap
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import all HodgeAtoms.Nodes.«def».stack_layer.space_rep_swap

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The underlying representing presheaf of `R.swap` is `R.space`. -/
theorem SpaceRep.swap_space {G : SchPseudofunctor.{u}} {U T : Scheme.{u}}
    {a : (schemeStack U).toSchPseudofunctor.StrongTrans G}
    {t : (schemeStack T).toSchPseudofunctor.StrongTrans G}
    (R : SpaceRep a t) :
    R.swap.space = R.space := by
  rfl

/-- On each fibre `b`, the comparison object `R.swap.objOf x` is `CategoricalPullback.swap`
applied to `R.objOf` of the corresponding point of `R.space`. -/
theorem SpaceRep.swap_objOf {G : SchPseudofunctor.{u}} {U T : Scheme.{u}}
    {a : (schemeStack U).toSchPseudofunctor.StrongTrans G}
    {t : (schemeStack T).toSchPseudofunctor.StrongTrans G}
    (R : SpaceRep a t) (b : Scheme.{u}ᵒᵖ) (x : R.swap.space.obj b) :
    R.swap.objOf x =
      (CategoricalPullback.swap (a.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor).obj
        (R.objOf ((eqToHom R.swap_space).app b x)) := by
  rw [SpaceRep.objOf_eq, SpaceRep.objOf_eq]
  have hpoint : (eqToHom R.swap_space).app b x = x := by
    change (eqToHom (rfl : R.space = R.space)).app b x = x
    rw [eqToHom_refl]
    rfl
  rw [hpoint]
  change ((TauCeti.Stack.twoFiberProduct.swap a t).app ⟨b⟩).toFunctor.obj
      ((R.equiv b).obj (ULift.up (Discrete.mk x))) =
    (CategoricalPullback.swap (a.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor).obj
      ((R.equiv b).obj (ULift.up (Discrete.mk x)))
  rw [TauCeti.Stack.twoFiberProduct.swap_app_toFunctor]

/-- The base projection of `R.swap` (to `h_U`) agrees with the source projection of `R`
along `R.swap_space`. -/
theorem SpaceRep.swap_toBase {G : SchPseudofunctor.{u}} {U T : Scheme.{u}}
    {a : (schemeStack U).toSchPseudofunctor.StrongTrans G}
    {t : (schemeStack T).toSchPseudofunctor.StrongTrans G}
    (R : SpaceRep a t) :
    R.swap.toBase = eqToHom R.swap_space ≫ R.toSource := by
  ext b x
  change R.swap.toBase.app b x = R.toSource.app b ((eqToHom R.swap_space).app b x)
  rw [SpaceRep.toBase_app, SpaceRep.swap_objOf, CategoricalPullback.swap_obj,
    SpaceRep.toSource_app, SpaceRep.objOf_eq]

/-- The source projection of `R.swap` (to `h_T`) agrees with the base projection of `R`
along `R.swap_space`. -/
theorem SpaceRep.swap_toSource {G : SchPseudofunctor.{u}} {U T : Scheme.{u}}
    {a : (schemeStack U).toSchPseudofunctor.StrongTrans G}
    {t : (schemeStack T).toSchPseudofunctor.StrongTrans G}
    (R : SpaceRep a t) :
    R.swap.toSource = eqToHom R.swap_space ≫ R.toBase := by
  ext b x
  change R.swap.toSource.app b x = R.toBase.app b ((eqToHom R.swap_space).app b x)
  rw [SpaceRep.toSource_app, ← SpaceRep.objOf_eq, SpaceRep.swap_objOf,
    CategoricalPullback.swap_obj, SpaceRep.toBase_app]

end HodgeAtoms.Stack
