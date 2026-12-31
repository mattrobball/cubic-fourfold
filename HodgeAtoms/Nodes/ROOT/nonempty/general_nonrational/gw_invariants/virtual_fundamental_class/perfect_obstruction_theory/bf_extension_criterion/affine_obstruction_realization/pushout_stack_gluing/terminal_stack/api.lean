module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.pushout_stack_gluing.terminal_stack
public import StacksFrontier.AlgebraicGeometry.Spaces.Representability
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.pushout_stack_gluing.terminal_stack

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Unfolding equation for the base of `toBigFppfObjOfSchemeMap`. -/
theorem toBigFppfObjOfSchemeMap_base
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (hS0 : B.Contains (Spec (CommRingCat.of (ULift.{u} ℤ))))
    (S : StackInGroupoids.{u}) {T : Scheme.{u}} (hT : B.Contains T)
    (q : (schemeStack T).toSchPseudofunctor ⟶ S.toSchPseudofunctor) :
    (toBigFppfObjOfSchemeMap B hS0 S hT q).base =
      Stacks.AlgebraicGeometry.BigFppfOver.mk B (Spec (CommRingCat.of (ULift.{u} ℤ))) hS0 hT
        (specULiftZIsTerminal.from T) := by
  rfl

/-- The fibre of `toBigFppfObjOfSchemeMap` is heterogeneously equal to the 2-Yoneda
object of `q`, over the base scheme of the object. -/
theorem toBigFppfObjOfSchemeMap_fiber_heq
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (hS0 : B.Contains (Spec (CommRingCat.of (ULift.{u} ℤ))))
    (S : StackInGroupoids.{u}) {T : Scheme.{u}} (hT : B.Contains T)
    (q : (schemeStack T).toSchPseudofunctor ⟶ S.toSchPseudofunctor) :
    HEq (toBigFppfObjOfSchemeMap B hS0 S hT q).fiber (yonedaObj S q) := by
  rfl

/-- Unfolding equation for `yonedaObj`. -/
theorem yonedaObj_eq
    (S : StackInGroupoids.{u}) {T : Scheme.{u}}
    (q : (schemeStack T).toSchPseudofunctor ⟶ S.toSchPseudofunctor) :
    yonedaObj S q =
      (TauCeti.AlgebraicGeometry.StackInGroupoids.yonedaEquiv T S).functor.obj q := by
  rfl

end HodgeAtoms.Stack
