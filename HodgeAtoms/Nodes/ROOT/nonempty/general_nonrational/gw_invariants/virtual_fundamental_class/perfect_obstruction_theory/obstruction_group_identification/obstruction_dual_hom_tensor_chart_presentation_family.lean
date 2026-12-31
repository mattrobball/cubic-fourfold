module
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import Mathlib.AlgebraicGeometry.Scheme
public import HodgeAtoms.Nodes.def.stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalSchemeChart
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
public import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.api

import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory
attribute [local instance] CategoryTheory.Pseudofunctor.StrongTrans.homCategory

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option linter.style.haveILetI false

universe u

/-- The cartesian chart identifies the projection itself with the prestable family. -/
theorem nodalChart_family_representation {X S : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) (U : NodalSchemeChart f) :
    ∃ (Rc : SpaceRep f U.toBase) (e : Rc.space ≅ yoneda.obj U.curve),
      Rc.toBase = e.hom ≫ yoneda.map U.family := by
  have hcart : IsTwoCartesian U.toCurve (HodgeAtoms.schemeStackMap U.family) f U.toBase :=
    ⟨U.cartesian.square, U.cartesian.apex_eq, U.cartesian.fst_heq, U.cartesian.snd_heq⟩
  obtain ⟨cell, hequiv⟩ := hcart.exists_lift_isEquivalence
  let eLift := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f U.toBase U.toCurve
    (HodgeAtoms.schemeStackMap U.family) cell
  let Rc : SpaceRep f U.toBase := {
    space := yoneda.obj U.curve
    isAlgebraicSpace := TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.yoneda_obj U.curve
    equiv := fun b => (eLift.app ⟨b⟩).toFunctor
    isEquivalence := hequiv
    naturality := fun u => Cat.Hom.toNatIso (eLift.naturality u.toLoc) }
  have htoBase : Rc.toBase = yoneda.map U.family := by
    ext b x
    change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U.base) b (Rc.objOf x).snd =
      (yoneda.map U.family).app b x
    change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U.base) b
        (((HodgeAtoms.schemeStackMap U.family).app ⟨b⟩).toFunctor.obj
          (ULift.up (Discrete.mk x))) = (yoneda.map U.family).app b x
    rw [HodgeAtoms.schemeStackMap_def]
    rfl
  exact ⟨Rc, Iso.refl _, by simp [htoBase]⟩

end HodgeAtoms.Stack
