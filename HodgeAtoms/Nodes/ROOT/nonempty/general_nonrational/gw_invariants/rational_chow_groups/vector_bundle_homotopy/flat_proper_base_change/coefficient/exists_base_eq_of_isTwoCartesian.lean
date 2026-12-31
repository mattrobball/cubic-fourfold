module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

/-- A point of the target scheme of a `2`-Cartesian square which is the image
of a common field refinement, compatibly with a point of the top-right stack,
lifts to a point of the apex scheme over it. Step of `atlas_zpart_jf_points`
and `chart_zpart_closed_rep_fiber_ident`. -/
@[blueprint "exists_base_eq_of_isTwoCartesian"]
theorem exists_base_eq_of_isTwoCartesian {B D : StackInGroupoids.{u}}
    {J C L T : Scheme.{u}}
    (ιJ : J ⟶ C) (rJ : StackInGroupoids.Hom (schemeStack J) B)
    (incl : StackInGroupoids.Hom B D) (rC : StackInGroupoids.Hom (schemeStack C) D)
    (hsq : IsTwoCartesian rJ (HodgeAtoms.schemeStackMap ιJ) incl rC)
    (t : StackInGroupoids.Hom (schemeStack T) B) (aT : L ⟶ T) (aC : L ⟶ C) (l : L) (c : C)
    (haC : aC.base l = c)
    (α : ((t.vcomp incl).app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk aT)) ≅
      (rC.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk aC))) :
    ∃ w : J, ιJ.base w = c := by
  obtain ⟨cell, hcell⟩ := hsq.exists_lift_isEquivalence
  haveI := hcell (op L)
  have iso' : (incl.app ⟨op L⟩).toFunctor.obj
        ((t.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk aT))) ≅
      (rC.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk aC)) := α
  let Ep := (((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} incl rC rJ
    (HodgeAtoms.schemeStackMap ιJ) cell).app ⟨op L⟩).toFunctor).asEquivalence
  let pairObj : TauCeti.Stack.twoFiberProduct.Fiber.{u + 1, u} incl rC (op L) :=
    ⟨(t.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk aT)),
      ULift.up (Discrete.mk aC), iso'⟩
  let objJ := Ep.inverse.obj pairObj
  have eJ := Ep.counitIso.app pairObj
  let lam : L ⟶ J := objJ.down.as
  have hlam : lam ≫ ιJ = aC := by
    have h : ((HodgeAtoms.schemeStackMap ιJ).app ⟨op L⟩).toFunctor.obj objJ ⟶
        ULift.up (Discrete.mk aC) := eJ.hom.snd
    have hobj := CategoryTheory.Pseudofunctor.ofPresheaf.eq_of_hom h
    rw [HodgeAtoms.schemeStackMap_def] at hobj
    rw [CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
      (yoneda.map ιJ) (X := op L) objJ] at hobj
    exact hobj
  refine ⟨lam.base l, ?_⟩
  rw [← Scheme.Hom.comp_apply, hlam]
  exact haC

end HodgeAtoms.Stack
