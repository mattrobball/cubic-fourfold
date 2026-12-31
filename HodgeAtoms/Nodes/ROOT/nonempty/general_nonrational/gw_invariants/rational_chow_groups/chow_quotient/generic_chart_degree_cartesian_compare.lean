module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order_public.genericStabilizerOrder
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.RingTheory.HopkinsLevitzki
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree_common_field
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.finite_point_fiber_degree_two_cartesian
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Transport of chart fibre degrees along the 2-Cartesian square: at a
field-valued point `tW` of `U_W`, the finite point fibre degree of `aW` at
`tW` followed by `aW` equals that of `aV` at any generic field-valued point
`rV` of `V` which agrees with `(tW` followed by `aW)` followed by `q` over a
common field. -/
@[blueprint "generic_chart_degree_cartesian_compare"]
theorem genericChart_degree_cartesian_compare {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (U_W U_V : Scheme.{u}) (h : U_W ⟶ U_V)
    (aW : StackInGroupoids.Hom (schemeStack U_W) W.W.toStack)
    (aV : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (hcart : IsTwoCartesian aW (HodgeAtoms.schemeStackMap h) q.left aV)
    (F_W F_V : Type u) [Field F_W] [Field F_V]
    (tW : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F_W))) (schemeStack U_W))
    (rV : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F_V))) V.W.toStack)
    (hcommon : ∃ (L : Scheme.{u}) (_ : IsSpecOfField L)
      (i : L ⟶ Spec (CommRingCat.of F_W)) (j : L ⟶ Spec (CommRingCat.of F_V)),
      Nonempty ((((tW.vcomp aW).vcomp q.left).app ⟨op L⟩).toFunctor.obj
          (ULift.up (Discrete.mk i)) ≅
        ((rV.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk j))))) :
    finitePointFiberDegree aW (tW.vcomp aW) = finitePointFiberDegree aV rV := by
  have step1 : finitePointFiberDegree aW (tW.vcomp aW) =
      finitePointFiberDegree aV ((tW.vcomp (HodgeAtoms.schemeStackMap h)).vcomp aV) :=
    finitePointFiberDegree_isTwoCartesian aW (HodgeAtoms.schemeStackMap h) q.left aV hcart tW
  obtain ⟨L, hL, i, j, hiso⟩ := hcommon
  have halgS : IsAlgebraicStack (schemeStack U_V) :=
    (schemeStack_isDeligneMumford U_V).isAlgebraicStack
  have halgX : IsAlgebraicStack V.W.toStack :=
    (closedSubstack_inherits_stack_properties X V).1.isAlgebraicStack
  have hiso' : Nonempty ((((tW.vcomp (HodgeAtoms.schemeStackMap h)).vcomp aV).app ⟨op L⟩).toFunctor.obj
        (ULift.up (Discrete.mk i)) ≅
      ((rV.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk j)))) := by
    obtain ⟨Q, hapex, hfst, hsnd⟩ := hcart
    let θ := (TwoCartesianSquareAt.mk Q hapex hfst hsnd).comm
    let γ : (schemeStack (Spec (CommRingCat.of F_W))).toSchPseudofunctor ⟶
        W.W.toStack.toSchPseudofunctor :=
      tW.vcomp aW
    let lam : (schemeStack (Spec (CommRingCat.of F_W))).toSchPseudofunctor ⟶
        V.W.toStack.toSchPseudofunctor :=
      (tW.vcomp (HodgeAtoms.schemeStackMap h)).vcomp aV
    let cIso : γ ≫ q.left ≅ lam :=
      (α_ _ _ _) ≪≫ Bicategory.whiskerLeftIso tW θ ≪≫ (α_ _ _ _).symm
    let eNat : ((γ ≫ q.left).app ⟨op L⟩).toFunctor ≅ (lam.app ⟨op L⟩).toFunctor :=
      Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cIso ⟨op L⟩)
    obtain ⟨e0⟩ := hiso
    exact ⟨((eNat.app (ULift.up (Discrete.mk i))).symm ≪≫ e0)⟩
  have step2 : finitePointFiberDegree aV ((tW.vcomp (HodgeAtoms.schemeStackMap h)).vcomp aV) =
      finitePointFiberDegree aV rV :=
    finitePointFiberDegree_common_field aV halgS halgX hL i j _ rV hiso'
  rw [step1, step2]

end HodgeAtoms.Stack
