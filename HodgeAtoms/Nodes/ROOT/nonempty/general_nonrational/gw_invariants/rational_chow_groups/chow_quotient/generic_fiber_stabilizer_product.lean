module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order_public.genericStabilizerOrder
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.RingTheory.HopkinsLevitzki

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_chart_rank_mul_stabilizer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_field_points_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_chart_degree_cartesian_compare

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Let `aV : U_V → V` be a representable étale morphism from a reduced (possibly
disconnected) scheme, let `q : W → V`
have dense image on field points, and let `U_W` with `aW : U_W → W` and `h : U_W → U_V` be the
2-fibre product of `q` and `aV`, with `U_W` reduced. Let `sW : U_W → A` and `sV : U_V → B` be
dominant maps to the selected dense affine opens `A`, `B` of the coarse spaces of `W` and `V`
(through open immersions `jA`, `jB`) such that `aW` followed by the coarse map of `W` is `sW`
followed by `jA`, and similarly for `V`. Then
`rk_A(sW) · e(W) = rk_B(sV) · e(V)`, where `rk_B(sV)` is the generic rank: the dimension over
`K(B)` of the global functions on the generic fibre `U_V ×_B Spec K(B)`. Both sides are the
generic degree of `aV`. -/
@[blueprint "stack_generic_fiber_stabilizer_product"]
theorem genericFibreStabilizerProduct {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (hdense : @Dense (dmFiniteTypeProperStacks.points V.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
      {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (q.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)})
    (U_W U_V A B : Scheme.{u})
    (h : U_W ⟶ U_V) (sW : U_W ⟶ A) (sV : U_V ⟶ B)
    (aW : StackInGroupoids.Hom (schemeStack U_W) W.W.toStack)
    (aV : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (haV : IsRepresentableWith (HoldsViaSome @Etale) aV)
    (hcart : IsTwoCartesian aW (HodgeAtoms.schemeStackMap h) q.left aV)
    (jA : yoneda.obj A ⟶ (selectedCoarseDenseAffineOpen S W).1.left.obj)
    (jB : yoneda.obj B ⟶ (selectedCoarseDenseAffineOpen X V).1.left.obj)
    (hjA : (@IsOpenImmersion).presheaf jA) (hjB : (@IsOpenImmersion).presheaf jB)
    (hcoW : Nonempty (Pseudofunctor.StrongTrans.Modification
      (aW.vcomp (selectedCoarseDenseAffineOpen S W).2.1.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sW ≫ jA))))
    (hcoV : Nonempty (Pseudofunctor.StrongTrans.Modification
      (aV.vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sV ≫ jB))))
    (hUW : IsReduced U_W) (hUV : IsReduced U_V) (hA : IsIntegral A) (hB : IsIntegral B)
    (hdsW : IsDominant sW) (hdsV : IsDominant sV) :
    (letI : Algebra A.functionField
            ((Limits.pullback (sW) (A.fromSpecStalk (genericPoint A))).presheaf.obj (op ⊤)) :=
            ((Scheme.ΓSpecIso A.functionField).inv ≫
              (Limits.pullback.snd (sW) (A.fromSpecStalk (genericPoint A))).appTop).hom.toAlgebra;
      Module.finrank A.functionField
        ((Limits.pullback (sW) (A.fromSpecStalk (genericPoint A))).presheaf.obj (op ⊤))) * genericStabilizerOrder S W =
    (letI : Algebra B.functionField
            ((Limits.pullback (sV) (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) :=
            ((Scheme.ΓSpecIso B.functionField).inv ≫
              (Limits.pullback.snd (sV) (B.fromSpecStalk (genericPoint B))).appTop).hom.toAlgebra;
      Module.finrank B.functionField
        ((Limits.pullback (sV) (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤))) * genericStabilizerOrder X V := by
  obtain ⟨F_W, F_V, hFW, hFV, tW, rV, haW, hdjA, hdjB, hgenW, hgenV, hcommon⟩ :=
    genericFieldPoints_cartesian W V q hdense U_W U_V A B h sW sV aW aV haV hcart
      jA jB hjA hjB hcoW hcoV hUW hUV hA hB hdsW hdsV
  letI : Field F_W := hFW
  letI : Field F_V := hFV
  have hW := genericChart_rank_mul_stabilizer W U_W A sW aW haW jA hjA hdjA hcoW
    hUW hA hdsW F_W (tW.vcomp aW) hgenW
  have hV := genericChart_rank_mul_stabilizer V U_V B sV aV haV jB hjB hdjB hcoV
    hUV hB hdsV F_V rV hgenV
  have hdeg := genericChart_degree_cartesian_compare W V q U_W U_V h aW aV hcart
    F_W F_V tW rV hcommon
  exact hW.trans (hdeg.trans hV.symm)

end HodgeAtoms.Stack
