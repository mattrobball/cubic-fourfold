module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarseOpenPointPreimage
public import Mathlib.RingTheory.HopkinsLevitzki
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.two_cartesian_etale_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_atlas_lift_generization
import HodgeAtoms.Nodes.«def».chow.stack_points_quasi_sober
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- A point over the generic point in the finite chart maps to the generic
point of the integral stack. A generization lifts along the representable
étale chart, and the finite scheme fibre has no nontrivial specializations. -/
@[blueprint "coarse_chart_point_generic_closure"]
theorem coarseChartPointGenericClosure {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (hdense : @Dense (dmFiniteTypeProperStacks.points V.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
      {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (q.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)})
    (U_W U_V A B : Scheme.{u})
    (h : U_W ⟶ U_V) (sV : U_V ⟶ B) (g : A ⟶ B)
    (hUW : IsReduced U_W) (hUV : IsIntegral U_V) (hUVne : Nonempty U_V)
    (hA : IsIntegral A) (hB : IsIntegral B)
    (hdh : IsDominant h) (hdsV : IsDominant sV) (hdg : IsDominant g)
    (hfinite : IsFinite h)
    (f : (selectedCoarseDenseAffineOpen S W).1 ⟶
      (selectedCoarseDenseAffineOpen X V).1)
    (jA : yoneda.obj A ⟶ (selectedCoarseDenseAffineOpen S W).1.left.obj)
    (jB : yoneda.obj B ⟶ (selectedCoarseDenseAffineOpen X V).1.left.obj)
    (hπf : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((selectedCoarseDenseAffineOpen S W).2.1.left.vcomp
        (HodgeAtoms.Stack.ofPresheafHom f.left.hom))
      (q.left.vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)))
    (hjA : (@IsOpenImmersion).presheaf jA)
    (hjB : (@IsOpenImmersion).presheaf jB)
    (hjAdense : DenseRange (Points.map jA))
    (hgcomm : yoneda.map g ≫ jB = jA ≫ f.left.hom)
    (aW : StackInGroupoids.Hom (schemeStack U_W) W.W.toStack)
    (aV : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (haV : IsRepresentableWith (HoldsViaSome @Etale) aV)
    (hcart : IsTwoCartesian aW (HodgeAtoms.schemeStackMap h) q.left aV)
    (hcoarseV : Nonempty (Pseudofunctor.StrongTrans.Modification
      (aV.vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sV ≫ jB))))
    (hposV : 0 < @Module.finrank B.functionField
          ↥((Limits.pullback sV (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) _ _
          (@Algebra.toModule _ _ _ _
            (((Scheme.ΓSpecIso B.functionField).inv ≫
              (Limits.pullback.snd sV (B.fromSpecStalk (genericPoint B))).appTop).hom.toAlgebra)))
    (hgenU : closure {StackPoints.ofScheme aV (genericPoint U_V)} = Set.univ)
    (x : U_W) (hx : h.base x = genericPoint U_V) :
    closure {StackPoints.ofScheme aW x} = Set.univ := by
  haveI : IrreducibleSpace (StackPoints W.W.toStack) := W.irreducible
  let hW : IsDeligneMumford (W.W.toStackOver S).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (W.W.toStackOver S) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (W.W.toStackOver S) := ⟨(selectedCoarseDenseAffineOpen S W).2.2.2.2.1,
    (selectedCoarseDenseAffineOpen S W).2.2.2.2.2.1,
    (selectedCoarseDenseAffineOpen S W).2.2.2.2.2.2.1⟩
  haveI : QuasiSober (StackPoints W.W.toStack) :=
    stackPoints_quasiSober (W.W.toStackOver S) hW
  have hη : genericPoint (StackPoints W.W.toStack) ⤳ StackPoints.ofScheme aW x := by
    rw [specializes_iff_mem_closure, genericPoint_closure]
    exact Set.mem_univ _
  have haW := isRepresentableWith_etale_of_twoCartesian h q.left aW aV haV hcart
  obtain ⟨x', hsp, himage⟩ := etaleChart_lift_generization (W.W.toStackOver S)
    hW aW haW x (genericPoint (StackPoints W.W.toStack)) hη
  have hYη : h x' ⤳ genericPoint U_V := by
    simpa only [hx] using hsp.map h.continuous
  have hηY : genericPoint U_V ⤳ h x' := by
    rw [specializes_iff_mem_closure, genericPoint_closure]
    exact Set.mem_univ _
  have hη' : h x' = genericPoint U_V := (hYη.antisymm hηY).eq
  letI := hfinite
  have hxx : x' = x :=
    (h.isDiscrete_preimage_singleton (genericPoint U_V)).eq_of_specializes hsp hη' hx
  rw [hxx] at himage
  have hpoint : (StackPoints.ofScheme aW x : StackPoints W.W.toStack) =
      genericPoint (StackPoints W.W.toStack) := himage
  exact (congrArg (fun y : StackPoints W.W.toStack => closure {y}) hpoint).trans
    (genericPoint_closure _)

end HodgeAtoms.Stack
