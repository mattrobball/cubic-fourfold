module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarseOpenPointPreimage
public import Mathlib.RingTheory.HopkinsLevitzki

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.coarse_open_preimage_generic_survival
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.points_agreement_coarse_open_point_map
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.«def».chow.stack_points_topology.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarseOpenPointPreimage.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry

import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous

import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The coarse-open preimage in a finite chart is open. Taking the whole preimage
gives an open whose complement misses the generic fibre by
`coarseOpenPreimageGenericSurvival`. -/
@[blueprint "coarse_open_preimage_exists"]
theorem coarseOpenPreimage_exists {K : Type u} [Field K]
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
    (hgenU : closure {StackPoints.ofScheme aV (genericPoint U_V)} = Set.univ) :
    ∃ ΩW₀ : U_W.Opens,
      (∀ x : U_W, x ∈ ΩW₀ →
        StackPoints.ofScheme aW x ∈
          coarseOpenPointPreimage (M := (selectedCoarseDenseAffineOpen S W).1.left.obj)
            (selectedCoarseDenseAffineOpen S W).2.1.left jA) ∧
      genericPoint U_V ∉ h.base '' {x | x ∉ ΩW₀} := by
  let M := (selectedCoarseDenseAffineOpen S W).1.left
  let π : StackInGroupoids.Hom W.W.toStack (ofAlgSpace M) :=
    (selectedCoarseDenseAffineOpen S W).2.1.left
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology W.W.toStack
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points (ofAlgSpace M)) :=
    dmFiniteTypeProperStacks.pointsTopology (ofAlgSpace M)
  obtain ⟨e, he⟩ := pointsAgreement_coarseOpenPointMap M
  obtain ⟨k, hk⟩ := stackPoints_map_continuous π
  have hMap : coarseOpenPointMap π = e.symm ∘ k := by
    funext a
    refine StackPoints.ind (fun r => ?_) a
    apply e.injective
    change e (coarseOpenPointMap π (StackPoints.mk r)) =
      e (e.symm (k (StackPoints.mk r)))
    rw [e.apply_symm_apply, he π, StackPoints.mk_eq_quot_mk]
    exact (stackPointsMap_mk π r.S r.isSpecOfField r.x).trans (hk.2 r).symm
  have hopen : @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
      (coarseOpenPointPreimage π jA) := by
    erw [coarseOpenPointPreimage_eq_preimage (F := W.W.toStack) (M := M.obj) π jA, hMap]
    exact (e.symm.continuous.comp hk.1).isOpen_preimage _
      (presheafOpen_range_isOpen jA hjA)
  have hscheme : IsOpen (StackPoints.ofScheme aW ⁻¹' coarseOpenPointPreimage π jA) :=
    (StackPoints.isOpen_iff_ofScheme (X := W.W.toStack)).mp (by
      erw [← dmFiniteTypeProperStacks_pointsTopology W.W.toStack]
      exact hopen) U_W aW
  refine ⟨⟨_, hscheme⟩, fun _ hx => hx, ?_⟩
  exact coarseOpenPreimageGenericSurvival W V q hdense U_W U_V A B h sV g
    hUW hUV hUVne hA hB hdh hdsV hdg hfinite f jA jB hπf hjA hjB hjAdense hgcomm
    aW aV haV hcart hcoarseV hposV hgenU

end HodgeAtoms.Stack
