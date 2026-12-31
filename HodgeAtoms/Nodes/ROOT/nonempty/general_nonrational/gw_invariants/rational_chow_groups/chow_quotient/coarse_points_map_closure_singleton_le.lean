module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.RingTheory.HopkinsLevitzki
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.etale_scheme_height_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.decent_etale_points_height_le_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.decent_etale_chart_height_le_points
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space_public.integral_coarse_moduli_space
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.decent_points_quasisober
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.etaleAtlas_points_surjective
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.def.stack_layer.points.map
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import TauCeti.Topology.KrullDimension.Basic
import HodgeAtoms.Nodes.def.chow.pushforward_div_norm.fibre

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- A morphism over a field between selected coarse spaces does not raise the dimension of
a point closure on points. Step of `coarseComplementImageGeneric`. -/
@[blueprint "coarse_points_map_closure_singleton_le"]
theorem coarsePointsMapClosureSingletonLe {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (f : (selectedCoarseDenseAffineOpen S W).1 ⟶ (selectedCoarseDenseAffineOpen X V).1)
    (x : Points (selectedCoarseDenseAffineOpen S W).1.left.obj) :
    topologicalKrullDim
        (closure ({Points.map f.left.hom x} :
          Set (Points (selectedCoarseDenseAffineOpen X V).1.left.obj))) ≤
      topologicalKrullDim
        (closure ({x} :
          Set (Points (selectedCoarseDenseAffineOpen S W).1.left.obj))) := by
  classical
  have hfO : f.left.hom ≫ (selectedCoarseDenseAffineOpen X V).1.hom.hom =
      (selectedCoarseDenseAffineOpen S W).1.hom.hom := congrArg (fun φ => φ.hom) f.w
  have hdecW : decentAlgebraicSpace (selectedCoarseDenseAffineOpen S W).1.left :=
    (integral_coarse_moduli_space S W _
      ⟨(selectedCoarseDenseAffineOpen S W).2.2.2.2.1,
        (selectedCoarseDenseAffineOpen S W).2.2.2.2.2.1,
        (selectedCoarseDenseAffineOpen S W).2.2.2.2.2.2.1,
        (selectedCoarseDenseAffineOpen S W).2.1.left,
        (selectedCoarseDenseAffineOpen S W).2.2.2.2.2.2.2.1⟩).1
  have hdecV : decentAlgebraicSpace (selectedCoarseDenseAffineOpen X V).1.left :=
    (integral_coarse_moduli_space X V _
      ⟨(selectedCoarseDenseAffineOpen X V).2.2.2.2.1,
        (selectedCoarseDenseAffineOpen X V).2.2.2.2.2.1,
        (selectedCoarseDenseAffineOpen X V).2.2.2.2.2.2.1,
        (selectedCoarseDenseAffineOpen X V).2.1.left,
        (selectedCoarseDenseAffineOpen X V).2.2.2.2.2.2.2.1⟩).1
  have hFTW : HoldsViaSome @LocallyOfFiniteType (selectedCoarseDenseAffineOpen S W).1.hom.hom :=
    ((algebraic_space_agreement_finite_type _ inferInstance inferInstance).mp
      (selectedCoarseDenseAffineOpen_isFiniteTypeStack_fst S W)).2
  obtain ⟨πW, hπWFT⟩ := hFTW
  have hFTV : HoldsViaSome @LocallyOfFiniteType (selectedCoarseDenseAffineOpen X V).1.hom.hom :=
    ((algebraic_space_agreement_finite_type _ inferInstance inferInstance).mp
      (selectedCoarseDenseAffineOpen_isFiniteTypeStack_fst X V)).2
  obtain ⟨πV, hπVFT⟩ := hFTV
  letI : πW.U.Over (Spec (CommRingCat.of K)) :=
    ⟨yoneda.preimage (πW.a ≫ (selectedCoarseDenseAffineOpen S W).1.hom.hom)⟩
  haveI : LocallyOfFiniteType (πW.U ↘ Spec (CommRingCat.of K)) := hπWFT
  letI : πV.U.Over (Spec (CommRingCat.of K)) :=
    ⟨yoneda.preimage (πV.a ≫ (selectedCoarseDenseAffineOpen X V).1.hom.hom)⟩
  haveI : LocallyOfFiniteType (πV.U ↘ Spec (CommRingCat.of K)) := hπVFT
  obtain ⟨u, hu⟩ := etaleAtlas_points_surjective πW.a πW.isEtaleAtlas x
  dsimp only at hu
  set gW : yoneda.obj πW.U ⟶ (selectedCoarseDenseAffineOpen X V).1.left.obj :=
    πW.a ≫ f.left.hom with hgW
  let hr := πV.isEtaleAtlas.relativelyRepresentable
  let T : Scheme.{u} := hr.pullback gW
  let pT : T ⟶ πW.U := hr.snd gW
  let pU : T ⟶ πV.U := hr.fst' gW
  haveI : Etale pT := πV.isEtaleAtlas.etale_snd gW
  have hpT_surj : Surjective pT := πV.isEtaleAtlas.surjective_snd gW
  have hsq : yoneda.map pU ≫ πV.a = yoneda.map pT ≫ gW := (hr.isPullback' gW).w
  obtain ⟨t, ht⟩ : ∃ t : T, pT.base t = u := hpT_surj.surj u
  letI : T.Over (Spec (CommRingCat.of K)) :=
    ⟨pT ≫ (πW.U ↘ Spec (CommRingCat.of K))⟩
  haveI : LocallyOfFiniteType (T ↘ Spec (CommRingCat.of K)) :=
    inferInstanceAs (LocallyOfFiniteType (pT ≫ (πW.U ↘ Spec (CommRingCat.of K))))
  have hcommT : pU ≫ (πV.U ↘ Spec (CommRingCat.of K)) =
      pT ≫ (πW.U ↘ Spec (CommRingCat.of K)) := by
    apply yoneda.map_injective
    have hsV : (πV.U ↘ Spec (CommRingCat.of K)) =
        yoneda.preimage (πV.a ≫ (selectedCoarseDenseAffineOpen X V).1.hom.hom) := rfl
    have hsW : (πW.U ↘ Spec (CommRingCat.of K)) =
        yoneda.preimage (πW.a ≫ (selectedCoarseDenseAffineOpen S W).1.hom.hom) := rfl
    rw [hsV, hsW]
    simp only [Functor.map_comp, Functor.map_preimage]
    calc yoneda.map pU ≫ πV.a ≫ (selectedCoarseDenseAffineOpen X V).1.hom.hom
        = yoneda.map pT ≫ gW ≫ (selectedCoarseDenseAffineOpen X V).1.hom.hom :=
          congrArg (· ≫ (selectedCoarseDenseAffineOpen X V).1.hom.hom) hsq
      _ = yoneda.map pT ≫ πW.a ≫ (selectedCoarseDenseAffineOpen S W).1.hom.hom :=
          (congrArg (fun φ => (yoneda.map pT ≫ φ) ≫
            (selectedCoarseDenseAffineOpen X V).1.hom.hom) hgW).trans
            ((Category.assoc _ _ _).trans
              ((congrArg (yoneda.map pT ≫ ·) (Category.assoc _ _ _)).trans
                (congrArg (fun φ => yoneda.map pT ≫ πW.a ≫ φ) hfO)))
  have hv' : Points.map πV.a (schemePoint πV.U (pU.base t)) =
      Points.map f.left.hom x := by
    calc Points.map πV.a (schemePoint πV.U (pU.base t))
        = Points.map (yoneda.map pU ≫ πV.a) (schemePoint T t) := by
          rw [pointsMap_comp, schemePoint_map]
      _ = Points.map (yoneda.map pT ≫ gW) (schemePoint T t) := by rw [hsq]
      _ = Points.map gW (schemePoint πW.U u) := by
          rw [pointsMap_comp, schemePoint_map, ht]
      _ = Points.map f.left.hom x := by
          rw [hgW, pointsMap_comp, hu]
  haveI : QuasiSober (Points (selectedCoarseDenseAffineOpen S W).1.left.obj) :=
    decent_points_quasisober _ hdecW
  haveI : QuasiSober (Points (selectedCoarseDenseAffineOpen X V).1.left.obj) :=
    decent_points_quasisober _ hdecV
  have step1 : @Order.height _ (specializationPreorder
        (Points (selectedCoarseDenseAffineOpen X V).1.left.obj)) (Points.map f.left.hom x) ≤
      @Order.height _ (specializationPreorder πV.U) (pU.base t) := by
    rw [← hv']
    exact decentEtale_points_height_le_chart (K := K) _ hdecV πV (pU.base t)
  have step2 : @Order.height _ (specializationPreorder πV.U) (pU.base t) ≤
      @Order.height _ (specializationPreorder T) t := by
    haveI : pU.IsOver (Spec (CommRingCat.of K)) := ⟨hcommT⟩
    have hle : Order.height (pU.base t) ≤ Order.height t := by
      letI : Algebra (πV.U.residueField (pU.base t)) (T.residueField t) :=
        (pU.residueFieldMap t).hom.toAlgebra
      haveI : IsScalarTower K (πV.U.residueField (pU.base t)) (T.residueField t) :=
        IsScalarTower.of_algebraMap_eq fun c ↦ (pU.residueFieldMap_algebraMap K t c).symm
      rw [TauCeti.AlgebraicGeometry.height_eq_toNat_trdeg_residueField K (pU.base t),
        TauCeti.AlgebraicGeometry.height_eq_toNat_trdeg_residueField K t]
      have h := trdeg_add_eq K (πV.U.residueField (pU.base t)) (A := T.residueField t)
      have hfin := HodgeAtoms.AlgebraicCycle.NormPushforward.trdeg_residueField_lt_aleph0 K t
      exact_mod_cast Cardinal.toNat_le_toNat (h ▸ le_self_add) hfin
    exact hle
  have step3 : @Order.height _ (specializationPreorder T) t =
      @Order.height _ (specializationPreorder πW.U) u := by
    haveI : LocallyOfFiniteType (pT ≫ (πW.U ↘ Spec (CommRingCat.of K))) := by
      infer_instance
    have h := etaleScheme_height_eq (pT ≫ (πW.U ↘ Spec (CommRingCat.of K)))
      (πW.U ↘ Spec (CommRingCat.of K)) pT rfl t
    rw [ht] at h
    exact h.symm
  have step4 : @Order.height _ (specializationPreorder πW.U) u ≤
      @Order.height _ (specializationPreorder
        (Points (selectedCoarseDenseAffineOpen S W).1.left.obj)) x := by
    rw [← hu]
    exact decentEtale_chart_height_le_points _ hdecW πW u
  rw [← TauCeti.height_eq_topologicalKrullDim_closure_singleton (Points.map f.left.hom x),
    ← TauCeti.height_eq_topologicalKrullDim_closure_singleton x, WithBot.coe_le_coe]
  exact step1.trans (step2.trans (step3.le.trans step4))

end HodgeAtoms.Stack
