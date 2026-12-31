module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
public import HodgeAtoms.Nodes.«def».chow.stack_cycles_scheme
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_section_indep_public.single_mem_cyclesOfDimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.cycle_basis_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_closure
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.point_cycle
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.projective_model
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.proper_cover
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.cycle_component
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.factor
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.pushforward
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.image_dimension_le
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.finite_scheme_cover.exists_finite_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.finite_scheme_cover.pushforward_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.finite_scheme_cover.finite_cover_point_over_generic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.integral_substack_dimension_eq_natCast
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_t0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward_public.schemeStackOver_isProper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import TauCeti.AlgebraicGeometry.Chow.Basic
import TauCeti.Topology.KrullDimension.Basic
import HodgeAtoms.Nodes.«def».chow.flat_pullback_cycles
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped TensorProduct Classical Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "Rep(" U ")" => (⟨schemeStack (Over.left U), schemeStackMap (Over.hom U)⟩ : StackOver S)
set_option quotPrecheck false in
local notation3 "PointCycle(" U ", " d ", " x ", " β ")" =>
  (∃ hx : x ∈ Chow.pointsOfDimension (Over.left U) ((d : ℕ) : ℤ),
    LinearMap.lTensor ℚ (exists_addEquiv_cyclesOfDimension_schemeStack (Over.left U)
          ((d : ℕ) : ℤ)).choose.toAddMonoidHom.toIntLinearMap
        ((rationalCycleBasisComparison Rep(U) (schemeStackOver_dm_ft U) ((d : ℕ) : ℤ)).choose β) =
      (1 : ℚ) ⊗ₜ[ℤ] ⟨Function.locallyFinsuppWithin.single x (1 : ℤ),
        HodgeAtoms.Chow.single_mem_cyclesOfDimension hx⟩)

variable {G : StackOver S}

/-- The image in a proper DM stack of the generic point of a `d`-dimensional projective variety
is the generic point of an integral closed substack of some dimension `e ≤ d`, and there is a
smooth projective variety of dimension `e` over that point whose fundamental cycle pushes forward
to a nonzero multiple of the cycle of that substack. -/
theorem exists_reference_of_image_point (hG : IsSeparatedDMFiniteType G)
    (hproper : dmFiniteTypeProperStacks.IsProperStack G)
    (U : Over S) [AlgebraicGeometry.IsIntegral U.left] [IsLocallyNoetherian U.left]
    [IsProjective U.hom] (h : StackOver.Hom Rep(U) G)
    (d : ℕ) (hd : genericPoint U.left ∈ Chow.pointsOfDimension U.left (d : ℤ)) :
    ∃ (e : ℕ) (_ : e ≤ d) (T : Over S) (_ : AlgebraicGeometry.IsIntegral T.left)
      (_ : IsLocallyNoetherian T.left) (_ : IsProjective T.hom) (h' : StackOver.Hom Rep(T) G)
      (hp' : IsProperMorphismDMStacks (schemeStackOver_dm_ft T) hG h')
      (c : ℚ) (V : {W : IntegralSubstack.IntegralClosedSubstack G //
        W.dimension = WithBot.some (Int.toNat (e : ℤ) : ℕ∞) ∧ 0 ≤ (e : ℤ)}),
      genericPoint T.left ∈ Chow.pointsOfDimension T.left (e : ℤ) ∧
      StackPoints.ofScheme h'.left (genericPoint T.left) =
        StackPoints.ofScheme h.left (genericPoint U.left) ∧
      c ≠ 0 ∧
      ∀ β : rationalCycleGroupDMStack Rep(T) (schemeStackOver_dm_ft T).1
          (schemeStackOver_dm_ft T).2.1 (schemeStackOver_dm_ft T).2.2 (e : ℤ),
        PointCycle(T, e, genericPoint T.left, β) →
          cyclePushforward (schemeStackOver_dm_ft T) hG h' hp' (e : ℤ) β =
            c • Finsupp.single V 1 := by
  classical
  have hpU : IsProperMorphismDMStacks (schemeStackOver_dm_ft U) hG h :=
    properDMStack_hom_isProper (schemeStackOver_dm_ft U) hG (schemeStackOver_isProper U) h
  obtain ⟨βU, hβU⟩ := existsPointCycle U d (genericPoint U.left) hd
  obtain ⟨wU, hβUeq, hclwU⟩ := existsSubstackSingle U d βU hβU
  obtain ⟨V, hclV, -⟩ := exists_image_substack_of_pointCycle hG U h hpU d βU hβU
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points G.X) :=
    dmFiniteTypeProperStacks.pointsTopology G.X
  change closure ({StackPoints.ofScheme h.left (genericPoint U.left)} :
      Set (dmFiniteTypeProperStacks.points G.X)) = Set.range V.W.pointsMap at hclV
  obtain ⟨e, he⟩ := integralClosedSubstack_dimension_eq_natCast V
  obtain ⟨rU, hrUproper, hrUcomm, hrUdense⟩ :=
    exists_factor hG U h hpU d wU hclwU V hclV
  have hVle : V.dimension ≤ wU.1.dimension := image_dimension_le wU.1 V rU hrUproper hrUdense
  have hed : e ≤ d := by
    have h1 : (e : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) := by
      have h2 := hVle
      rw [he, wU.2.1] at h2
      simpa using h2
    exact_mod_cast h1
  set hVsub : {W : IntegralClosedSubstack G //
      W.dimension = WithBot.some (Int.toNat (e : ℤ) : ℕ∞) ∧ 0 ≤ (e : ℤ)} :=
    ⟨V, by rw [he]; simp, Int.natCast_nonneg e⟩ with hhVsubdef
  obtain ⟨Z, p, hcover⟩ := finiteSchemeCoverExists G hG
  obtain ⟨hZ, hp, -⟩ := finiteSchemeCoverPushforwardSurjective G hG Z p hcover
  obtain ⟨z, η, hzmap, hηgeneric⟩ := finiteCover_point_overGeneric G hG Z p hcover hZ hp V
  obtain ⟨z0, hz0, hWZdim⟩ :=
    exists_cycleComponent hG Z p hcover hZ hp V z η hzmap hηgeneric
  have hzProper : AlgebraicGeometry.IsProper Z.hom := isProperZ hG Z p hZ hp hproper
  let ιWZ : AlgebraicGeometry.cycleComponent Z.left z0 ⟶ Z.left :=
    AlgebraicGeometry.cycleComponentι Z.left z0
  haveI : AlgebraicGeometry.IsIntegral (AlgebraicGeometry.cycleComponent Z.left z0) :=
    inferInstanceAs (AlgebraicGeometry.IsIntegral
      (AlgebraicGeometry.cycleComponent Z.left z0))
  haveI : AlgebraicGeometry.IsProper (ιWZ ≫ Z.hom) := by
    haveI : AlgebraicGeometry.IsProper Z.hom := hzProper
    infer_instance
  haveI : AlgebraicGeometry.LocallyOfFiniteType (ιWZ ≫ Z.hom) := by
    haveI : AlgebraicGeometry.LocallyOfFiniteType Z.hom := hcover.2.2.2.2.1
    infer_instance
  obtain ⟨Tsch, hTint, rT, hTproj, hTproper, hrTgen, hTdim⟩ :=
    projectiveModel (AlgebraicGeometry.cycleComponent Z.left z0) (ιWZ ≫ Z.hom)
  haveI : AlgebraicGeometry.IsIntegral Tsch := hTint
  have hTe : genericPoint Tsch ∈ Chow.pointsOfDimension Tsch (e : ℤ) := by
    refine TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension.mpr ⟨e, ?_, rfl⟩
    have hh := IsGenericPoint.height_eq_topologicalKrullDim (genericPoint_spec Tsch)
    rw [hTdim, hWZdim, he] at hh
    exact_mod_cast hh
  let T : Over S := Over.mk (rT ≫ ιWZ ≫ Z.hom)
  have hTleft : T.left = Tsch := rfl
  have hThom : T.hom = rT ≫ ιWZ ≫ Z.hom := rfl
  haveI : AlgebraicGeometry.IsIntegral T.left := hTint
  haveI : AlgebraicGeometry.LocallyOfFiniteType T.hom := by
    rw [hThom]
    infer_instance
  haveI : IsLocallyNoetherian T.left := AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian T.hom
  haveI : IsProjective T.hom := hTproj
  let sT : T.left ⟶ Z.left := rT ≫ ιWZ
  have hsThom : sT ≫ Z.hom = T.hom := by rw [hThom]; exact Category.assoc _ _ _
  have hTgen : sT (genericPoint T.left) = z0 := by
    have h1 : ιWZ (genericPoint (AlgebraicGeometry.cycleComponent Z.left z0)) = z0 :=
      HodgeAtoms.Chow.cycleComponentι_genericPoint z0
    change rT (genericPoint Tsch) = genericPoint (AlgebraicGeometry.cycleComponent Z.left z0) at hrTgen
    exact (congrArg ιWZ hrTgen).trans h1
  have hwover : ((schemeStackMap sT).vcomp p.left).vcomp G.toBase =
      schemeStackMap T.hom := by
    have h1 : p.left.vcomp G.toBase = schemeStackMap Z.hom := Over.w p
    calc ((schemeStackMap sT).vcomp p.left).vcomp G.toBase
        = (schemeStackMap sT).vcomp (p.left.vcomp G.toBase) :=
          strongTrans_vcomp_assoc _ _ _
      _ = (schemeStackMap sT).vcomp (schemeStackMap Z.hom) := by rw [h1]
      _ = schemeStackMap T.hom := by
          rw [← HodgeAtoms.Stack.schemeStackMap_comp_eq, hsThom]
  let h' : StackOver.Hom Rep(T) G :=
    Over.homMk ((schemeStackMap sT).vcomp p.left) hwover
  have hh'left : h'.left = (schemeStackMap sT).vcomp p.left := rfl
  haveI : AlgebraicGeometry.IsIntegral T.left := hTint
  have hp' : IsProperMorphismDMStacks (schemeStackOver_dm_ft T) hG h' :=
    properDMStack_hom_isProper (schemeStackOver_dm_ft T) hG (schemeStackOver_isProper T) h'
  have hξ : StackPoints.ofScheme h'.left (genericPoint T.left) =
      StackPoints.ofScheme h.left (genericPoint U.left) := by
    have hκmapV : ∀ y, V.W.pointsMap y =
        stackPointsMap (V.W.inclusionOver G).left y :=
      fun y => (congrFun (ClosedSubstack.stackPointsMap_inclusionOver _ _) y).symm
    have hVη : V.W.pointsMap η = StackPoints.ofScheme h.left (genericPoint U.left) := by
      obtain ⟨ηξ, hηξ⟩ : StackPoints.ofScheme h.left (genericPoint U.left) ∈
          Set.range V.W.pointsMap := hclV ▸ subset_closure rfl
      letI : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology V.W.toStack
      have hgen : closure ({ηξ} : Set (dmFiniteTypeProperStacks.points V.W.toStack)) =
          Set.univ := by
        letI : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
          dmFiniteTypeProperStacks.pointsTopology V.W.toStack
        have hκ : Topology.IsClosedEmbedding V.W.pointsMap :=
          ⟨V.W.pointsMap_embedding, V.W.pointsMap_isClosed_range⟩
        have h1 := hκ.closure_image_eq {ηξ}
        rw [Set.image_singleton, hηξ] at h1
        have h1' : V.W.pointsMap '' closure ({ηξ} :
              Set (dmFiniteTypeProperStacks.points V.W.toStack)) =
            V.W.pointsMap '' Set.univ :=
          h1.symm.trans (hclV.trans Set.image_univ.symm)
        exact Set.image_injective.mpr hκ.injective h1'
      letI : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology V.W.toStack
      haveI : T0Space (dmFiniteTypeProperStacks.points V.W.toStack) :=
        integralClosedSubstack_points_t0Space hG V
      have hηeq : ηξ = η :=
        (inseparable_iff_closure_eq.mpr (by rw [hgen, hηgeneric])).eq
      rw [← hηξ, hηeq]
    have hstep3 : stackPointsMap p.left z = V.W.pointsMap η :=
      (choose_exists_continuous_points_map_mk_eq p.left z).symm.trans
        (hzmap.trans ((choose_exists_continuous_points_map_mk_eq
          (V.W.inclusionOver G).left η).trans (hκmapV η).symm))
    have e2 : StackPoints.ofScheme (schemeStackMap sT) (genericPoint T.left) = z :=
      (schemeStackMap_ofScheme_id sT (genericPoint T.left)).trans
        ((congrArg (StackPoints.ofScheme
          (Pseudofunctor.StrongTrans.id (schemeStack Z.left).toSchPseudofunctor)) hTgen).trans
          hz0)
    exact (stackPointsMap_ofScheme_comp (schemeStackMap sT) p.left
        (genericPoint T.left)).symm.trans
      ((congrArg (stackPointsMap p.left) e2).trans (hstep3.trans hVη))
  have hclT : closure ({StackPoints.ofScheme h'.left (genericPoint T.left)} :
        Set (StackPoints G.X)) =
      (Set.range V.W.pointsMap : Set (StackPoints G.X)) := by
    rw [hξ]
    exact hclV
  obtain ⟨c, hc, hpush⟩ :=
    pushforward_pointCycle hG T h' hp' e (by
      change genericPoint Tsch ∈ Chow.pointsOfDimension Tsch (e : ℤ)
      exact hTe) hVsub hclT
  exact ⟨e, hed, T, hTint, ‹IsLocallyNoetherian T.left›, hTproj, h', hp', c, hVsub,
    (by change genericPoint Tsch ∈ Chow.pointsOfDimension Tsch (e : ℤ); exact hTe),
    hξ, hc, hpush⟩

end HodgeAtoms.Stack
