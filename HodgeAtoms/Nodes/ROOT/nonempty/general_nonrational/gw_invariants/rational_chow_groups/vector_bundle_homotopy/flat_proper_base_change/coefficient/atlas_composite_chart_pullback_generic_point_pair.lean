module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.RingTheory.HopkinsLevitzki
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.substack_generic_point_image
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.def.chow.pointed_etale_chart_refinement_common_field_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.dm_integral_substack_generic_point_eq.stack_points_generic_eq_qs_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_chart_pullback_generic_point_image_closed
import HodgeAtoms.Nodes.«def».chow.stack_points_topology.api
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.qc_uc
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import TauCeti.Topology.Sober

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- A scheme chart pullback of the composite `aH ≫ q` has a point above
the generic points of both the chart and `H`. The generic point of `H`
maps under `aH` to the generic point of `W` (hypothesis `hgenH`), hence
under the proper dense-image `q` to the generic point of `V`, which is
also the image of the generic point of the chart; the 2-Cartesian
square lifts this common field point, over a common refinement field,
to a point of `P` over both generic points. Step of
`atlasCompositeChartPullbackScheme`; composite analogue of
`genericChartPullbackGenericPoint` and its lift lemma. -/
@[blueprint "atlas_composite_chart_pullback_generic_point_pair"]
theorem atlasCompositeChartPullbackGenericPointPair {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (hq : IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties S W)
      (closedSubstack_inherits_stack_properties X V) q)
    (hdense : @Dense (dmFiniteTypeProperStacks.points V.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
      {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (q.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)})
    (H : Scheme.{u}) (hHint : IsIntegral H)
    (aH : StackInGroupoids.Hom (schemeStack H) W.W.toStack)
    (hgenH : ∃ η : H, η ∈ genericPoints H ∧
      IsSubstackGenericPointImage S.X W.W
        (dmFiniteTypeProperStacks.pointOfScheme S.X H
          (aH.vcomp (W.W.inclusionOver S).left) η))
    (U_V : Scheme.{u}) (hUV : IsIntegral U_V)
    (aV : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (hgenU : closure {StackPoints.ofScheme aV (genericPoint U_V)} = Set.univ)
    (P : Scheme.{u}) (h0 : P ⟶ U_V)
    (ρ0 : P ⟶ H)
    (hcart0 : IsTwoCartesian (HodgeAtoms.schemeStackMap ρ0)
      (HodgeAtoms.schemeStackMap h0) (aH.vcomp q.left) aV) :
    ∃ x : P, h0.base x = genericPoint U_V ∧ ρ0.base x = genericPoint H := by
  classical
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
    StackPoints.instTopologicalSpace V.W.toStack
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
    StackPoints.instTopologicalSpace W.W.toStack
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points S.X) :=
    StackPoints.instTopologicalSpace S.X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points
      (ClosedSubstack.toStackOver S W.W).toOver.left) :=
    StackPoints.instTopologicalSpace _
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points
      (ClosedSubstack.toStackOver X V.W).toOver.left) :=
    StackPoints.instTopologicalSpace _
  obtain ⟨ηH, hηHgen, hηH⟩ := hgenH
  haveI : IsIntegral H := hHint
  have hηHeq : ηH = genericPoint H :=
    (TauCeti.mem_genericPoints_iff.mp hηHgen (genericPoint H)
      (genericPoint_specializes ηH)).symm
  -- The field point of `W` from `ηH` via `aH`.
  set aW : StackFieldPoint W.W.toStack.toSchPseudofunctor :=
    ⟨Spec (H.residueField ηH),
      ⟨H.residueField ηH, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      (aH.app ⟨op (Spec (H.residueField ηH))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (H.fromSpecResidueField ηH)))⟩ with haWdef
  -- Its image point in `W` is generic, by `hgenH` and injectivity of the
  -- closed-substack point map.
  have hgenW : @IsGenericPoint _ (StackPoints.instTopologicalSpace W.W.toStack)
      (StackPoints.ofScheme aH ηH) Set.univ := by
    haveI := W.W.isClosedUnderMapObj
    obtain ⟨T, t, x, htgen, htx⟩ := hηH
    have h1 : dmFiniteTypeProperStacks.pointOfScheme S.X T
          (t.vcomp (W.W.objects.ι)) x =
        W.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T t x) := by
      rw [dmFiniteTypeProperStacks_pointOfScheme, dmFiniteTypeProperStacks_pointOfScheme]
      rfl
    have h2 : dmFiniteTypeProperStacks.pointOfScheme S.X H
          (aH.vcomp (W.W.inclusionOver S).left) ηH =
        W.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack H aH ηH) := by
      rw [dmFiniteTypeProperStacks_pointOfScheme, dmFiniteTypeProperStacks_pointOfScheme]
      rfl
    have heq : dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T t x =
        dmFiniteTypeProperStacks.pointOfScheme W.W.toStack H aH ηH :=
      W.W.pointsMap_embedding.injective (h1.symm.trans (htx.trans h2))
    rw [dmFiniteTypeProperStacks_pointOfScheme,
      dmFiniteTypeProperStacks_pointOfScheme] at heq
    rw [← heq]
    exact htgen
  -- Hence its image in `V` under `q` is generic: the point map of `q` is
  -- continuous and surjective (dense and closed field-point image).
  have hgenV : closure {StackPoints.ofScheme (aH.vcomp q.left) ηH} = Set.univ := by
    set gq := Classical.choose (points_map_continuous q.left) with hgqdef
    have hgqspec := Classical.choose_spec (points_map_continuous q.left)
    have hgqcont : @Continuous _ _
        (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) gq :=
      hgqspec.1
    rw [dmFiniteTypeProperStacks_pointsTopology] at hgqcont
    have hclosed : IsClosed {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (q.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} :=
      genericChartPullbackGenericPointImageClosed W V q hq
    have huniv : {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (q.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} =
        Set.univ := by
      apply Set.eq_univ_of_forall
      intro y
      have hy : y ∈ closure {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points V.W.toStack from
            Quot.mk _ ⟨a.S, a.isSpecOfField, (q.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} :=
        hdense.closure_eq.symm ▸ Set.mem_univ y
      exact hclosed.closure_subset hy
    have hrange : Set.range gq = Set.univ := by
      apply Set.eq_univ_of_forall
      intro y
      have hy : y ∈ {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points V.W.toStack from
            Quot.mk _ ⟨a.S, a.isSpecOfField, (q.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} := by
        rw [huniv]; exact Set.mem_univ y
      obtain ⟨a, rfl⟩ := hy
      refine ⟨Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩, ?_⟩
      rw [hgqdef]
      exact pointsMap_mk q.left a.S a.isSpecOfField a.x
    have hgqη : gq (StackPoints.ofScheme aH ηH) =
        StackPoints.ofScheme (aH.vcomp q.left) ηH :=
      hgqspec.2 H aH ηH
    have hgenVg : @IsGenericPoint _ (StackPoints.instTopologicalSpace V.W.toStack)
        (StackPoints.ofScheme (aH.vcomp q.left) ηH) Set.univ := by
      have h1 := hgenW.image hgqcont
      have hr : closure (gq '' Set.univ) = Set.univ := by
        rw [Set.image_univ, hrange, closure_univ]
      have h3 : @IsGenericPoint _ (StackPoints.instTopologicalSpace V.W.toStack)
          (gq (StackPoints.ofScheme aH ηH)) Set.univ :=
        (congrArg (fun s : Set (StackPoints V.W.toStack) =>
          @IsGenericPoint _ (StackPoints.instTopologicalSpace V.W.toStack)
            (gq (StackPoints.ofScheme aH ηH)) s) hr).mp h1
      exact (congrArg (fun z : StackPoints V.W.toStack =>
        @IsGenericPoint _ (StackPoints.instTopologicalSpace V.W.toStack) z
          Set.univ) hgqη).mp h3
    exact hgenVg
  -- The two generic points of `V` (from the chart and from `H`) are equal.
  have hX : IsDeligneMumford (V.W.toStackOver X).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (V.W.toStackOver X) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (V.W.toStackOver X) :=
    closedSubstack_inherits_stack_properties X V
  have hEqUV : StackPoints.ofScheme aV (genericPoint U_V) =
      StackPoints.ofScheme (aH.vcomp q.left) ηH := by
    have hgenV' : @IsGenericPoint _
        (StackPoints.instTopologicalSpace V.W.toStack)
        (StackPoints.ofScheme (aH.vcomp q.left) ηH) Set.univ := hgenV
    exact stackPoints_generic_eq_qs_base (V.W.toStackOver X) hX _ _ hgenU hgenV'
  -- Lift over a common field, as in `genericChartPullbackGenericPointLift`.
  set rW : StackInGroupoids.Hom (schemeStack aW.S) V.W.toStack :=
    pointTrans V.W.toStack.toSchPseudofunctor aW.S
      ((q.left.app ⟨op aW.S⟩).toFunctor.obj aW.x) with hrW
  obtain ⟨y0⟩ : Nonempty aW.S := by
    obtain ⟨K, hK, ⟨e⟩⟩ := aW.isSpecOfField
    letI := hK.toField
    exact ⟨e.inv (IsLocalRing.closedPoint K)⟩
  have hrw : StackPoints.ofScheme rW y0 =
      (show dmFiniteTypeProperStacks.points V.W.toStack from
        Quot.mk _ ⟨aW.S, aW.isSpecOfField, (q.left.app ⟨op aW.S⟩).toFunctor.obj aW.x⟩) := by
    rw [StackPoints.ofScheme_eq_ofObj, hrW, StackPoints.ofObj_eq_quot_mk,
      ← StackPoints.mk_eq_quot_mk]
    refine StackPoints.sound (StackPoints.rel_iff.mpr ⟨Spec (aW.S.residueField y0),
      ⟨aW.S.residueField y0, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _,
      aW.S.fromSpecResidueField y0, ⟨?_⟩⟩)
    let F := V.W.toStack.toSchPseudofunctor
    let eId : ∀ {T : Scheme.{u}} (z : F.obj ⟨op T⟩),
        (F.map (𝟙 T).op.toLoc).toFunctor.obj z ≅ z := fun z =>
      ⟨(Cat.Hom.toNatIso (F.mapId ⟨op _⟩)).hom.app z,
        (Cat.Hom.toNatIso (F.mapId ⟨op _⟩)).inv.app z, by simp, by simp⟩
    exact (eId _).trans
      ((F.map (aW.S.fromSpecResidueField y0).op.toLoc).toFunctor.mapIso (eId _))
  have hEqF : StackPoints.ofScheme (aH.vcomp q.left) ηH =
      (show dmFiniteTypeProperStacks.points V.W.toStack from
        Quot.mk _ ⟨aW.S, aW.isSpecOfField, (q.left.app ⟨op aW.S⟩).toFunctor.obj aW.x⟩) := by
    rw [StackPoints.ofScheme_eq_ofObj, StackPoints.ofObj_eq_quot_mk,
      ← StackPoints.mk_eq_quot_mk]
    refine StackPoints.sound (StackPoints.rel_iff.mpr
      ⟨Spec (H.residueField ηH),
        ⟨H.residueField ηH, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩)
    have hφ : (ULift.up (Discrete.mk (H.fromSpecResidueField ηH ≫ 𝟙 H)) :
        (schemeStack H).toSchPseudofunctor.obj
          ⟨op (Spec (H.residueField ηH))⟩) =
        ULift.up (Discrete.mk (H.fromSpecResidueField ηH)) := by
      rw [Category.comp_id]
    have iso_aH : (aH.app ⟨op (Spec (H.residueField ηH))⟩).toFunctor.obj
          (ULift.up (Discrete.mk (H.fromSpecResidueField ηH))) ≅
        (W.W.toStack.toSchPseudofunctor.map
          (H.fromSpecResidueField ηH).op.toLoc).toFunctor.obj
          ((aH.app ⟨op H⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 H)))) :=
      (eqToIso (congrArg
        (aH.app ⟨op (Spec (H.residueField ηH))⟩).toFunctor.obj hφ)).symm ≪≫
        aH.naturalityObjIso (H.fromSpecResidueField ηH).op.toLoc
          (ULift.up (Discrete.mk (𝟙 H)))
    have iso_q : (q.left.app ⟨op (Spec (H.residueField ηH))⟩).toFunctor.obj
          ((W.W.toStack.toSchPseudofunctor.map
            (H.fromSpecResidueField ηH).op.toLoc).toFunctor.obj
            ((aH.app ⟨op H⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 H))))) ≅
        (V.W.toStack.toSchPseudofunctor.map
          (H.fromSpecResidueField ηH).op.toLoc).toFunctor.obj
          ((q.left.app ⟨op H⟩).toFunctor.obj
            ((aH.app ⟨op H⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 H))))) :=
      q.left.naturalityObjIso (H.fromSpecResidueField ηH).op.toLoc _
    exact ((V.W.toStack.toSchPseudofunctor.map
        (𝟙 (Spec (H.residueField ηH))).op.toLoc).toFunctor.mapIso
      (iso_q.symm ≪≫
        ((q.left.app ⟨op (Spec (H.residueField ηH))⟩).toFunctor.mapIso iso_aH).symm))
  have hEq : StackPoints.ofScheme aV (genericPoint U_V) =
      StackPoints.ofScheme rW y0 := by
    rw [hEqUV, hEqF, hrw]
  obtain ⟨L, _hL, iU, jW, hiU, _hjW, ⟨hisoV⟩⟩ :=
    pointedEtaleChartRefinementCommonFieldPoint aV rW (genericPoint U_V) y0 hEq
  obtain ⟨⟨_h1, _h2, _h3, apex, fst, snd, comm, hequiv⟩, hapex, hf, hs⟩ := hcart0
  subst hapex
  have hfst : fst = HodgeAtoms.schemeStackMap ρ0 := eq_of_heq hf
  subst hfst
  have hsnd : snd = HodgeAtoms.schemeStackMap h0 := eq_of_heq hs
  subst hsnd
  set wL : W.W.toStack.toSchPseudofunctor.obj ⟨op L⟩ :=
    (W.W.toStack.toSchPseudofunctor.map jW.op.toLoc).toFunctor.obj aW.x with hwL
  have hrWobj : (rW.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk jW)) =
      (V.W.toStack.toSchPseudofunctor.map jW.op.toLoc).toFunctor.obj
        ((q.left.app ⟨op aW.S⟩).toFunctor.obj aW.x) := rfl
  rw [hrWobj] at hisoV
  have hiso : (q.left.app ⟨op L⟩).toFunctor.obj wL ≅
      (aV.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk iU)) :=
    (q.left.naturalityObjIso jW.op.toLoc aW.x).trans hisoV.symm
  -- Transport the `W`-object along `aH` to an `H`-object over `L`.
  set jH : L ⟶ H := jW ≫ H.fromSpecResidueField ηH with hjH
  have haHiso : (aH.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk jH)) ≅ wL := by
    have hnat := aH.naturalityObjIso jW.op.toLoc
      (ULift.up (Discrete.mk (H.fromSpecResidueField ηH)))
    have hobj : ((schemeStack H).toSchPseudofunctor.map jW.op.toLoc).toFunctor.obj
        (ULift.up (Discrete.mk (H.fromSpecResidueField ηH))) =
        ULift.up (Discrete.mk jH) := rfl
    rw [hobj] at hnat
    exact hnat
  have hisoF : ((aH.vcomp q.left).app ⟨op L⟩).toFunctor.obj
        (ULift.up (Discrete.mk jH)) ≅
      (aV.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk iU)) :=
    ((q.left.app ⟨op L⟩).toFunctor.mapIso haHiso) ≪≫ hiso
  have hess := (hequiv (op L)).essSurj
  obtain ⟨pL, ⟨e⟩⟩ := hess.mem_essImage
    { fst := ULift.up (Discrete.mk jH)
      snd := ULift.up (Discrete.mk iU)
      iso := hisoF }
  set ℓ : L ⟶ P := pL.down.as with hℓdef
  have hℓ : ℓ ≫ h0 = iU := Discrete.eq_of_hom e.hom.snd
  have hℓρ : ℓ ≫ ρ0 = jH := Discrete.eq_of_hom e.hom.fst
  obtain ⟨l0⟩ : Nonempty L := by
    obtain ⟨K, hK, ⟨eL⟩⟩ := _hL
    letI := hK.toField
    exact ⟨eL.inv (IsLocalRing.closedPoint K)⟩
  refine ⟨ℓ l0, ?_, ?_⟩
  · rw [show h0.base (ℓ l0) = (ℓ ≫ h0) l0 from rfl, hℓ]
    exact hiU l0
  · rw [show ρ0.base (ℓ l0) = (ℓ ≫ ρ0) l0 from rfl, hℓρ]
    show jH l0 = genericPoint H
    rw [hjH, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
    exact hηHeq

end HodgeAtoms.Stack
