module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward_public.properNumericalCurvePushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes_finite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
import HodgeAtoms.Nodes.def.stack_layer.stable_map_slice_pseudofunctor.api
import HodgeAtoms.Nodes.def.stack_layer.stable_map_object_property.api
import HodgeAtoms.Nodes.def.stack_layer.is_stable_map.postcomp_iff
import HodgeAtoms.Nodes.def.stack_layer.users.concepts.marked_map_degree_locus.api.mem_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.smoothing_target.fibre_degree
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_evaluation
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_evaluation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.target.api
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Map
import TauCeti.AlgebraicGeometry.Curves.Prestable
import HodgeAtoms.Nodes.def.stack_layer.marked_map_slice_pseudofunctor.api
import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward.api.properNumericalCurvePushforward_mk
import HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle_public.imageCycle

public noncomputable section


open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward (properNumericalCurvePushforward)

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))



/-- The point-image cycle of a postcomposed marked map is the pushforward of the cycle. -/
@[blueprint "HodgeAtoms.markedMapPointImageCycle_postcomp_inclusion"]
theorem markedMapPointImageCycle_postcomp_inclusion (V V' : SmoothProjectiveComplexVariety)
    (j : V'.over ⟶ V.over) [IsClosedImmersion j.left] {n : ℕ}
    (eta : Stack.MarkedMapObject V'.over.hom (𝟙 (Spec (.of ℂ))) n)
    (θ : pullback V'.over.hom (𝟙 (Spec (.of ℂ))) ⟶
      pullback V.over.hom (𝟙 (Spec (.of ℂ))))
    (hθsnd : θ ≫ pullback.snd V.over.hom (𝟙 (Spec (.of ℂ))) =
      pullback.snd V'.over.hom (𝟙 (Spec (.of ℂ))))
    (hθfst : θ ≫ pullback.fst V.over.hom (𝟙 (Spec (.of ℂ))) =
      pullback.fst V'.over.hom (𝟙 (Spec (.of ℂ))) ≫ j.left) :
    markedMapPointImageCycle V.over.hom
        ⟨⟨(PrestableMap.postcompFunctor θ hθsnd).obj eta.of.obj, eta.of.property⟩⟩ =
      pushOneCycle j.left (Over.w j) (markedMapPointImageCycle V'.over.hom eta) := by
  classical
  letI : PrestableFamily eta.of.obj.curve.toBase := eta.of.obj.curve.prestableFamily
  haveI : LocallyOfFiniteType eta.of.obj.curve.toBase :=
    (inferInstance : PrestableFamily eta.of.obj.curve.toBase).toIsProper.toLocallyOfFiniteType
  letI : PrestableFamily (eta.of.obj.postcomp θ hθsnd).curve.toBase :=
    (eta.of.obj.postcomp θ hθsnd).curve.prestableFamily
  haveI : LocallyOfFiniteType (eta.of.obj.postcomp θ hθsnd).curve.toBase :=
    (inferInstance : PrestableFamily (eta.of.obj.postcomp θ hθsnd).curve.toBase).toIsProper.toLocallyOfFiniteType
  haveI : IsNoetherian eta.of.obj.curve.total := by
    refine { toIsLocallyNoetherian := ?_, toCompactSpace := ?_ }
    · exact LocallyOfFiniteType.isLocallyNoetherian eta.of.obj.curve.toBase
    · exact QuasiCompact.compactSpace_of_compactSpace eta.of.obj.curve.toBase
  haveI : IsNoetherian (Over.mk eta.of.obj.curve.toBase).left :=
    inferInstanceAs (IsNoetherian eta.of.obj.curve.total)
  haveI : IsNoetherian (eta.of.obj.postcomp θ hθsnd).curve.total := by
    refine { toIsLocallyNoetherian := ?_, toCompactSpace := ?_ }
    · exact LocallyOfFiniteType.isLocallyNoetherian (eta.of.obj.postcomp θ hθsnd).curve.toBase
    · exact QuasiCompact.compactSpace_of_compactSpace (eta.of.obj.postcomp θ hθsnd).curve.toBase
  show HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle.imageCycle ((eta.of.obj.postcomp θ hθsnd).map ≫
        pullback.fst V.over.hom (𝟙 (Spec (.of ℂ)))) =
      pushOneCycle j.left (Over.w j)
        (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle.imageCycle (eta.of.obj.map ≫
          pullback.fst V'.over.hom (𝟙 (Spec (.of ℂ)))))
  have hmap : (eta.of.obj.postcomp θ hθsnd).map ≫
        pullback.fst V.over.hom (𝟙 (Spec (.of ℂ))) =
      (eta.of.obj.map ≫ pullback.fst V'.over.hom (𝟙 (Spec (.of ℂ)))) ≫
        j.left := by
    show (eta.of.obj.map ≫ θ) ≫
        pullback.fst V.over.hom (𝟙 (Spec (.of ℂ))) = _
    rw [Category.assoc, hθfst, ← Category.assoc]
  haveI : IsProper (eta.of.obj.map ≫ pullback.snd V'.over.hom (𝟙 (Spec (.of ℂ)))) := by
    rw [eta.of.obj.w]; infer_instance
  haveI : IsProper eta.of.obj.map :=
    IsProper.of_comp eta.of.obj.map (pullback.snd V'.over.hom (𝟙 (Spec (.of ℂ))))
  haveI : IsProper (eta.of.obj.map ≫ pullback.fst V'.over.hom (𝟙 (Spec (.of ℂ)))) := by
    infer_instance
  let hmketa : Over.mk eta.of.obj.curve.toBase ⟶ V'.over :=
    Over.homMk (eta.of.obj.map ≫ pullback.fst V'.over.hom (𝟙 (Spec (.of ℂ)))) (by
      rw [Category.assoc, pullback.condition, Category.comp_id]
      exact eta.of.obj.w)
  haveI : IsProper hmketa.left := by
    show IsProper (eta.of.obj.map ≫ pullback.fst V'.over.hom (𝟙 (Spec (.of ℂ))))
    infer_instance
  rw [hmap]
  exact imageCycle_comp_over (P := Over.mk eta.of.obj.curve.toBase) (Y := V'.over) (B := V.over)
    hmketa j (by exact Over.w j)

/-- The pushforward along a closed immersion of a homology class represented by a stable map is
represented by a stable map. -/
@[blueprint "HodgeAtoms.representedStableMapHomologyClasses_inclusion"]
theorem representedStableMapHomologyClasses_inclusion (V V' : SmoothProjectiveComplexVariety)
    (j : V'.over ⟶ V.over) [IsClosedImmersion j.left]
    (δ : effectiveNumericalCurveClasses V'.structureMap)
    (β : IntegralSingularHomology 2 (ComplexPoint V'.over))
    (hβ : β ∈ representedStableMapHomologyClasses V'.over δ) :
    IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β ∈
      representedStableMapHomologyClasses V.over
        (numericalInclusionPushforward j.left (Over.w j) δ) := by
  obtain ⟨n, F, hF⟩ := hβ
  classical
  haveI : LocallyOfFiniteType (Over.mk (𝟙 (Spec (.of ℂ)))).hom :=
    inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of ℂ))))
  have hw : j.left ≫ V.structureMap = V'.structureMap := Over.w j
  let θ : pullback V'.structureMap (𝟙 (Spec (.of ℂ))) ⟶
      pullback V.structureMap (𝟙 (Spec (.of ℂ))) :=
    pullback.map V'.structureMap (𝟙 _) V.structureMap (𝟙 _) j.left (𝟙 _) (𝟙 _)
      (by simp only [Category.comp_id]; exact hw.symm) (by simp)
  have hθfst : θ ≫ pullback.fst V.structureMap (𝟙 (Spec (.of ℂ))) =
      pullback.fst V'.structureMap (𝟙 (Spec (.of ℂ))) ≫ j.left := by simp [θ]
  have hθsnd : θ ≫ pullback.snd V.structureMap (𝟙 (Spec (.of ℂ))) =
      pullback.snd V'.structureMap (𝟙 (Spec (.of ℂ))) := by simp [θ]
  haveI hθci : IsClosedImmersion θ := by
    have hpb : IsPullback θ (pullback.fst V'.structureMap (𝟙 (Spec (.of ℂ))))
        (pullback.fst V.structureMap (𝟙 (Spec (.of ℂ)))) j.left :=
      IsPullback.pullback_map_fst hw.symm IsPullback.of_id_fst
    exact MorphismProperty.of_isPullback hpb.flip inferInstance
  haveI : IsPreimmersion θ := inferInstance
  let ξ' : (stableMapSlicePseudofunctor V.structureMap n).obj
      (LocallyDiscrete.mk (op (Over.mk (𝟙 (Spec (.of ℂ)))))) :=
    ⟨⟨⟨(PrestableMap.postcompFunctor θ hθsnd).obj F.toStableMap.obj.of.obj,
      F.toStableMap.obj.of.property⟩⟩, by
      show TauCeti.AlgebraicGeometry.PrestableMap.IsStableMap
        ((PrestableMap.postcompFunctor θ hθsnd).obj F.toStableMap.obj.of.obj)
      exact (isStableMap_postcomp_iff _ θ hθsnd).mpr
        (stableMapObjectProperty_prop_iff.mp F.toStableMap.property)⟩
  refine ⟨n, ⟨ξ', ?_⟩, ?_⟩
  · apply Set.eq_univ_of_forall
    intro t
    refine (mem_markedMapDegreeLocus_iff ..).mpr
      ⟨connectedComponent t, ⟨t, rfl⟩, mem_connectedComponent, fun s _ => ?_⟩
    have hdegF : markedMapFibreDegree V'.over.left V'.over.hom n
        (((markedMapSlicePseudofunctor V'.over.hom n).map s.op.toLoc).toFunctor.obj
          F.toStableMap.obj) = β := by
      have hun := Set.eq_univ_iff_forall.mp F.fiber_class s.underlying
      obtain ⟨Z, ⟨t₀, rfl⟩, htZ, hZ⟩ := (mem_markedMapDegreeLocus_iff ..).mp hun
      exact hZ s htZ
    have hpre : (((markedMapSlicePseudofunctor V.structureMap n).map s.op.toLoc).toFunctor.obj
        ξ'.obj).of.obj =
        ((PrestableMap.postcompFunctor θ hθsnd).obj
          ((((markedMapSlicePseudofunctor V'.structureMap n).map s.op.toLoc).toFunctor.obj
            F.toStableMap.obj).of.obj)) := by
      rw [Stack.markedMapSlicePseudofunctor_map_obj, Stack.markedMapSlicePseudofunctor_map_obj]
      show ((F.toStableMap.obj.of.obj.postcomp θ hθsnd).pullback s.left).postcomp
          (pullback.map (pullback.snd V.structureMap (𝟙 (Spec (.of ℂ)))) s.left
            V.structureMap (𝟙 (Spec (.of ℂ))) (pullback.fst V.structureMap (𝟙 (Spec (.of ℂ))))
            (𝟙 _) (𝟙 _) (by simp [pullback.condition]) (by simpa using Over.w s)) (by simp) =
        (((F.toStableMap.obj.of.obj.pullback s.left).postcomp
          (pullback.map (pullback.snd V'.structureMap (𝟙 (Spec (.of ℂ)))) s.left
            V'.structureMap (𝟙 (Spec (.of ℂ))) (pullback.fst V'.structureMap (𝟙 (Spec (.of ℂ))))
            (𝟙 _) (𝟙 _) (by simp [pullback.condition]) (by simpa using Over.w s)) (by simp)).postcomp θ hθsnd)
      rw [PrestableMap.pullback_postcomp, PrestableMap.postcomp_postcomp,
        PrestableMap.postcomp_postcomp]
      congr 1
      apply pullback.hom_ext <;> simp [hθfst, hθsnd]
    have hiso : ((markedMapSlicePseudofunctor V.over.hom n).map s.op.toLoc).toFunctor.obj
        ξ'.obj ≅
        ⟨⟨(PrestableMap.postcompFunctor θ hθsnd).obj
          ((((markedMapSlicePseudofunctor V'.over.hom n).map s.op.toLoc).toFunctor.obj
            F.toStableMap.obj).of.obj), (((markedMapSlicePseudofunctor V'.over.hom n).map
            s.op.toLoc).toFunctor.obj F.toStableMap.obj).of.property⟩⟩ :=
      Core.isoMk (ObjectProperty.isoMk _ (eqToIso hpre))
    rw [markedMapFibreDegree_eq_of_iso V.over.left V.over.hom n hiso,
      markedMapFibreDegree_postcomp_hom V'.over.hom V.over.hom j.left hw θ hθsnd hθfst n (((markedMapSlicePseudofunctor V'.over.hom n).map s.op.toLoc).toFunctor.obj F.toStableMap.obj), hdegF]
    congr 1
  · show QuotientAddGroup.mk (markedMapPointImageCycle V.over.hom ξ'.obj) =
        ((numericalInclusionPushforward j.left (Over.w j) δ).1)
    have hmk : QuotientAddGroup.mk (pushOneCycle j.left (Over.w j)
        (markedMapPointImageCycle V'.over.hom F.toStableMap.obj)) =
        properNumericalCurvePushforward j.left (Over.w j)
          (QuotientAddGroup.mk (markedMapPointImageCycle V'.over.hom F.toStableMap.obj)) := by
      rw [HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward.properNumericalCurvePushforward_mk]
      congr 1
      exact Subtype.ext (pushOneCycle_val _ _ _)
    have hcycle : markedMapPointImageCycle V.over.hom ξ'.obj =
        pushOneCycle j.left (Over.w j)
          (markedMapPointImageCycle V'.over.hom F.toStableMap.obj) :=
      markedMapPointImageCycle_postcomp_inclusion V V' j F.toStableMap.obj θ hθsnd hθfst
    calc QuotientAddGroup.mk (markedMapPointImageCycle V.over.hom ξ'.obj)
        = QuotientAddGroup.mk (pushOneCycle j.left (Over.w j)
            (markedMapPointImageCycle V'.over.hom F.toStableMap.obj)) := by rw [hcycle]
      _ = properNumericalCurvePushforward j.left (Over.w j)
            (QuotientAddGroup.mk (markedMapPointImageCycle V'.over.hom F.toStableMap.obj)) := hmk
      _ = properNumericalCurvePushforward j.left (Over.w j) δ.1 := by rw [hF]
      _ = ((numericalInclusionPushforward j.left (Over.w j) δ).1) :=
          (HodgeAtoms.BlowupCoefficientRings.numericalInclusionPushforward_coe j.left (Over.w j) δ).symm

end HodgeAtoms
