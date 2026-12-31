module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.postcomp_slice_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.postcomp_slice_coherence.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.postcomp_slice_basic.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
public import HodgeAtoms.Nodes.def.concept.gw.finite_type_homological_degree_open
public import HodgeAtoms.Nodes.def.concept.gw.finite_type_homological_degree_open.api.coe
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.descended_degree_open.api
public import HodgeAtoms.Nodes.def.stack_layer.users.concepts.marked_map_degree_locus.api.mem_iff
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.marked_map_fibre_degree_postcomp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.integral_homology_map_iso
public import HodgeAtoms.Nodes.def.stack_layer.stable_map_object_property.api
public import HodgeAtoms.Nodes.def.stack_layer.is_stable_map.postcomp_iff
public import Other.AlgebraicGeometry.SmoothProjectiveVariety

noncomputable section

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open AlgebraicTopology AlgebraicTopology.Singular
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

/-- L1: at a complex point, postcomposing a marked map with a target isomorphism postcomposes
the fibre degree by the induced integral homology pushforward. -/
theorem markedMapPostcomp_fibreDegree
    (Y Y' : SmoothProjectiveComplexVariety) (e : Y.scheme ≅ Y'.scheme)
    (he : e.hom ≫ Y'.structureMap = Y.structureMap) (n : ℕ)
    (B : Over (Spec (.of ℂ)))
    (η : (markedMapSlicePseudofunctor Y.structureMap n).obj
      (LocallyDiscrete.mk (op B)))
    (s : ComplexPoint B) :
    let eO : Y.over ⟶ Y'.over := Over.homMk e.hom he
    let η' : (markedMapSlicePseudofunctor Y'.structureMap n).obj
        (LocallyDiscrete.mk (op B)) :=
      (markedMapPostcompApp Y.structureMap Y'.structureMap e he n B).obj η
    markedMapFibreDegree Y'.scheme Y'.structureMap n
        (((markedMapSlicePseudofunctor Y'.structureMap n).map s.op.toLoc).toFunctor.obj η')
      =
      IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map eO)
        (markedMapFibreDegree Y.scheme Y.structureMap n
          (((markedMapSlicePseudofunctor Y.structureMap n).map s.op.toLoc).toFunctor.obj η)) := by
  intro eO η'
  let P : Over (Spec (.of ℂ)) := Over.mk (𝟙 (Spec (.of ℂ)))
  let η_s : (markedMapSlicePseudofunctor Y.structureMap n).obj
      (LocallyDiscrete.mk (op P)) :=
    ((markedMapSlicePseudofunctor Y.structureMap n).map s.op.toLoc).toFunctor.obj η
  have hNat :
      markedMapFibreDegree Y'.scheme Y'.structureMap n
          (((markedMapSlicePseudofunctor Y'.structureMap n).map s.op.toLoc).toFunctor.obj η')
        =
      markedMapFibreDegree Y'.scheme Y'.structureMap n
          ((markedMapPostcompApp Y.structureMap Y'.structureMap e he n P).obj η_s) := by
    exact (markedMapFibreDegree_eq_of_iso Y'.scheme Y'.structureMap n
      (markedMapPostcompNatObj Y.structureMap Y'.structureMap e he n s.op.toLoc η)).symm
  have hPost :
      markedMapFibreDegree Y'.scheme Y'.structureMap n
          ((markedMapPostcompApp Y.structureMap Y'.structureMap e he n P).obj η_s)
        =
      IntegralKronecker.integralHomologyMap 2
        (complexAnalytification.map (Over.homMk e.hom he :
          Over.mk Y.structureMap ⟶ Over.mk Y'.structureMap))
        (markedMapFibreDegree Y.scheme Y.structureMap n η_s) := by
    have hPost' := markedMapFibreDegree_postcompApp
      (fA := Y.structureMap) (fB := Y'.structureMap)
      e he n η_s
    exact hPost'
  exact hNat.trans hPost

/-- The degree-`β` open of a finite-type family is carried to the degree-`e_* β` open of its
postcomposition with a target isomorphism. -/
theorem finiteTypeHomologicalDegreeOpen_postcomp_iso
    (Y Y' : SmoothProjectiveComplexVariety) (e : Y.scheme ≅ Y'.scheme)
    (he : e.hom ≫ Y'.structureMap = Y.structureMap) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (B : Over (Spec (.of ℂ))) [LocallyOfFiniteType B.hom]
    (η : (markedMapSlicePseudofunctor Y.structureMap n).obj
      (LocallyDiscrete.mk (op B))) :
    let eO : Y.over ⟶ Y'.over := Over.homMk e.hom he
    let β' : IntegralSingularHomology 2 (ComplexPoint Y'.over) :=
      IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map eO) β
    let η' : (markedMapSlicePseudofunctor Y'.structureMap n).obj
        (LocallyDiscrete.mk (op B)) :=
      (markedMapPostcompApp Y.structureMap Y'.structureMap e he n B).obj η
    finiteTypeHomologicalDegreeOpen Y'.scheme Y'.structureMap n B η' β' =
      finiteTypeHomologicalDegreeOpen Y.scheme Y.structureMap n B η β := by
  intro eO β' η'
  apply SetLike.coe_injective
  rw [coe_finiteTypeHomologicalDegreeOpen, coe_finiteTypeHomologicalDegreeOpen]
  ext t
  rw [Stack.mem_markedMapDegreeLocus_iff, Stack.mem_markedMapDegreeLocus_iff]
  refine exists_congr fun Z => and_congr_right fun _ => and_congr_right fun _ => ?_
  refine forall_congr' fun s => imp_congr_right fun _ => ?_
  have hfib := markedMapPostcomp_fibreDegree Y Y' e he n B η s
  have hinj : Function.Injective
      (IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map eO)) := by
    let eO_iso : Y.over ≅ Y'.over := Over.isoMk e he
    have hbij := IntegralKronecker.integralHomologyMap_bijective_of_isIso
      (complexAnalytification.mapIso eO_iso)
    have heq : eO_iso.hom = eO := by
      apply Over.OverMorphism.ext
      simp only [eO_iso, Over.isoMk_hom_left]
      rfl
    have hmap : (complexAnalytification.mapIso eO_iso).hom =
        complexAnalytification.map eO := by
      rw [Functor.mapIso_hom, heq]
    rw [hmap] at hbij
    exact hbij.1
  dsimp only [β']
  rw [hfib]
  exact ⟨fun h => hinj h, fun h => congrArg _ h⟩

namespace Stack

/-- Postcomposition with a target isomorphism preserves membership in the fixed-degree stable-map
locus, sending `β` to `e_* β`. -/
theorem degreeStableMapProperty_postcomp_iso
    (Y Y' : SmoothProjectiveComplexVariety) (e : Y.scheme ≅ Y'.scheme)
    (he : e.hom ≫ Y'.structureMap = Y.structureMap) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    {T : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ}
    (ξ : (markedMapSlicePseudofunctor Y.structureMap n).obj T)
    (hξ : (degreeStableMapProperty Y n β).prop T ξ) :
    let eO : Y.over ⟶ Y'.over := Over.homMk e.hom he
    let β' := IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map eO) β
    (degreeStableMapProperty Y' n β').prop T
      (((markedMapPostcompSlice Y.structureMap Y'.structureMap e he n).app T).toFunctor.obj
        ξ) := by
  intro eO β'
  let ξ' : (markedMapSlicePseudofunctor Y'.structureMap n).obj T :=
    ((markedMapPostcompSlice Y.structureMap Y'.structureMap e he n).app T).toFunctor.obj ξ
  let ξp : (markedMapSlicePseudofunctor Y'.structureMap n).obj T :=
    (markedMapPostcompApp Y.structureMap Y'.structureMap e he n T.as.unop).obj ξ
  have hξ'app : ξ' = ξp :=
    markedMapPostcompSlice_app_obj Y.structureMap Y'.structureMap e he n T ξ
  change (degreeStableMapProperty Y' n β').prop T ξ'
  rw [hξ'app]
  apply degreeStableMapProperty_intro
  · have hdegY : markedMapDescendedDegreeOpen Y.structureMap n T.as.unop ξ β = ⊤ :=
      degreeStableMapProperty_degree hξ
    change markedMapDescendedDegreeOpen Y'.structureMap n T.as.unop ξp β' = ⊤
    rw [eq_top_iff, ← hdegY]
    refine iSup₂_le fun U hU => iSup_le fun m => ?_
    let U₀ := Over.mk (U.ι ≫ T.as.unop.hom)
    let i : U₀ ⟶ T.as.unop := Over.homMk U.ι rfl
    let eta' : (markedMapSlicePseudofunctor Y'.structureMap n).obj
        (LocallyDiscrete.mk (op m.T)) :=
      (markedMapPostcompApp Y.structureMap Y'.structureMap e he n m.T).obj m.eta
    have hnat_m :
        ((markedMapSlicePseudofunctor Y'.structureMap n).map m.phi.op.toLoc).toFunctor.obj
            eta'
          ≅
        ((markedMapPostcompApp Y.structureMap Y'.structureMap e he n U₀).obj
          (((markedMapSlicePseudofunctor Y.structureMap n).map m.phi.op.toLoc).toFunctor.obj
            m.eta)) :=
      (markedMapPostcompNatObj Y.structureMap Y'.structureMap e he n m.phi.op.toLoc
        m.eta).symm
    have hnat_i :
        ((markedMapPostcompApp Y.structureMap Y'.structureMap e he n U₀).obj
          (((markedMapSlicePseudofunctor Y.structureMap n).map i.op.toLoc).toFunctor.obj ξ))
          ≅
        ((markedMapSlicePseudofunctor Y'.structureMap n).map i.op.toLoc).toFunctor.obj ξp :=
      markedMapPostcompNatObj Y.structureMap Y'.structureMap e he n i.op.toLoc ξ
    have htheta' :
        ((markedMapSlicePseudofunctor Y'.structureMap n).map m.phi.op.toLoc).toFunctor.obj
            eta'
          ≅
        ((markedMapSlicePseudofunctor Y'.structureMap n).map i.op.toLoc).toFunctor.obj ξp :=
      hnat_m ≪≫
        (Functor.mapIso (markedMapPostcompApp Y.structureMap Y'.structureMap e he n U₀)
          m.theta) ≪≫
        hnat_i
    let m' : FiniteTypeModelData Y'.structureMap n U₀
        (((markedMapSlicePseudofunctor Y'.structureMap n).map i.op.toLoc).toFunctor.obj
          ξp) :=
      { T := m.T
        finiteType := m.finiteType
        eta := eta'
        phi := m.phi
        theta := htheta' }
    have hopen :
        letI := m'.finiteType.1
        finiteTypeHomologicalDegreeOpen Y'.scheme Y'.structureMap n m'.T m'.eta β'
          =
        finiteTypeHomologicalDegreeOpen Y.scheme Y.structureMap n m.T m.eta β := by
      letI := m.finiteType.1
      exact finiteTypeHomologicalDegreeOpen_postcomp_iso Y Y' e he n β m.T m.eta
    refine le_trans ?_ (le_iSup₂_of_le U hU (le_iSup_of_le m' le_rfl))
    simp only [m', hopen]
    exact le_rfl
  · have hstabY : (stableMapObjectProperty Y.structureMap n).prop T ξ :=
      degreeStableMapProperty_stable hξ
    rw [stableMapObjectProperty_prop_iff] at hstabY ⊢
    have hof : ξp.of.obj =
        ((markedMapPostcompApp Y.structureMap Y'.structureMap e he n T.as.unop).obj ξ).of.obj :=
      rfl
    change TauCeti.AlgebraicGeometry.PrestableMap.IsStableMap ξp.of.obj
    rw [hof]
    rw [markedMapPostcompApp_obj_of_obj Y.structureMap Y'.structureMap e he n T.as.unop ξ]
    change TauCeti.AlgebraicGeometry.PrestableMap.IsStableMap
      (ξ.of.obj.postcomp
        (markedMapPostcompTarget Y.structureMap Y'.structureMap e he T.as.unop)
        (markedMapPostcompTarget_snd Y.structureMap Y'.structureMap e he T.as.unop))
    haveI : IsIso e.hom := e.isIso_hom
    have hIsoTarget : IsIso
        (markedMapPostcompTarget Y.structureMap Y'.structureMap e he T.as.unop) :=
      markedMapPostcompTarget_isIso Y.structureMap Y'.structureMap e he T.as.unop
    haveI : IsIso (markedMapPostcompTarget Y.structureMap Y'.structureMap e he T.as.unop) :=
      hIsoTarget
    haveI : IsPreimmersion
        (markedMapPostcompTarget Y.structureMap Y'.structureMap e he T.as.unop) :=
      inferInstance
    exact (isStableMap_postcomp_iff ξ.of.obj
      (markedMapPostcompTarget Y.structureMap Y'.structureMap e he T.as.unop)
      (markedMapPostcompTarget_snd Y.structureMap Y'.structureMap e he T.as.unop)).mpr hstabY

end Stack

end HodgeAtoms
