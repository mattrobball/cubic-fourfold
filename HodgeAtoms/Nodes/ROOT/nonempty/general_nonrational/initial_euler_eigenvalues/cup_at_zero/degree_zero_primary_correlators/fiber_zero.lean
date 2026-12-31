module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.projective_has_ample_invertible_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_image_cycle_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.degree_zero_primary_vanishing.degree_zero_fiber_constant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.arbitrary_base_change
import HodgeAtoms.Nodes.«def».concept.gw.finite_type_homological_degree_open.api.coe
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.degree_zero_three_point_constant_family_family
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf
import Other.AlgebraicGeometry.ComplexPoint.ProjectiveConnected

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing

namespace HodgeAtoms

/-- The finset of represented homology classes over numerical zero is {0}. -/
@[blueprint "ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.cup_at_zero.degree_zero_primary_correlators.fiber_zero"]
theorem fiber_zero (Y : SmoothProjectiveComplexVariety) :
    (representedStableMapHomologyClasses_finite Y
      (0 : Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.effectiveNumericalCurveClasses Y.structureMap)).toFinset = {0} := by
  classical
  ext β
  simp only [Set.Finite.mem_toFinset, Finset.mem_singleton]
  let hd := Smooth.exists_smoothOfRelativeDimension Y.structureMap
  let : SmoothOfRelativeDimension hd.choose Y.over.hom := hd.choose_spec
  let : SmoothOfRelativeDimension hd.choose Y.structureMap := hd.choose_spec
  let : T2Space (ComplexPoint Y.over) :=
    ComplexPoint.t2Space_of_pair_mem_affineOpen Y.over (fun z w =>
      ProjectiveSpace.Presentation.pair_mem_affineOpen
        (Classical.choice (AlgebraicGeometry.IsProjective.nonempty_presentation (f := Y.over.hom))) z w)
  let : SecondCountableTopology (ComplexPoint Y.over) :=
    generalAnalyticLineBundle_finite_type_second_countable Y.over
  have hP := Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smoothProjectiveComplexVariety_isGrothendieckProjective Y
  let : Y.scheme.Over (Spec (.of ℂ)) := ⟨Y.structureMap⟩
  let : IsGrothendieckProjective (Y.scheme ↘ Spec (.of ℂ)) := hP
  obtain ⟨A, hA⟩ := projectiveHasAmpleInvertibleSheaf ℂ Y.scheme
  let point : Over (Spec (.of ℂ)) := Over.mk (𝟙 (Spec (.of ℂ)))
  let : LocallyOfFiniteType point.hom :=
    inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of ℂ))))
  let : QuasiCompact point.hom :=
    inferInstanceAs (QuasiCompact (𝟙 (Spec (.of ℂ))))
  constructor
  · intro hβ
    obtain ⟨n, F, hF⟩ := hβ
    have hmk0 : QuotientAddGroup.mk
        (markedMapPointImageCycle Y.structureMap F.toStableMap.obj) = 0 := hF
    have hmem : markedMapPointImageCycle Y.structureMap F.toStableMap.obj ∈
        ⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme,
          (oneCyclePairing Y.structureMap L).ker :=
      (QuotientAddGroup.eq_zero_iff _).mp hmk0
    have hpairA : oneCyclePairing Y.structureMap A
        (markedMapPointImageCycle Y.structureMap F.toStableMap.obj) = 0 := by
      have hmemA := (AddSubgroup.mem_iInf.mp hmem) A
      exact AddMonoidHom.mem_ker.mp hmemA
    have hpair := stableMapPointImageCycle_pairing Y.over hd.choose A F
    have hfinTop : finiteTypeHomologicalDegreeOpen Y.scheme Y.structureMap n point
        F.toStableMap.obj β = ⊤ := by
      rw [eq_top_iff]
      intro x _
      show x ∈ (finiteTypeHomologicalDegreeOpen Y.scheme Y.structureMap n point
        F.toStableMap.obj β : Set point.left)
      have hloc : Stack.markedMapDegreeLocus Y.scheme Y.structureMap n point
          inferInstance F.toStableMap.obj β = Set.univ := F.fiber_class
      rw [coe_finiteTypeHomologicalDegreeOpen, hloc]
      trivial
    have hbase := (Stack.arbitraryBaseStableMapHomologicalDegreeSubstack_baseChange.{0} Y n).2.1
      point β
    have hdegreeProp : (Stack.markedMapDegreeObjectProperty Y.structureMap n β).prop
        ⟨op point⟩ F.toStableMap.obj := by
      rw [show (Stack.markedMapDegreeObjectProperty Y.structureMap n β).prop ⟨op point⟩
          F.toStableMap.obj = (finiteTypeHomologicalDegreeOpen Y.scheme Y.structureMap n
            point F.toStableMap.obj β = ⊤) from congrFun hbase F.toStableMap.obj]
      exact hfinTop
    let ξdeg : (letI := Stack.degreeStableMapProperty_isClosed Y n β
        (Stack.degreeStableMapProperty Y n β).fullsubcategory.obj
          ⟨op (Over.mk (𝟙 (Spec (.of ℂ))))⟩) :=
      ⟨F.toStableMap.obj, Stack.degreeStableMapProperty_intro hdegreeProp
        F.toStableMap.property⟩
    exact (degreeZero_fiber_constant Y n A hA β hd.choose
      (hpair.symm.trans hpairA) ξdeg).1
  · intro hβeq
    subst hβeq
    obtain ⟨ypt⟩ := AlgebraicGeometry.ComplexPoint.instNonemptyComplexPoint Y.over
    obtain ⟨constant, hFam⟩ := degreeZero_threePoint_constantFamily_family Y
    obtain ⟨ξ, _hξeq, _hξfam⟩ := hFam point ypt
    have hbase0 := (Stack.arbitraryBaseStableMapHomologicalDegreeSubstack_baseChange.{0} Y 3).2.1
      point 0
    have hfinTop0 : finiteTypeHomologicalDegreeOpen Y.scheme Y.structureMap 3 point
        ξ.obj 0 = ⊤ :=
      (congrFun hbase0 ξ.obj).mp (Stack.degreeStableMapProperty_degree ξ.property)
    have hfiber0 : Stack.markedMapDegreeLocus Y.scheme Y.structureMap 3 point
        inferInstance ξ.obj 0 = Set.univ := by
      have hcoe : (finiteTypeHomologicalDegreeOpen Y.scheme Y.structureMap 3 point
          ξ.obj 0 : Set point.left) = Set.univ := by
        rw [hfinTop0]; rfl
      rwa [coe_finiteTypeHomologicalDegreeOpen] at hcoe
    let F0 : Stack.GenusZeroStableMap Y.over 3 0 point :=
      ⟨⟨ξ.obj, Stack.degreeStableMapProperty_stable ξ.property⟩, hfiber0⟩
    have hpair0 : ∀ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme,
        oneCyclePairing Y.structureMap L
          (markedMapPointImageCycle Y.structureMap F0.toStableMap.obj) = 0 := by
      intro L
      have h := stableMapPointImageCycle_pairing Y.over hd.choose L F0
      exact h.trans (by simp)
    have hmem0 : markedMapPointImageCycle Y.structureMap F0.toStableMap.obj ∈
        ⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme,
          (oneCyclePairing Y.structureMap L).ker := by
      rw [AddSubgroup.mem_iInf]
      intro L
      rw [AddMonoidHom.mem_ker]
      exact hpair0 L
    have hmk0 : QuotientAddGroup.mk
        (markedMapPointImageCycle Y.structureMap F0.toStableMap.obj) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr hmem0
    exact ⟨3, F0, hmk0⟩

end HodgeAtoms
