module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.projective_has_ample_invertible_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_image_cycle_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- For a projective target, a single effective numerical class has finite stable-map
homological support. -/
@[blueprint "gw_represented_stable_map_homology_classes_finite"]
theorem representedStableMapHomologyClasses_finite
    (Y : SmoothProjectiveComplexVariety)
    (a : effectiveNumericalCurveClasses Y.structureMap) :
    (representedStableMapHomologyClasses Y.over a).Finite := by
  let hd := Smooth.exists_smoothOfRelativeDimension Y.structureMap
  let : SmoothOfRelativeDimension hd.choose Y.over.hom := hd.choose_spec
  let : T2Space (ComplexPoint Y.over) :=
    ComplexPoint.t2Space_of_pair_mem_affineOpen Y.over (fun z w =>
      ProjectiveSpace.Presentation.pair_mem_affineOpen
        (Classical.choice (AlgebraicGeometry.IsProjective.nonempty_presentation (f := Y.over.hom))) z w)
  let : SecondCountableTopology (ComplexPoint Y.over) :=
    generalAnalyticLineBundle_finite_type_second_countable Y.over
  have hP := smoothProjectiveComplexVariety_isGrothendieckProjective Y
  let : Y.scheme.Over (Spec (.of ℂ)) := ⟨Y.structureMap⟩
  let : IsGrothendieckProjective (Y.scheme ↘ Spec (.of ℂ)) := hP
  obtain ⟨A, hA⟩ := projectiveHasAmpleInvertibleSheaf ℂ Y.scheme
  let degree := degreeOnNumericalQuotient Y.structureMap A
  refine (boundedDegreeFiniteness Y hP hd.choose A hA (degree a.1 : ℝ)).2.subset ?_
  intro β hβ
  obtain ⟨n, F, hF⟩ := hβ
  let point := Over.mk (𝟙 (Spec (.of ℂ)))
  let hPoint : LocallyOfFiniteType point.hom :=
    inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of ℂ))))
  refine ⟨⟨point, hPoint, n, 𝟙 point, ⟨F⟩⟩, ?_⟩
  have hdegree : cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing Y.structureMap A
      (markedMapPointImageCycle Y.structureMap F.toStableMap.obj) = degree a.1 :=
    congrArg degree hF
  have hpair := stableMapPointImageCycle_pairing Y.over hd.choose A F
  exact_mod_cast (hpair.symm.trans hdegree).le

end HodgeAtoms
