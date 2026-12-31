module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.support_finite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.integral_to_numerical_curve_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.marked_map_point_image_cycle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_curve_classes.api.numericalCurveClassOfMap_mk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_normalized_component_sums
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.homologyComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.projective_effective_curve_homology.api
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class.projective_line_holomorphic_automorphisms_preserve_complex_fundamental_class.projective_line_connected

public section

open CategoryTheory AlgebraicGeometry
open scoped DirectSum
namespace HodgeAtoms
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

open stable_map_image_cycle

/-- The integral degree of a stable map maps to the numerical class of its image cycle. -/
theorem integralToNumericalCurveClass_of_stableMap
    (Y : SmoothProjectiveComplexVariety) {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)} :
    letI : LocallyOfFiniteType (Over.mk (𝟙 (Spec (.of ℂ)))).hom :=
      inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of ℂ))))
    ∀ (F : Stack.GenusZeroStableMap Y.over n β (Over.mk (𝟙 (Spec (.of ℂ))))),
      integralToNumericalCurveClass Y.over
        ⟨β, stableMap_mem_projectiveEffectiveCurveHomology Y F⟩ =
        QuotientAddGroup.mk (markedMapPointImageCycle Y.over.hom F.toStableMap.obj) := by
  classical
  letI : LocallyOfFiniteType (Over.mk (𝟙 (Spec (.of ℂ)))).hom :=
    inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of ℂ))))
  intro F
  let C := Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ)))
  letI : ConnectedSpace C.left := projective_line_connected
  letI : SmoothOfRelativeDimension 1 C.hom := projective_space_smooth_relative_dimension 1
  letI : IsProjective C.hom :=
    ⟨⟨{ ambientDimension := 1
        immersion := 𝟙 C.left
        immersion_toBase := Category.id_comp _ }⟩⟩
  letI : IsNoetherian C.left :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian C.hom
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace C.hom }
  obtain ⟨V, _hV, g, hCycle, hDegree⟩ := stableMapPoint_normalizedComponentSums Y.over F
  obtain ⟨c, hc, hsum⟩ := stableMapHomologyClass_exists_fundamental Y.over V
    (fun v => Point.continuousMap (g v))
  have hterm : ∀ v : V,
      IntegralKronecker.integralHomologyMap 2
          (TopCat.ofHom (Point.continuousMap (g v)))
          ((IntegralKronecker.homologyComparison
            (TopCat.of (ComplexPoint (Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ))))))
            2).symm c) =
        (((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat 2).obj
          (AddCommGrpCat.of ℤ)).map (TopCat.ofHom (Point.continuousMap (g v)))).hom
        ((IntegralKronecker.homologyComparison
          (TopCat.of (ComplexPoint (Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ))))))
          2).symm c) :=
    fun v => IntegralKronecker.integralHomologyMap_apply 2 _ _
  let u : V → ↥(projectiveEffectiveCurveHomology Y.over) := fun v =>
    ⟨IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (Point.continuousMap (g v)))
      ((IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint C)) 2).symm c),
      isOrientedProjectiveCurveImage_mem
        (isOrientedProjectiveCurveImage_mk Y.over C inferInstance inferInstance inferInstance
          (g v) c hc)⟩
  have hu : (⟨β, stableMap_mem_projectiveEffectiveCurveHomology Y F⟩ :
      ↥(projectiveEffectiveCurveHomology Y.over)) = ∑ v, u v := by
    apply Subtype.ext
    rw [AddSubmonoid.coe_finsetSum]
    exact (hDegree.symm.trans hsum).trans
      (Finset.sum_congr rfl fun v _ => (hterm v).symm)
  rw [hu, map_sum, hCycle, ← QuotientAddGroup.mk'_apply, map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  exact (integralToNumericalCurveClass_apply_generator Y.over C (g v) c hc).trans
    (numericalCurveClassOfMap_mk Y.over.hom (g v).left)

end HodgeAtoms
