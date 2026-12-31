module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.genus_zero_stable_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.projective_effective_curve_homology
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.no_points_of_no_complex_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.arbitrary_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_normalized_component_sums
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.homologyComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.projective_effective_curve_homology.api
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class.projective_line_holomorphic_automorphisms_preserve_complex_fundamental_class.projective_line_connected

public section

open CategoryTheory AlgebraicGeometry Opposite
open scoped DirectSum

namespace HodgeAtoms

local instance : LocallyOfFiniteType (Over.mk (𝟙 (Spec (.of ℂ)))).hom :=
  inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of ℂ))))

/-- A nonzero fixed-class descendant correlator forces the existence of a genus-zero
stable map over the complex point representing `β`: if no complex family of that degree
existed, the stable-map stack would have no points (the empty-moduli clause of the
Gromov–Witten axioms), so the descendant evaluation cycle, the cycle class and the pairing
would all vanish. -/
theorem exists_stableMap_of_correlator_ne_zero
    (Y : SmoothProjectiveComplexVariety) (n : ℕ) (b : Fin n → ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (α : Fin n → ⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r))
    (h : (descendantCorrelators Y n b).1 β α ≠ 0) :
    Nonempty (Stack.GenusZeroStableMap Y.over n β (Over.mk (𝟙 (Spec (.of ℂ))))) := by
  classical
  let point := Over.mk (𝟙 (Spec (.of ℂ)))
  let : LocallyOfFiniteType point.hom :=
    inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of ℂ))))
  let : QuasiCompact point.hom :=
    inferInstanceAs (QuasiCompact (𝟙 (Spec (.of ℂ))))
  have hnot : ¬ IsEmpty
      ((Stack.degreeStableMapProperty Y n β).prop ⟨op point⟩).FullSubcategory := by
    intro hEmpty
    exact h (descendantCorrelators_fst_eq_zero_of_isEmpty Y n b β α
      (stableMap_points_empty_of_no_complex_family Y n β hEmpty))
  obtain ⟨x⟩ := not_isEmpty_iff.mp hnot
  have hComparison :=
    (Stack.arbitraryBaseStableMapHomologicalDegreeSubstack_baseChange.{0} Y n).2.1 point β
  have hDegree : finiteTypeHomologicalDegreeOpen Y.scheme Y.structureMap n point x.obj β = ⊤ :=
    Eq.mp (congrFun hComparison x.obj) x.property.1
  have hLocus := congrArg (fun U : point.left.Opens => (U : Set point.left)) hDegree
  let family : (Stack.stableMapSlicePseudofunctor Y.structureMap n).obj ⟨op point⟩ :=
    ⟨x.obj, x.property.2⟩
  exact ⟨⟨family, hLocus⟩⟩

/-- A homology class represented by a genus-zero stable map over the complex point lies in
the effective integral curve-class monoid: the normalized component sum exhibits it as a
finite sum of pushforwards of the complex fundamental classes of smooth connected
projective curves. -/
theorem stableMap_mem_projectiveEffectiveCurveHomology
    (Y : SmoothProjectiveComplexVariety) {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    (F : Stack.GenusZeroStableMap Y.over n β (Over.mk (𝟙 (Spec (.of ℂ))))) :
    β ∈ projectiveEffectiveCurveHomology Y.over := by
  classical
  obtain ⟨V, _hV, g, _hCycle, hDegree⟩ := stableMapPoint_normalizedComponentSums Y.over F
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
  rw [← hDegree, hsum]
  refine AddSubmonoid.sum_mem (projectiveEffectiveCurveHomology Y.over) fun v _ => ?_
  rw [← hterm v]
  exact isOrientedProjectiveCurveImage_mem
    (isOrientedProjectiveCurveImage_mk Y.over
      (Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ)))) projective_line_connected
      (projective_space_smooth_relative_dimension 1)
      ⟨⟨{ ambientDimension := 1
          immersion := 𝟙 (Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ)))).left
          immersion_toBase := Category.id_comp _ }⟩⟩
      (g v) c hc)

end HodgeAtoms
