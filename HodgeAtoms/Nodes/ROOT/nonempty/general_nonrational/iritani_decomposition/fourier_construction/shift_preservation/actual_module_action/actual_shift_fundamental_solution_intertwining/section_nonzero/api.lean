module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass
import all HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.cup_at_zero.degree_zero_primary_correlators.fiber_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class

public noncomputable section

open AlgebraicGeometry CategoryTheory AlgebraicTopology.Singular
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped AlgebraicGeometry Manifold ContDiff

namespace HodgeAtoms

/-- A section has nonzero degree because its projection has local degree one. -/
theorem SeidelVariety.isSectionClass_ne_zero {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (E : SeidelVariety k Y) {ε : effectiveNumericalCurveClasses E.variety.structureMap}
    {sec : EquivariantNumericalCurveGroup Y.over} (h : E.IsSectionClass ε sec) : ε ≠ 0 := by
  classical
  rintro rfl
  obtain ⟨φ,hφ,c,hc,hproj,_⟩ := h
  have hc' := (Set.Finite.mem_toFinset (representedStableMapHomologyClasses_finite E.variety 0)).mpr hc
  rw [fiber_zero, Finset.mem_singleton] at hc'
  rw [hc', map_zero, map_zero] at hproj
  let P := Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ)))
  let : SmoothOfRelativeDimension 1 P.hom := projective_space_smooth_relative_dimension 1
  let : IsProjective P.hom :=
    ⟨⟨{ ambientDimension := 1
        immersion := 𝟙 P.left
        immersion_toBase := Category.id_comp _ }⟩⟩
  let : ConnectedSpace P.left := projective_line_connected
  let x : ComplexPoint P := ComplexProjectiveSpace.projectivizationToComplexPoint (n := 1)
    (Projectivization.mk ℂ (fun _ => (1 : ℂ)) (by
      intro he
      exact one_ne_zero (congrFun he 0)))
  have hloc := (Classical.choose_spec (integral_complex_fundamental_class 1 P)).1
    x _ (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source _ x)
  rw [← hproj] at hloc
  have hz := (map_zero (relativeHomologyProjection ℤ (pointComplementPair x) (2 * 1)).hom).symm.trans hloc
  apply (zero_ne_one : (0 : ℤ) ≠ 1)
  apply (chartLocalClass_zsmul_bijective 1 (chartAt (Fin 1 → ℂ) x) x (mem_chart_source _ x)).1
  simpa only [zero_smul, one_smul] using hz

end HodgeAtoms
