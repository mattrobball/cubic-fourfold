module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_continuousSMul
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.borelGeneratedCurveSubgroup
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.toBorel
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_of_map_to_line
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_normalized_component_sums
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fixed_pointwise.projected_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fixed_pointwise.borel_factor.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fixed_pointwise.square

public section

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.ComplexProjectiveSpace
open AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open scoped MonObj

namespace HodgeAtoms

attribute [local instance high] SubMulAction.mulAction
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "P₁" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

/-- Projecting the Borel class to the Borel point makes the Euler
degree a factor in integral homology. -/
theorem projectedBorelClass_multiple {Y : SmoothProjectiveComplexVariety}
    [MulAction ℂˣ (ComplexPoint Y.over)] {k : ℤ} :
    letI : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
    ∀ (E : SeidelVariety k Y) (π : E.variety.over ⟶ P₁)
      (_ : ∀ z : ComplexPoint E.variety.over, Point.map π z =
        projectivizationToComplexPoint (n := 1)
        (seidelProjection k (ComplexPoint Y.over) (E.points.symm z)))
      (φ : C(SeidelVector, (Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ) : Type)))
      (hφ : ∀ (s : ℂˣ) (v : SeidelVector), (φ (s • v)).val = ((s ^ k : ℂˣ) : ℂ) • (φ v).val)
      (c : IntegralSingularHomology 2 (ComplexPoint E.variety.over)),
      letI : LocallyOfFiniteType (Over.mk (𝟙 S)).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 S))
      ∀ (n : ℕ) (F : Stack.GenusZeroStableMap E.variety.over n c (Over.mk (𝟙 S))),
      let d := oneCyclePairing E.variety.over.hom ((InvertibleSheaf.pullback π.left).obj projectiveLineO1)
        (markedMapPointImageCycle E.variety.over.hom F.toStableMap.obj)
      0 ≤ d ∧ ∃ w : Homology ℤ (borelApproximation PUnit.{1} 2) 2,
        homologyMap ℤ 2 (borelApproximationMap (ContinuousMap.const (ComplexPoint Y.over) PUnit.unit)
          (fun _ _ => Subsingleton.elim _ _) 2)
          (homologyMap ℤ 2 (E.toBorel φ hφ) (IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint E.variety.over)) 2 c)) =
          d • w := by
  letI : LocallyOfFiniteType (Over.mk (𝟙 S)).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 S))
  intro E π hπ φ hφ c n F d
  letI : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
  have hfac := seidelBorelProjectionFactor E π hπ φ hφ
  letI : SmoothOfRelativeDimension 1 (P₁).hom := projective_space_smooth_relative_dimension 1
  letI : IsProjective (P₁).hom :=
    ⟨⟨{ ambientDimension := 1
        immersion := 𝟙 (P₁).left
        immersion_toBase := Category.id_comp _ }⟩⟩
  letI : ConnectedSpace (P₁).left := projective_line_connected
  let u : Homology ℤ (TopCat.of (ComplexPoint P₁)) 2 :=
    Classical.choose (integral_complex_fundamental_class 1 P₁)
  let p := borelApproximationMap (ContinuousMap.const (ComplexPoint Y.over) PUnit.unit)
    (fun _ _ => Subsingleton.elim _ _) 2
  let z := IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint E.variety.over)) 2 c
  have hproj := projectedImageCycle_homology E.variety.over π (n := n) (c := c) F
  exact And.intro hproj.1 (homologyMap_multiple_of_square (E.toBorel φ hφ) p
    (complexAnalytification.map π) hfac z u d hproj.2)

end HodgeAtoms
