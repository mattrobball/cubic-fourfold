module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_continuousSMul
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.borelGeneratedCurveSubgroup
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.toBorel
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_of_map_to_line
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_normalized_component_sums
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fixed_pointwise.weight_divisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fixed_pointwise.multiple

public section

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.ComplexProjectiveSpace
open AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open scoped MonObj

namespace HodgeAtoms

attribute [local instance high] SubMulAction.mulAction
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "P₁" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- The algebraic projected degree divides the signed Borel weight of the
witness. This uses only the factorization and integrality on the Borel point. -/
theorem masterSeidelProjectedDegree_dvd
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) (k a : ℤ) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let Y := masterEquivariantTarget X I
    ∀ (E : SeidelVariety k Y) (π : E.variety.over ⟶ P₁)
      (_ : ∀ z : ComplexPoint E.variety.over, Point.map π z =
        projectivizationToComplexPoint (n := 1)
        (seidelProjection k (ComplexPoint Y.over) (E.points.symm z)))
      (φ : C(SeidelVector, (Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ) : Type)))
      (hφ : ∀ (s : ℂˣ) (v : SeidelVector), (φ (s • v)).val = ((s ^ k : ℂˣ) : ℂ) • (φ v).val)
      (c : IntegralSingularHomology 2 (ComplexPoint E.variety.over))
      (hc : homologyMap ℤ 2 (E.toBorel φ hφ) (IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint E.variety.over)) 2 c) ∈
        borelGeneratedCurveSubgroup Y.over),
      equivariantWeightOnePairing Y.over (QuotientAddGroup.mk ⟨_, hc⟩) = (a : ℂ) →
      letI : LocallyOfFiniteType (Over.mk (𝟙 S)).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 S))
      ∀ (n : ℕ) (F : Stack.GenusZeroStableMap E.variety.over n c (Over.mk (𝟙 S))),
      let d := oneCyclePairing E.variety.over.hom ((InvertibleSheaf.pullback π.left).obj projectiveLineO1)
        (markedMapPointImageCycle E.variety.over.hom F.toStableMap.obj)
      0 ≤ d ∧ d ∣ a := by
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : LocallyOfFiniteType (Over.mk (𝟙 S)).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 S))
  intro Y E π hπ φ hφ c hc hw n F d
  letI : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
  have hp := projectedBorelClass_multiple E π hπ φ hφ c n F
  let z := homologyMap ℤ 2 (E.toBorel φ hφ) (IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint E.variety.over)) 2 c)
  let v : borelGeneratedCurveSubgroup Y.over := ⟨z, hc⟩
  have hdiv : d ∣ a := masterSeidelProjection_dvd g v a d
    (Classical.choose hp.2) hw (Classical.choose_spec hp.2)
  exact ⟨hp.1, hdiv⟩

end HodgeAtoms
