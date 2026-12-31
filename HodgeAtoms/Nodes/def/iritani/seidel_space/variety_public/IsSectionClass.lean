module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AffineSpace
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.is_virtual_fundamental_class
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.borelGeneratedCurveSubgroup
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.classes
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.isLoopTorusAction
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.toBorel

public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class.projective_line_holomorphic_automorphisms_preserve_complex_fundamental_class.projective_line_connected
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.integral_complex_fundamental_class

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open AlgebraicTopology.Singular
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj AlgebraicGeometry

namespace HodgeAtoms

attribute [local instance high] SubMulAction.mulAction

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))






section

variable {k : ℤ} {Y : SmoothProjectiveComplexVariety} [MulAction ℂˣ (ComplexPoint Y.over)]
  (E : SeidelVariety k Y)






/-- An effective numerical class of a Seidel variety is the section class of an equivariant
numerical curve class `sec` of `Y`: some stable map of that numerical class has a homology class
which projects to the complex fundamental class of the base projective line and is carried to `sec` by the fibrewise map to the Borel construction. -/
@[blueprint "is_seidel_section_class"]
def SeidelVariety.IsSectionClass [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (ε : effectiveNumericalCurveClasses E.variety.structureMap)
    (sec : EquivariantNumericalCurveGroup Y.over) : Prop :=
  let P := Over.mk (ProjectiveSpace.toBase (Fin 2) S)
  letI : SmoothOfRelativeDimension 1 P.hom := projective_space_smooth_relative_dimension 1
  letI : IsProjective P.hom :=
    ⟨⟨{ ambientDimension := 1
        immersion := 𝟙 P.left
        immersion_toBase := Category.id_comp _ }⟩⟩
  letI : ConnectedSpace P.left := projective_line_connected
  let π : C(ComplexPoint E.variety.over, ComplexPoint P) :=
    (⟨ComplexProjectiveSpace.projectivizationToComplexPoint (n := 1),
      ComplexProjectiveSpace.continuous_projectivizationToComplexPoint⟩ :
      C(_, ComplexPoint P)).comp
        ((seidelProjection k (ComplexPoint Y.over)).comp E.points.symm.toContinuousMap)
  ∃ (φ : C(SeidelVector, (Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ) : Type)))
    (hφ : ∀ (s : ℂˣ) (v : SeidelVector), (φ (s • v)).val = ((s ^ k : ℂˣ) : ℂ) • (φ v).val),
    ∃ c ∈ representedStableMapHomologyClasses E.variety.over ε,
      homologyMap ℤ 2 (TopCat.ofHom π) (IntegralKronecker.homologyComparison _ 2 c) =
        (Classical.choose (integral_complex_fundamental_class 1 P) :
          Homology ℤ (TopCat.of (ComplexPoint P)) 2) ∧
      ∃ hc : homologyMap ℤ 2 (E.toBorel φ hφ) (IntegralKronecker.homologyComparison _ 2 c) ∈
          borelGeneratedCurveSubgroup Y.over,
        (QuotientAddGroup.mk ⟨_, hc⟩ : EquivariantNumericalCurveGroup Y.over) = sec

open scoped Classical in
/-- The `T × ℂˣ`-equivariant genus-zero Gromov–Witten invariant of a Seidel variety in the section
class of an equivariant numerical curve class; it is zero when that class is not effective. -/
@[blueprint "seidel_section_correlator"]
def SeidelVariety.sectionCorrelator [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (sec : EquivariantNumericalCurveGroup Y.over)
    (v : List (torusBorelCohomology Bool (SeidelSpace k (ComplexPoint Y.over)))) :
    MvPolynomial Bool ℂ :=
  letI := E.action
  letI := E.pointsAction
  letI := E.pointsAction_continuousSMul
  ∑ᶠ ε : effectiveNumericalCurveClasses E.variety.structureMap,
    if E.IsSectionClass ε sec then
      torusGromovWitten E.variety E.isLoopTorusAction v.length ε (fun i => E.classes (v.get i))
    else 0

end

end HodgeAtoms
