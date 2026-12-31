module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass
import all HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open AlgebraicTopology.Singular
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj AlgebraicGeometry

namespace HodgeAtoms

attribute [local instance high] SubMulAction.mulAction

local notation "S" => Spec (CommRingCat.of ℂ)

/-- A numerical class of a Seidel variety is a section class of `sec` if and only if it contains a
stable map whose class projects to the fundamental class of the projective line and is carried to
`sec`. -/
@[blueprint "HodgeAtoms.SeidelVariety.isSectionClass_iff"]
theorem SeidelVariety.isSectionClass_iff {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (E : SeidelVariety k Y) (ε : effectiveNumericalCurveClasses E.variety.structureMap)
    (sec : EquivariantNumericalCurveGroup Y.over) :
    E.IsSectionClass ε sec ↔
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
          (QuotientAddGroup.mk ⟨_, hc⟩ : EquivariantNumericalCurveGroup Y.over) = sec := by
  exact Iff.rfl

end HodgeAtoms
