module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_data
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_basis_one
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_fs_inputs_exist

public noncomputable section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical DirectSum

namespace HodgeAtoms

/-- For any smooth projective complex variety, the fundamental solution on a homogeneous basis
containing the unit satisfies the solution data conditions for the family twist whenever the
exponent monomials, character, weight and rank meet the stated hypotheses. -/
theorem exists_solutionData_of_homogeneous
    (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.structureMap]
    [IsProper (Y.over.left ↘ Spec (.of Complex))]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
      (Y.over.left ↘ Spec (.of Complex))]
    {L J : Type} [AddCommGroup L] [LinearOrder J] (theta : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (A : AddSubmonoid (L × (J →₀ ℕ)))
    (hA : ∀ x ∈ A, {fs : List (L × (J →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (wt rk : L × (J →₀ ℕ) →+ ℤ)
    (hrk : ∀ g ∈ A, g ≠ 0 → 0 < rk g)
    (hexp0 : exponent 0 = 0) (hchar0 : character 0 = 1)
    (hexpMem : ∀ d, (exponent d, 0) ∈ A)
    (hexpne : ∀ d, d ≠ 0 → exponent d ≠ 0)
    (hexpFibFinite : ∀ x : L, {d | exponent d = x}.Finite)
    (hwt : ∀ d, wt (exponent d, 0) = 2 * numericalTangentFirstChernDegree
      (k := Complex) (X := Y.over.left) (TopologicalSpace.dim Y.over.left) d) :
    let H := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
    let Hc := integerDegreePart ℂ
      (fun k : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k))
    ∃ (N : ℕ) (b : Module.Basis (Fin N) ℂ H) (deg : Fin N → ℕ)
      (B : H ≃ₗ[ℂ] Module.Dual ℂ H)
      (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ → List H →
        Module.Dual ℂ H),
      OrdinaryFundamentalSolutionInputs Y B cor ∧
      ∃ (u : Fin N), b u = 1 ∧ deg u = 0 ∧
        (∀ t, ∃ c : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (deg t)),
          b t = DirectSum.of
            (fun n : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)) (deg t) c) ∧
        SolutionData (familyTwist theta A hA) Hc wt rk
          (novikovSeries theta A hA exponent character)
          (basisSolution Y B cor b deg) b (fun i => (deg i : ℤ))
          (fun d => 2 * numericalTangentFirstChernDegree
            (k := Complex) (X := Y.over.left) (TopologicalSpace.dim Y.over.left) d) := by
  obtain ⟨B, cor, hIn⟩ := ordinaryFSInputsExist Y
  obtain ⟨N, b, deg, u, hbu, hdu, hb⟩ := exists_homogeneousBasis_with_one Y
  refine ⟨N, b, deg, B, cor, hIn, u, hbu, hdu, hb, ?_⟩
  exact solutionData_basisSolution Y b deg hb B cor hIn theta exponent character A hA
    u hbu hdu wt rk hrk hexp0 hchar0 hexpMem hexpne hexpFibFinite hwt

end HodgeAtoms

