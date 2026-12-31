module

public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_operator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra_public.monomialBidegree
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.degree
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_operator.kernel
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.api
import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.convolution_degree

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped BigOperators MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

local notation "F[" Y "]" => ComplexPoint (SmoothProjectiveComplexVariety.over Y)
local notation "D[" Y "]" => effectiveNumericalCurveClasses (SmoothProjectiveComplexVariety.structureMap Y)
local notation "L[" Y "]" => LocalizedBorelLoopCohomology F[Y] ℂ
local notation "Index" => {a : ℕ // 0 < a}
local notation "Energy[" Y ", " ω "]" =>
  (ampleCurveEnergy (SmoothProjectiveComplexVariety.structureMap Y) ω).comp
    (D[Y]).subtype
local notation "Grading[" Y "]" =>
  (⟨localizedBorelLoopDegree F[Y] ℂ, localizedBorelLoopDegree_isInternal F[Y] ℂ⟩ :
    TauCeti.InternalGrading ℂ L[Y] ℤ)
local notation "C[" Y ", " ω ", " degree "]" =>
  gradedNovikovBulkCompletion ℂ L[Y] Grading[Y] D[Y] (novikovCurveDegree Y) Energy[Y, ω] degree
local notation "BulkMonomial[" degree "]" =>
  (({a : Index // Even (degree a)} →₀ ℕ) × Finset {a : Index // Odd (degree a)})
local notation "coeff[" Y ", " ω ", " degree "]" =>
  gradedNovikovBulkCoeff ℂ L[Y] Grading[Y] D[Y] (novikovCurveDegree Y) Energy[Y, ω] degree

variable (Y : SmoothProjectiveComplexVariety)
  [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
  (action : letI : MulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ (T).X) (ComplexPoint Y.over) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))))
    ∀ (g : 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ (T).X) (x : ComplexPoint Y.over),
      (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
        (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) • x = g • x)
  (ω : AmpleRealDivisorClass Y.scheme)
  (degree : Index → ℕ) (bulk : Index → BorelCohomologyRing (ComplexPoint Y.over) ℂ)
  (hbulk : ∀ a q, q ≠ degree a → (bulk a) q = 0)

include action hbulk in
/-- The fundamental solution keeps the weight of a homogeneous series. -/
theorem equivariantFundamentalSolutionEquiv_mem_degree (w : ℤ) (f : C[Y, ω, degree])
    (hf : ∀ q mdx, coeff[Y, ω, degree] q mdx f ∈ localizedBorelLoopDegree F[Y] ℂ
      (w - novikovCurveDegree Y q - (CountableSuperPolynomialAlgebra.monomialBidegree degree mdx).1))
    (q : D[Y]) (mdx : BulkMonomial[degree]) :
    coeff[Y, ω, degree] q mdx (equivariantFundamentalSolutionEquiv Y action ω degree bulk hbulk f) ∈
      localizedBorelLoopDegree F[Y] ℂ
        (w - novikovCurveDegree Y q - (CountableSuperPolynomialAlgebra.monomialBidegree degree mdx).1) := by
  letI := effectiveCurveAntidiagonal Y.structureMap ω
  have h := gradedNovikovBulkConvolution_mem_degree ℂ Grading[Y] (novikovCurveDegree Y) Energy[Y, ω]
    degree (fun q mdx => (equivariantFundamentalSolutionCoefficient Y action degree bulk hbulk q
      (bulkIndexExponent mdx)).restrictScalars ℂ)
    (equivariantFundamentalSolutionOperator Y action ω degree bulk hbulk)
    (equivariantFundamentalSolutionOperator_coeff Y action ω degree bulk hbulk) 0
    (equivariantFundamentalSolutionKernel_mem_piece Y action degree bulk hbulk) w f hf q mdx
  rw [add_zero] at h
  rw [equivariantFundamentalSolutionEquiv_apply]
  exact h

include action hbulk in
/-- The inverse of the fundamental solution keeps the weight of a homogeneous series. -/
theorem equivariantFundamentalSolutionEquiv_symm_mem_degree (w : ℤ) (f : C[Y, ω, degree])
    (hf : ∀ q mdx, coeff[Y, ω, degree] q mdx f ∈ localizedBorelLoopDegree F[Y] ℂ
      (w - novikovCurveDegree Y q - (CountableSuperPolynomialAlgebra.monomialBidegree degree mdx).1))
    (q : D[Y]) (mdx : BulkMonomial[degree]) :
    coeff[Y, ω, degree] q mdx
        ((equivariantFundamentalSolutionEquiv Y action ω degree bulk hbulk).symm f) ∈
      localizedBorelLoopDegree F[Y] ℂ
        (w - novikovCurveDegree Y q - (CountableSuperPolynomialAlgebra.monomialBidegree degree mdx).1) := by
  letI := effectiveCurveAntidiagonal Y.structureMap ω
  have hsymm : equivariantFundamentalSolutionOperator Y action ω degree bulk hbulk
      ((equivariantFundamentalSolutionEquiv Y action ω degree bulk hbulk).symm f) = f :=
    (equivariantFundamentalSolutionEquiv_apply Y action ω degree bulk hbulk _).symm.trans
      ((equivariantFundamentalSolutionEquiv Y action ω degree bulk hbulk).apply_symm_apply f)
  refine gradedNovikovBulkConvolution_mem_degree_of_mem ℂ Grading[Y] (novikovCurveDegree Y)
    Energy[Y, ω] degree (fun q mdx => (equivariantFundamentalSolutionCoefficient Y action degree bulk
      hbulk q (bulkIndexExponent mdx)).restrictScalars ℂ)
    (equivariantFundamentalSolutionOperator Y action ω degree bulk hbulk)
    (equivariantFundamentalSolutionOperator_coeff Y action ω degree bulk hbulk)
    (effectiveCurveEnergy_nonneg Y ω) (fun q mdx w v hv => ?_) ?_
    (fun a b c h => add_right_cancel h) (effectiveCurveEnergy_pos Y ω) w _ ?_ q mdx
  · have h := equivariantFundamentalSolutionKernel_mem_piece Y action degree bulk hbulk q mdx w v hv
    rwa [add_zero] at h
  · rw [bulkIndexExponent_zero, equivariantFundamentalSolutionCoefficient_zero_zero]
    rfl
  · rw [hsymm]
    exact hf

end HodgeAtoms
