module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient
public import HodgeAtoms.Nodes.change.effective_curve_antidiagonal
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.novikovCurveDegree
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence
public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.action.coefficient.basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.child4
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.degree
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_operator.kernel
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.api
import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.convolution
import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.convolution_equiv

public noncomputable section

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

/-- Coefficient formula for the action of the actual rational descendant kernel on
the jointly graded Novikov and bulk completion. Bulk variables multiply on the left. -/
@[blueprint "equivariant_fundamental_solution_operator_spec"]
def EquivariantFundamentalSolutionOperatorSpec (M : C[Y, ω, degree] →ₗ[ℂ] C[Y, ω, degree]) : Prop := by
  classical
  letI := effectiveCurveAntidiagonal Y.structureMap ω
  exact ∀ (f : C[Y, ω, degree]) (q : D[Y]) (mb : BulkMonomial[degree]), coeff[Y, ω, degree] q mb (M f) =
    ∑ e ∈ Finset.antidiagonal q,
      ∑ p ∈ Finset.antidiagonal mb.1,
        ∑ s ∈ mb.2.powerset,
          let oddInput := mb.2 \ s
          let m := bulkIndexExponent (d := degree) (p.1, s)
          oddMonomialSign degree oddInput s •
            equivariantFundamentalSolutionCoefficient Y action degree bulk hbulk e.1 m
              (coeff[Y, ω, degree] e.2 (p.2, oddInput) f)

/-- Unfolding equation for `EquivariantFundamentalSolutionOperatorSpec`. -/
theorem EquivariantFundamentalSolutionOperatorSpec_def
    (M : C[Y, ω, degree] →ₗ[ℂ] C[Y, ω, degree]) :
    EquivariantFundamentalSolutionOperatorSpec Y action ω degree bulk hbulk M ↔
      (letI := effectiveCurveAntidiagonal Y.structureMap ω
       ∀ (f : C[Y, ω, degree]) (q : D[Y]) (mb : BulkMonomial[degree]),
         coeff[Y, ω, degree] q mb (M f) =
           ∑ e ∈ Finset.antidiagonal q,
             ∑ p ∈ Finset.antidiagonal mb.1,
               ∑ s ∈ mb.2.powerset,
                 let oddInput := mb.2 \ s
                 let m := bulkIndexExponent (d := degree) (p.1, s)
                 oddMonomialSign degree oddInput s •
                   equivariantFundamentalSolutionCoefficient Y action degree bulk hbulk e.1 m
                     (coeff[Y, ω, degree] e.2 (p.2, oddInput) f)) := Iff.rfl

/-- The descendant convolution defines an endomorphism of the graded completion.
The virtual dimension gives degree preservation, and each completed coefficient uses
finitely many decompositions of its curve degree and bulk monomial. -/
@[blueprint "equivariant_fundamental_solution_operator_exists_unique"]
theorem equivariantFundamentalSolutionOperator_existsUnique :
    ∃! M : C[Y, ω, degree] →ₗ[ℂ] C[Y, ω, degree],
      EquivariantFundamentalSolutionOperatorSpec Y action ω degree bulk hbulk M := by
  letI := effectiveCurveAntidiagonal Y.structureMap ω
  exact gradedNovikovBulkConvolution_existsUnique ℂ Grading[Y] (novikovCurveDegree Y) Energy[Y, ω]
    degree (effectiveCurveEnergy_nonneg Y ω)
    (fun q mdx => (equivariantFundamentalSolutionCoefficient Y action degree bulk hbulk q
      (bulkIndexExponent mdx)).restrictScalars ℂ) 0
    (equivariantFundamentalSolutionKernel_mem_piece Y action degree bulk hbulk)
    (fun B => (effectiveCurveEnergy_finite Y ω B).subset fun _ h => h.1)

/-- The actual equivariant fundamental solution on the jointly graded rational
Novikov and bulk completion. Its action is the convolution of the virtual
genus-zero descendant coefficients with the input series. -/
@[blueprint "equivariant_fundamental_solution_operator"]
def equivariantFundamentalSolutionOperator : C[Y, ω, degree] →ₗ[ℂ] C[Y, ω, degree] :=
  (equivariantFundamentalSolutionOperator_existsUnique Y action ω degree bulk hbulk).exists.choose

/-- The actual rational fundamental solution acts by its descendant convolution. -/
@[blueprint "equivariant_fundamental_solution_operator_coefficients"]
theorem equivariantFundamentalSolutionOperator_coefficients :
    EquivariantFundamentalSolutionOperatorSpec Y action ω degree bulk hbulk
      (equivariantFundamentalSolutionOperator Y action ω degree bulk hbulk) :=
  (equivariantFundamentalSolutionOperator_existsUnique
    Y action ω degree bulk hbulk).exists.choose_spec

open scoped Classical in
/-- The coefficients of the fundamental solution applied to a series, written out. -/
theorem equivariantFundamentalSolutionOperator_coeff (f : C[Y, ω, degree]) (q : D[Y])
    (mb : BulkMonomial[degree]) :
    letI := effectiveCurveAntidiagonal Y.structureMap ω
    coeff[Y, ω, degree] q mb (equivariantFundamentalSolutionOperator Y action ω degree bulk hbulk f) =
      ∑ e ∈ Finset.antidiagonal q, ∑ p ∈ Finset.antidiagonal mb.1, ∑ s ∈ mb.2.powerset,
        oddMonomialSign degree (mb.2 \ s) s •
          equivariantFundamentalSolutionCoefficient Y action degree bulk hbulk e.1
            (bulkIndexExponent (d := degree) (p.1, s))
            (coeff[Y, ω, degree] e.2 (p.2, mb.2 \ s) f) :=
  equivariantFundamentalSolutionOperator_coefficients Y action ω degree bulk hbulk f q mb

/-- The actual rational fundamental solution is invertible on the jointly graded
completion, by the degree-zero and bulk-zero identity term and the geometric
series for the positive Novikov and bulk terms. -/
@[blueprint "equivariant_fundamental_solution_operator_invertible"]
theorem equivariantFundamentalSolutionOperator_bijective :
    Function.Bijective (equivariantFundamentalSolutionOperator Y action ω degree bulk hbulk) := by
  letI := effectiveCurveAntidiagonal Y.structureMap ω
  refine gradedNovikovBulkConvolution_bijective ℂ Grading[Y] (novikovCurveDegree Y) Energy[Y, ω]
    degree (effectiveCurveEnergy_nonneg Y ω)
    (fun q mdx => (equivariantFundamentalSolutionCoefficient Y action degree bulk hbulk q
      (bulkIndexExponent mdx)).restrictScalars ℂ) (fun q mdx w v hv => ?_)
    (fun B => (effectiveCurveEnergy_finite Y ω B).subset fun _ h => h.1) ?_
    (fun a b c h => add_right_cancel h) (effectiveCurveEnergy_pos Y ω)
    (equivariantFundamentalSolutionOperator Y action ω degree bulk hbulk)
    (equivariantFundamentalSolutionOperator_coefficients Y action ω degree bulk hbulk)
  · have h := equivariantFundamentalSolutionKernel_mem_piece Y action degree bulk hbulk q mdx w v hv
    rwa [add_zero] at h
  · rw [bulkIndexExponent_zero, equivariantFundamentalSolutionCoefficient_zero_zero]
    rfl

/-- The fundamental solution and its two-sided inverse on the jointly graded
rational completion. -/
@[blueprint "equivariant_fundamental_solution_equiv"]
def equivariantFundamentalSolutionEquiv : C[Y, ω, degree] ≃ₗ[ℂ] C[Y, ω, degree] :=
  LinearEquiv.ofBijective (equivariantFundamentalSolutionOperator Y action ω degree bulk hbulk)
    (equivariantFundamentalSolutionOperator_bijective Y action ω degree bulk hbulk)

/-- The forward map of the fundamental-solution equivalence is the descendant
convolution operator. -/
@[blueprint "equivariant_fundamental_solution_equiv_apply"]
theorem equivariantFundamentalSolutionEquiv_apply (f : C[Y, ω, degree]) :
    equivariantFundamentalSolutionEquiv Y action ω degree bulk hbulk f =
      equivariantFundamentalSolutionOperator Y action ω degree bulk hbulk f := by
  rfl

end HodgeAtoms
