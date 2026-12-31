module

public import HodgeAtoms.Nodes.«def».iritani.effective_curve_energy
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient
public import HodgeAtoms.Nodes.«def».iritani.localized_borel_loop_degree
public import HodgeAtoms.Nodes.change.effective_curve_antidiagonal
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.novikovCurveDegree
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra_public.monomialBidegree
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.degree
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.api

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped BigOperators MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Index" => {a : ℕ // 0 < a}
local notation "BulkIndex[" d "]" => (({a : Index // Even (d a)} →₀ ℕ) ×
  Finset {a : Index // Odd (d a)})

variable (Y : SmoothProjectiveComplexVariety) (ω : AmpleRealDivisorClass Y.scheme)

variable [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
  [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
  (action : letI : MulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ (T).X) (ComplexPoint Y.over) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))))
    ∀ (g : 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ (T).X) (x : ComplexPoint Y.over),
      (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
        (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) • x = g • x)
  (degree : Index → ℕ) (bulk : Index → BorelCohomologyRing (ComplexPoint Y.over) ℂ)
  (hbulk : ∀ a q, q ≠ degree a → (bulk a) q = 0)

/-- The kernel of the fundamental solution is homogeneous of degree zero, with the degree of a
bulk monomial its first bidegree. -/
theorem equivariantFundamentalSolutionKernel_mem_piece
    (q : effectiveNumericalCurveClasses Y.structureMap) (mdx : BulkIndex[degree]) (w : ℤ)
    (v : LocalizedBorelLoopCohomology (ComplexPoint Y.over) ℂ)
    (hv : v ∈ localizedBorelLoopDegree (ComplexPoint Y.over) ℂ w) :
    equivariantFundamentalSolutionCoefficient Y action degree bulk hbulk q (bulkIndexExponent mdx) v ∈
      localizedBorelLoopDegree (ComplexPoint Y.over) ℂ (w + 0 - novikovCurveDegree Y q -
        (CountableSuperPolynomialAlgebra.monomialBidegree degree mdx).1) := by
  have h := equivariantFundamentalSolutionCoefficient_mem_degree Y action degree bulk hbulk q
    (bulkIndexExponent mdx) w v hv
  rw [bulkIndexExponent_sum_degree] at h
  have e : w + 0 - novikovCurveDegree Y q -
      (CountableSuperPolynomialAlgebra.monomialBidegree degree mdx).1 =
      w + (-novikovCurveDegree Y q -
        (CountableSuperPolynomialAlgebra.monomialBidegree degree mdx).1) := by ring
  rw [e]
  exact h

end HodgeAtoms
