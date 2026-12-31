module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.potential_graph
public import Mathlib.Algebra.Order.Antidiag.Prod
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import TauCeti.Algebra.Category.ModuleCat.Algebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations.homogeneous_module_completion.api.functoriality_public.limitProj

@[expose] public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.FormalLoop

open NativeFilteredGradedModuleCompletion

section Positive

variable {C : Type} [AddCommGroup C] [Module ℂ C]
  (G : ℤ → Submodule ℂ C) (F : ℕ → Submodule ℂ C) (hF : Antitone F)
  {M : Type} [AddCommMonoid M] (degM : M →+ ℤ) (energy : M →+ ℝ) (level : ℤ → ℕ)
  (hlevel : ∀ k : ℕ, level k = 0) {A : Type} [AddCommGroup A] [Module ℂ A]

/-- Apply a linear map to the coefficients of `z^k`, `k ≥ 0`, of a Laurent polynomial. -/
def nonnegativeModes (f : C →ₗ[ℂ] A) : (ℤ →₀ C) →ₗ[ℂ] (ℕ →₀ A) :=
  (Finsupp.mapRange.linearMap f) ∘ₗ
    Finsupp.lcomapDomain (fun k : ℕ => (k : ℤ)) Nat.cast_injective

/-- The value of the nonnegative modes. -/
theorem nonnegativeModes_apply (f : C →ₗ[ℂ] A) (x : ℤ →₀ C) (k : ℕ) :
    nonnegativeModes f x k = f (x k) := rfl

/-- Apply a linear map that vanishes on a step of the coefficient filtration to the coefficients of
`Q^m z^k`, `k ≥ 0`, of an element of the formal loop module whose nonnegative powers of `z` have
level zero. Only finitely many of these coefficients have nonzero value. They are read off at
the truncation `max 1 (max (⌊energy m⌋₊ + 1) N₀)`, which is at least `1` even when
`energy m` is negative and `N₀ = 0`, so the strict level inequality `0 < N` holds. -/
@[blueprint "formal_loop_nonnegative_modes"]
def loopNonnegativeModes (f : C →ₗ[ℂ] A) (N₀ : ℕ) (hf : ∀ n, N₀ ≤ n → ∀ x ∈ F n, f x = 0)
    (m : M) : formalLoopModule G F hF degM energy (fun k : ℤ => 2 * k) level →ₗ[ℂ] (ℕ →₀ A) :=
  let N := max 1 (max (⌊energy m⌋₊ + 1) N₀)
  (DirectSum.toModule ℂ ℤ _ fun w =>
    (Submodule.liftQ _
      ((nonnegativeModes f ∘ₗ
        (Finsupp.lapply m : LoopPolynomials C M ℤ →ₗ[ℂ] (ℤ →₀ C))) ∘ₗ
        (loopDegreePiece G degM (fun k : ℤ => 2 * k) w).subtype)
      (by
        intro x hx
        refine LinearMap.mem_ker.2 (Finsupp.ext fun k => ?_)
        refine hf N ((le_max_right _ _).trans (le_max_right _ _)) _ (hx m k ?_ ?_)
        · refine (Nat.lt_floor_add_one (energy m)).trans_le ?_
          exact_mod_cast (le_max_left (⌊energy m⌋₊ + 1) _).trans (le_max_right _ _)
        · rw [hlevel]
          exact (Nat.succ_pos _).trans_le
            ((le_max_left _ _).trans (le_max_right _ _)))) ∘ₗ
    limitProj (loopDegreePiece G degM fun k : ℤ => 2 * k) (loopFiltration F energy level)
      (loopFiltration_antitone F hF energy level) w N) ∘ₗ
  (equiv (loopDegreePiece G degM fun k : ℤ => 2 * k) (loopFiltration F energy level)
    (loopFiltration_antitone F hF energy level)).toLinearMap

end Positive

variable {V U : ℕ → Type} [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
  [∀ j, AddCommGroup (U j)] [∀ j, Module ℂ (U j)]
  (B : (⨁ j, V j) →ₗ[ℂ] (⨁ j, V j) →ₗ[ℂ] (⨁ j, U j)) (c : ℤ)
  (hB : EquivariantLoop.BilinearShiftsDegree B c)
  (co : DescendantCoordinates V)
  {M : Type} [AddCommMonoid M] (degM : M →+ ℤ) (energy : M →+ ℝ) (level : ℤ → ℕ)
  (hlevel : ∀ k : ℕ, level k = 0)

/-- The coordinates at `Q^m t^μ` of the nonnegative part of a loop: the coefficients of the basis
insertions `φ_b z^(k_b)`, read with the monomial `t^μ` on the right. -/
def displacementCoordinates (m : M) (μ : BulkIndex co.weight) :
    descendantLoopModule co degM energy level →ₗ[ℂ] ({a : ℕ // 0 < a} →₀ ℂ) :=
  co.basis.repr.toLinearMap ∘ₗ
    loopNonnegativeModes _ _ _ degM energy level hlevel
      (monomialCoefficient co.weight (⨁ j, V j) μ)
      (bulkLevel μ) (monomialCoefficient_eq_zero V co.weight μ) m

/-- The label of the quotient monomial `t^μ / t^ν`. -/
def quotientIndex {d : {a : ℕ // 0 < a} → ℕ} (μ ν : BulkIndex d) : BulkIndex d :=
  (μ.1 - ν.1, μ.2.filter fun a => a ∉ ν.2)

/-- The coefficient of `Q^m t^μ` of the derivative of `∂F/∂t_a` in the direction of the nonnegative
part of a loop `y`, read with its coefficient on the left and the monomial on the right. Writing
the direction as `Σ_b v_b φ_b z^(k_b)` with coefficients on the left and the complete ordered
product in the order `v_b`, `t^ν`, `t^ρ`, then the Hessian coefficient on the right, the signs are
the product sign of `t^ν t^ρ`, `(-1)^((|a| + |b|) |ν|)` from moving `t^ν` past the insertion and
the derivative, and the crossing sign `(-1)^(j |μ|)` on the `U_j` component of the Hessian
coefficient from moving that coefficient past the resulting monomial `t^ν t^ρ`. -/
@[blueprint "potential_hessian_covector"]
def hessianCovector [Finset.HasAntidiagonal M] (F : M → ({a : ℕ // 0 < a} →₀ ℕ) → ⨁ j, U j)
    (a : {a : ℕ // 0 < a}) (m : M) (μ : BulkIndex co.weight) :
    descendantLoopModule co degM energy level →ₗ[ℂ] ⨁ j, U j :=
  ∑ p ∈ Finset.antidiagonal m, ∑ e ∈ Finset.Iic μ.1, ∑ o ∈ μ.2.powerset,
    ((bulkBasis co.weight).repr (bulkBasis co.weight (e, o) *
        bulkBasis co.weight (quotientIndex μ (e, o))) μ) •
      (Finsupp.lsum ℂ fun b => LinearMap.toSpanSingleton ℂ (⨁ j, U j)
        ((-1 : ℂ) ^ ((co.deg a + co.deg b) * o.card) •
          (DirectSum.toModule ℂ ℕ (⨁ j, U j)
            (fun j => ((-1 : ℂ) ^ (μ.2.card * j)) • DirectSum.lof ℂ ℕ U j))
            (coordinateLeftDerivative (fun i => (co.deg i : ℤ)) a
              (coordinateLeftDerivative (fun i => (co.deg i : ℤ)) b (F p.2))
              (monomialExponents (quotientIndex μ (e, o)))))) ∘ₗ
        displacementCoordinates co degM energy level hlevel p.1 (e, o)

/-- The tangent space of the graph of the differential of a formal potential at its universal point:
the loops `y` whose residue pairing with each insertion `φ_a z^(k_a)` is the derivative of
`∂F/∂t_a` in the direction of the nonnegative part of `y`. -/
@[blueprint "potential_graph_tangent_space"]
def potentialGraphTangent [Finset.HasAntidiagonal M]
    (F : M → ({a : ℕ // 0 < a} →₀ ℕ) → ⨁ j, U j) :
    Submodule ℂ (descendantLoopModule co degM energy level) :=
  ⨅ (a : {a : ℕ // 0 < a}) (m : M) (μ : BulkIndex co.weight),
    LinearMap.ker (scalarCoefficient (U := U) co degM energy m μ ∘ₗ
        residueAgainst B c hB co degM energy level a -
      hessianCovector co degM energy level hlevel F a m μ)

/-- A cone in the loop space over the descendant coordinate ring, with a space of tangent vectors at
each of its points. -/
structure ConeWithTangents where
  /-- The points of the cone. -/
  cone : Set (descendantLoopModule co degM energy level)
  /-- The tangent space at a point of the cone. -/
  tangentSpace : cone → Submodule ℂ (descendantLoopModule co degM energy level)

/-- The graph of the differential of a formal potential in the dilaton-shifted descendant
coordinates together with its tangent spaces. -/
@[blueprint "potential_graph_with_tangents"]
def potentialGraphWithTangents [Finset.HasAntidiagonal M] (one : V 0)
    (F : M → ({a : ℕ // 0 < a} →₀ ℕ) → ⨁ j, U j) : ConeWithTangents co degM energy level where
  cone := potentialGraph B c hB co degM energy level one F
  tangentSpace _ := potentialGraphTangent B c hB co degM energy level hlevel F

end HodgeAtoms.FormalLoop
