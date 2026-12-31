module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.is_virtual_fundamental_class
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.connection_coefficients
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.equivariantBulkClass
import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.equivariantBulkOdd
import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.equivariantBulkDegree
public import HodgeAtoms.Nodes.change.effective_curve_antidiagonal
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization
public import Mathlib.Algebra.Order.Star.Rat
public import Mathlib.Data.Rat.Denumerable
public import Mathlib.Topology.Algebra.Algebra.Rat
public import Mathlib.Topology.Instances.RatLemmas

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped MonObj

namespace HodgeAtoms

set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Idx" => {a : ℕ // 0 < a}

section

variable (Y : SmoothProjectiveComplexVariety) [MulAction ℂˣ (ComplexPoint Y.over)]
  [ContinuousSMul ℂˣ (ComplexPoint Y.over)] (ω : AmpleRealDivisorClass Y.scheme) {L : ℕ}
  (degree : Fin (L + 1) → ℕ)





end

section

variable (Y : SmoothProjectiveComplexVariety) [MulAction ℂˣ (ComplexPoint Y.over)]
  [ContinuousSMul ℂˣ (ComplexPoint Y.over)]





end

section

variable (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (action : letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      ∀ (g : 𝟙_ (Over S) ⟶ (T).X) (x : ComplexPoint Y.over),
        (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
          (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) • x = g • x)
    (ω : AmpleRealDivisorClass Y.scheme) {L : ℕ} (degree : Fin (L + 1) → ℕ)
    (φ : Fin (L + 1) → BorelCohomologyRing (ComplexPoint Y.over) ℂ)




open scoped Classical in
/-- The coefficient of `Q^d θ^m` at the effective numerical curve class `d` in the bulk quantum
product of two coefficient families indexed by effective numerical curve classes: the class `z`
such that, for every `c`, the perfect bilinear form `B z c = pairing z c` (from the linear
isomorphism `pairing` onto the dual) equals the bulk coefficients of the correlator family
`correlator` at the third numerical part, extended by Koszul signs over the Novikov and
bulk variables. -/
def equivariantQuantumProductFormula
    (_basis : letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ) :=
        Module.compHom _ (Polynomial.aeval (R := ℂ)
          (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
      ∃ b : Module.Basis (Fin (L + 1)) (Polynomial ℂ)
        (BorelCohomologyRing (ComplexPoint Y.over) ℂ), ⇑b = φ)
    (_homogeneous : ∀ j k, k ≠ degree j → φ j k = 0)
    (pairing : letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ) :=
        Module.compHom _ (Polynomial.aeval (R := ℂ)
          (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
      BorelCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[Polynomial ℂ]
        Module.Dual (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ))
    (correlator : letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ) :=
        Module.compHom _ (Polynomial.aeval (R := ℂ)
          (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
      ↥(effectiveNumericalCurveClasses Y.structureMap) → ℕ →
        List (BorelCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ))
    (x y : ↥(effectiveNumericalCurveClasses Y.structureMap) → (Idx →₀ ℕ) →
      BorelCohomologyRing (ComplexPoint Y.over) ℂ)
    (d : ↥(effectiveNumericalCurveClasses Y.structureMap)) (m : Idx →₀ ℕ) :
    BorelCohomologyRing (ComplexPoint Y.over) ℂ :=
  letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  letI : Finset.HasAntidiagonal ↥(effectiveNumericalCurveClasses Y.structureMap) :=
    effectiveCurveAntidiagonal Y.structureMap ω
  letI : Finset.HasAntidiagonal (Idx →₀ ℕ) := inferInstance
  let odd := equivariantBulkOdd degree
  let bulk := equivariantBulkClass Y φ
  if TauCeti.OddSquarefree (EquivariantConnection.parity odd) m then
    ∑ e ∈ Finset.HasAntidiagonal.antidiagonal d,
      ∑ f ∈ Finset.HasAntidiagonal.antidiagonal e.2,
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
      ∑ s ∈ Finset.HasAntidiagonal.antidiagonal p.2, ∑ k ∈ (x e.1 p.1).support,
        (EquivariantConnection.mergeSign odd p.1 p.2 * EquivariantConnection.mergeSign odd s.1 s.2 *
            (-1 : ℤ) ^ (if Odd k then TauCeti.oddDegree (EquivariantConnection.parity odd) s.1 else 0)) •
          EquivariantConnection.productCoefficient pairing (equivariantBulkDegree degree)
            (fun t => bulk t (equivariantBulkDegree degree t))
            correlator
            k (x e.1 p.1 k) (y f.1 s.1) f.2 s.2
  else 0



end

end HodgeAtoms
