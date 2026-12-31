module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».borel_poincare_pairing
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.equivariant_quantum_cohomology_public.equivariantTarget_borelStage
public import Mathlib.Algebra.Category.ModuleCat.Simple
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Condensed.Discrete.Characterization
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped MonObj

namespace HodgeAtoms

set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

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


/-- The equivariant Poincaré pairing `p_*^T(a ∪ b)` of `Y`, with values in `H_T^*(pt)`. -/
@[blueprint "equivariant_target_poincare_pairing"]
def equivariantTargetPoincarePairing :
    BorelCohomologyRing (ComplexPoint Y.over) ℂ →ₗ[ℂ]
      BorelCohomologyRing (ComplexPoint Y.over) ℂ →ₗ[ℂ] BorelCohomologyRing PUnit.{1} ℂ :=
  letI : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom := inferInstance
  EquivariantLoop.borelPoincarePairing (TopologicalSpace.dim Y.over.left)
    (equivariantTarget_borelStage Y action)





end

end HodgeAtoms
