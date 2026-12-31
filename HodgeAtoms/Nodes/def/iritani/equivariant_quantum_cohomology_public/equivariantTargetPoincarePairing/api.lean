module

public import HodgeAtoms.Nodes.«def».iritani.equivariant_quantum_cohomology_public.equivariantTargetPoincarePairing
import all HodgeAtoms.Nodes.«def».iritani.equivariant_quantum_cohomology_public.equivariantTargetPoincarePairing

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- The target pairing is integration on the Borel stages in the dimension of the variety. -/
theorem equivariantTargetPoincarePairing_eq_borel
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (action : letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      ∀ (g : 𝟙_ (Over S) ⟶ (T).X) (x : ComplexPoint Y.over),
        (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
          (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) • x = g • x) :
    letI : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom := inferInstance
    equivariantTargetPoincarePairing Y action =
      EquivariantLoop.borelPoincarePairing (TopologicalSpace.dim Y.over.left)
        (equivariantTarget_borelStage Y action) := by
  rfl

end HodgeAtoms
