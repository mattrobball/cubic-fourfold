module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing
import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing.seidelFibrePairing_perfect

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- The Seidel fibre pairing is separating: a class whose pairing with every class vanishes is
zero. -/
theorem seidelFibrePairing_separating (k : ℤ) (Y : SmoothProjectiveComplexVariety)
    [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (action : IsRankOneTorusAction Y)
    (u : SeidelFibreCohomology k (ComplexPoint Y.over))
    (hu : ∀ aInf, seidelFibrePairing k Y action u aInf = 0) : u = 0 := by
  letI := seidelFibreParamModule k (ComplexPoint Y.over)
  have hbij := seidelFibrePairing_perfect k Y action
  apply hbij.1
  apply LinearMap.ext
  intro aInf
  change seidelFibrePairing k Y action u aInf =
    seidelFibrePairing k Y action 0 aInf
  rw [hu aInf]
  simp

end HodgeAtoms
