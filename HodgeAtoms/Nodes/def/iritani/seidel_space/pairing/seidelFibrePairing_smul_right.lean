module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.torusBorelParameterHom
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.value
import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing.perfect
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.value.api

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- The Seidel fibre pairing is linear in its second argument over the two equivariant
parameters. -/
theorem seidelFibrePairing_smul_right (k : ℤ) (Y : SmoothProjectiveComplexVariety)
    [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (action : IsRankOneTorusAction Y) (f : MvPolynomial Bool ℂ)
    (x y : SeidelFibreCohomology k (ComplexPoint Y.over)) :
    letI := seidelFibreAction k (ComplexPoint Y.over)
    letI := seidelFibreAction_continuousSMul k (ComplexPoint Y.over)
    seidelFibrePairing k Y action x
        ((torusBorelParameterHom Bool (ComplexPoint Y.over) f).val * y) =
      f * seidelFibrePairing k Y action x y := by
  letI := seidelFibreModObj k Y
  letI := seidelFibreAction k (ComplexPoint Y.over)
  letI := seidelFibreAction_continuousSMul k (ComplexPoint Y.over)
  let hLoop : IsLoopTorusAction Y := seidelFibre_isLoopTorusAction_public k Y action
  have hp : ∀ (x y : SeidelFibreCohomology k (ComplexPoint Y.over)),
      IsTorusGromovWittenValue Y 3 0 ![x, y, 1] (seidelFibrePairing k Y action x y) :=
    fun x y => seidelFibrePairing_isTorusGromovWittenValue k Y action x y
  have e : ∀ (x y : SeidelFibreCohomology k (ComplexPoint Y.over)),
      seidelFibrePairing k Y action x y =
        torusGromovWitten Y hLoop 3 0 ![x, y, 1] := by
    intro x y
    exact (torusGromovWitten_eq_of_value Y hLoop 3 0 ![x, y, 1]
      (seidelFibrePairing k Y action x y) (hp x y)).symm
  change seidelFibrePairing k Y action x
      ((torusBorelParameterHom Bool (ComplexPoint Y.over) f).val * y) =
    f * seidelFibrePairing k Y action x y
  rw [e x ((torusBorelParameterHom Bool (ComplexPoint Y.over) f).val * y), e x y]
  have hsm := torusGromovWitten_smul Y hLoop 3 0 ![x, y, 1] 1 f
  have hupd : Function.update (![x, y, 1] : Fin 3 → SeidelFibreCohomology k (ComplexPoint Y.over))
      (1 : Fin 3)
      ((torusBorelParameterHom Bool (ComplexPoint Y.over) f).val * ![x, y, 1] 1) =
      (![x, (torusBorelParameterHom Bool (ComplexPoint Y.over) f).val * y, 1] :
        Fin 3 → SeidelFibreCohomology k (ComplexPoint Y.over)) := by
    funext i
    fin_cases i <;> simp
  rw [hupd] at hsm
  exact hsm

end HodgeAtoms
