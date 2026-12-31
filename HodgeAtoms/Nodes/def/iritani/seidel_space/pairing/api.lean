module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing
import all HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing

public noncomputable section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

section

variable (k : ℤ) (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]

/-- The class `seidelGysinZero a` restricts to zero on the fibre over `[0,1]`. -/
theorem seidelGysinZero_restrictInfinity (a : SeidelFibreCohomology 0 Y) :
    seidelRestrictInfinity k Y (seidelGysinZero k Y a) = 0 :=
  ((seidelGysinZero_existsUnique k Y).choose_spec.1 a).2

/-- The class `seidelGysinInfinity a` restricts to zero on the fibre over `[1,0]`. -/
theorem seidelGysinInfinity_restrictZero (a : SeidelFibreCohomology k Y) :
    seidelRestrictZero k Y (seidelGysinInfinity k Y a) = 0 :=
  ((seidelGysinInfinity_existsUnique k Y).choose_spec.1 a).1

/-- The class `seidelGysinZero a` restricts to `z a` on the fibre over `[1,0]`. -/
theorem seidelGysinZero_restrictZero (a : SeidelFibreCohomology 0 Y) :
    seidelRestrictZero k Y (seidelGysinZero k Y a) = seidelFibreLoopParameter 0 Y * a :=
  ((seidelGysinZero_existsUnique k Y).choose_spec.1 a).1

/-- The class `seidelGysinInfinity a` restricts to `-z a` on the fibre over `[0,1]`. -/
theorem seidelGysinInfinity_restrictInfinity (a : SeidelFibreCohomology k Y) :
    seidelRestrictInfinity k Y (seidelGysinInfinity k Y a) =
      -(seidelFibreLoopParameter k Y * a) :=
  ((seidelGysinInfinity_existsUnique k Y).choose_spec.1 a).2

end

section

variable (k : ℤ) (Y : SmoothProjectiveComplexVariety)
  [ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X Y.over]
  [MulAction ℂˣ (ComplexPoint Y.over)]
  [ContinuousSMul ℂˣ (ComplexPoint Y.over)]

/-- The Poincaré pairing of a Seidel fibre applied to two classes is the chosen bilinear form. -/
theorem seidelFibrePairing_apply (action : IsRankOneTorusAction Y)
    (x y : SeidelFibreCohomology k (ComplexPoint Y.over)) :
    letI := seidelFibreModObj k Y
    letI := seidelFibreAction k (ComplexPoint Y.over)
    letI := seidelFibreAction_continuousSMul k (ComplexPoint Y.over)
    seidelFibrePairing k Y action x y =
      (seidelFibrePairing_existsUnique k Y action).choose x y :=
  by rfl

/-- The Seidel fibre pairing satisfies the rank-two equivariant value condition. -/
theorem seidelFibrePairing_isTorusGromovWittenValue (action : IsRankOneTorusAction Y)
    (x y : SeidelFibreCohomology k (ComplexPoint Y.over)) :
    letI := seidelFibreModObj k Y
    letI := seidelFibreAction k (ComplexPoint Y.over)
    letI := seidelFibreAction_continuousSMul k (ComplexPoint Y.over)
    IsTorusGromovWittenValue Y 3 0 ![x, y, 1] (seidelFibrePairing k Y action x y) := by
  rw [seidelFibrePairing_apply]
  exact (seidelFibrePairing_existsUnique k Y action).choose_spec.1 x y

end

end HodgeAtoms
