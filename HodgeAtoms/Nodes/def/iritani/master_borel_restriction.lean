module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Action.Concrete
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- The trivial `ℂˣ`-action is continuous on any topological space `F`. -/
theorem trivialTorusAction_continuousSMul (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    ContinuousSMul ℂˣ F :=
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  ⟨continuous_snd⟩



end HodgeAtoms
