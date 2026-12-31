module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.LinearMap
public import Mathlib.Data.Complex.Basic

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open _root_.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)

/-- `(t,b) ↦ t b^a`, with `true` denoting `t` and `false` denoting `b`. -/
@[blueprint "seidel_end_character"]
def seidelEndCharacter (a : ℤ) :
    TauCeti.SplitTorus.groupScheme ℂ (ULift Bool) ⟶
      TauCeti.SplitTorus.groupScheme ℂ (Fin 1) :=
  TauCeti.SplitTorus.ofLinearMap ℂ
    { toFun := fun (v : Fin 1 → ℤ) (j : ULift Bool) => (if j.down then 1 else a) * v 0
      map_add' := by intro v w; ext j; simp [mul_add]
      map_smul' := by intro c v; ext j; simp [mul_left_comm] }

end HodgeAtoms
