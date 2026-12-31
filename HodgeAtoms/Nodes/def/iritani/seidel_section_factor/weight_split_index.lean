module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor.bicharacter_euler
public import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor.line_cohomology
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Algebra.Group.Units.Basic

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped BigOperators

namespace HodgeAtoms

/-- The inverse Euler class of the moving index of ⊕α Vα ⊗ O(-α). The exponents are the
multiplicities in actual sheaf cohomology of the linearized twisting sheaf, with H¹ in the
numerator and H⁰ in the denominator. No fixed-component computation is used. -/
@[blueprint "seidel_weight_split_inverse_euler_index"]
def seidelWeightSplitInverseEulerIndex (F : SmoothProjectiveComplexVariety)
    (V : ℤ → FiniteLocallyFreeSheaf F.scheme) :
    letI : MulAction ℂˣ (ComplexPoint F.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint F.over)
    (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint F.over) ℂ))ˣ := by
  letI : MulAction ℂˣ (ComplexPoint F.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint F.over)
  letI : CommRing (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint F.over) ℂ)) :=
    inferInstance
  letI : CommGroup (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint F.over) ℂ))ˣ :=
    inferInstance
  classical
  exact ∏ᶠ χ : ℤ × ℤ,
    if hχ : χ.1 ≠ 0 ∨ χ.2 ≠ 0 then
      let e := seidelBundleEulerUnit F (V χ.1) χ.1 χ.2 hχ
      e ^ Module.finrank ℂ (seidelLineCohomologyWeightSpace χ.1 χ.2 true) *
        (e⁻¹) ^ Module.finrank ℂ (seidelLineCohomologyWeightSpace χ.1 χ.2 false)
    else 1

end HodgeAtoms
