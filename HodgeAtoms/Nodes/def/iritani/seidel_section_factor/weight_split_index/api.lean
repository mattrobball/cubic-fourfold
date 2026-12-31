module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor.weight_split_index
import all HodgeAtoms.Nodes.«def».iritani.seidel_section_factor.weight_split_index

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj BigOperators

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

theorem seidelWeightSplitInverseEulerIndex_def (F : SmoothProjectiveComplexVariety)
    (V : ℤ → FiniteLocallyFreeSheaf F.scheme) :
    seidelWeightSplitInverseEulerIndex F V = (by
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
        else 1) := by
  rfl

end HodgeAtoms
