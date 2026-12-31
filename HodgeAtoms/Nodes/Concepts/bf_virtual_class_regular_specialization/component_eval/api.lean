module

public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_commute.tame_symbol_vanishing
import all HodgeAtoms.Nodes.«def».chow.first_chern_cap_commute.tame_symbol_vanishing

public section
open AlgebraicGeometry CategoryTheory HodgeAtoms.Chow.FirstChernCapCommute

namespace HodgeAtoms.Stack

/-- Evaluate the component field equivalence by the two generic residue maps. -/
theorem regularSpecialization_genericResidueMap {V : Scheme.{0}} (y : V)
    (hx : cycleComponentι V y (genericPoint (cycleComponent V y)) = y)
    [IsIso ((cycleComponent V y).residue (genericPoint (cycleComponent V y)))]
    (u : V.residueField y) :
    cycleComponentFunctionFieldEquiv y u =
      ((V.residueFieldCongr hx).inv ≫
        (cycleComponentι V y).residueFieldMap (genericPoint (cycleComponent V y)) ≫
        inv ((cycleComponent V y).residue (genericPoint (cycleComponent V y)))) u := by
  rfl

end HodgeAtoms.Stack
