module

public import HodgeAtoms.Nodes.«def».iritani.master_section_and_maximal_component
import all HodgeAtoms.Nodes.«def».iritani.master_section_and_maximal_component

public section

universe u

namespace HodgeAtoms

/-- The master section class of the infinity fixed component `X` at cocharacter `t`. -/
theorem masterSectionClass_X {N1 : Type u} [Zero N1] (t : ℤ) :
    masterSectionClass (N1 := N1) .X t = MasterCurveCoordinate.mk 0 (-t) 0 t := by
  rfl

/-- The master section class of the center fixed component `Z` at cocharacter `t`. -/
theorem masterSectionClass_Z {N1 : Type u} [Zero N1] (t : ℤ) :
    masterSectionClass (N1 := N1) .Z t = MasterCurveCoordinate.mk 0 0 (-t) t := by
  rfl

/-- The master section class of the strict-transform fixed component `Xt` at cocharacter `t`. -/
theorem masterSectionClass_Xt {N1 : Type u} [Zero N1] (t : ℤ) :
    masterSectionClass (N1 := N1) .Xt t = MasterCurveCoordinate.mk 0 0 0 t := by
  rfl

end HodgeAtoms
