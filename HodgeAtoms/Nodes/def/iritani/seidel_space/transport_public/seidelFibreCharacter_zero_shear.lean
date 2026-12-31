module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTorusShear

@[expose] public noncomputable section

namespace HodgeAtoms



/-- The source-fibre character of `(t b^(-k), b)` is `t b^(-k)`. -/
theorem seidelFibreCharacter_zero_shear (k : ℤ) (t : Bool → ℂˣ) :
    seidelFibreCharacter 0 (seidelTorusShear k t) = seidelFibreCharacter k t := by
  change seidelFibreCharacter k t * t false ^ (-(0 : ℤ)) = seidelFibreCharacter k t
  rw [neg_zero, zpow_zero, mul_one]









end HodgeAtoms
