module

public import HodgeAtoms.Nodes.«def».qrr_admissible_completion_public.novikovDegree
import all HodgeAtoms.Nodes.«def».qrr_admissible_completion_public.novikovDegree

public noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring
  (actualNovikovGrading)

namespace HodgeAtoms.QRR

/-- The Novikov degree is the actual Novikov grading at the relative dimension chosen by
`Smooth.exists_smoothOfRelativeDimension`. -/
theorem novikovDegree_eq_chosenDimension (F : SmoothProjectiveComplexVariety) :
    novikovDegree F =
      (let hd := Smooth.exists_smoothOfRelativeDimension F.structureMap
       letI : SmoothOfRelativeDimension hd.choose F.over.hom := hd.choose_spec
       actualNovikovGrading F.over hd.choose) := by
  rfl

end HodgeAtoms.QRR
