module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
public import Mathlib.Data.PNat.Notation
public import Mathlib.RingTheory.MvPolynomial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates

@[expose] public section

open scoped TensorProduct

namespace HodgeAtoms

open HodgeAtoms.BlowupCoefficientRings


abbrev ConeBulkOddIndex (d : ℕ+ → ℕ) :=
  {a : ℕ+ // Odd (d a)}







end HodgeAtoms
