module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.action.coefficient.basic
import all HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.action.coefficient.basic

public noncomputable section

namespace HodgeAtoms

variable (d : {a : ℕ // 0 < a} → ℕ)

local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}

/-- The odd monomial sign is `(-1)` raised to the Koszul exponent of the two indicators. -/
theorem oddMonomialSign_def (s t : Finset OddIdx[d]) :
    oddMonomialSign d s t =
      (-1) ^ TauCeti.koszulExponent (fun _ : OddIdx[d] => (1 : ZMod 2))
        (Finsupp.indicator s fun _ _ => 1) (Finsupp.indicator t fun _ _ => 1) := by
  unfold oddMonomialSign
  with_reducible exact rfl

end HodgeAtoms
