module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.Glue.Global

@[expose] public noncomputable section

open AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- The open complement of the support of the total transform of an ideal sheaf. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.torification.canonical_torifying_open"]
def canonicalTorifyingOpen {B X : Scheme.{u}} (I : B.IdealSheafData)
    (π : X ⟶ B) : X.Opens :=
  ⟨((I.comap π).support : Set X)ᶜ, (I.comap π).support.isClosed.isOpen_compl⟩

end HodgeAtoms
