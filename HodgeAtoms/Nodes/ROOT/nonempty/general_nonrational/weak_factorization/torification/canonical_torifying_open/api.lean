module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.canonical_torifying_open
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-!
# Points of the canonical torifying open
-/

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

universe u

/-- A point lies in the complement of the total transform of `I` if and only if its image does not
lie in the support of `I`. -/
theorem mem_canonicalTorifyingOpen {B X : Scheme.{u}} (I : B.IdealSheafData) (π : X ⟶ B) (x : X) :
    x ∈ canonicalTorifyingOpen I π ↔ π x ∉ I.support := by
  change x ∉ (I.comap π).support ↔ _
  rw [Scheme.IdealSheafData.support_comap]
  rfl

end HodgeAtoms
