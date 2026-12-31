module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.RingTheory.Flat.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.base_change_charpoly
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.base_change_charpoly

@[expose] public section

open Polynomial
open scoped TensorProduct

namespace HodgeAtoms

variable {K R V : Type*} [Field K] [CommRing R] [Algebra K R]
  [AddCommGroup V] [Module K V]


/-- The characteristic polynomial of the restriction is monic. -/
theorem baseChangeCharpoly_monic [FiniteDimensional K V] (S : Submodule K V)
    (κ : (R ⊗[K] V) →ₗ[R] (R ⊗[K] V))
    (hκ : ∀ x ∈ S.baseChange R, κ x ∈ S.baseChange R) :
    (baseChangeCharpoly S κ hκ).Monic :=
  LinearMap.charpoly_monic _

end HodgeAtoms
