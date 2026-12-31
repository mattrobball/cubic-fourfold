module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.CompleteSeparatedFilteredSupercommutativeKAlgebra
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal

@[expose] public section

open HodgeAtoms.Nodes.Concepts.CompleteSeparatedFilteredSupercommutativeKAlgebra
open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse

namespace HodgeAtoms

/-- A complete separated supercommutative `k`-algebra whose filtration ideals are
homogeneous for the given integer-and-parity grading. -/
@[blueprint "def.complete_separated_homogeneous_filtered_supercommutative_k_algebra"]
def completeSeparatedHomogeneousFilteredSupercommutativeKAlgebra
    (k A : Type*) [CommRing k] [Ring A] [Algebra k A]
    (hA : SupercommutativeRing A) (F : ℕ → Ideal A) : Prop :=
  letI : GradedRing hA.grading := hA.graded
  completeSeparatedFilteredSupercommutativeKAlgebraOn k A hA F ∧
    ∀ n, (F n).IsHomogeneous hA.grading

end HodgeAtoms
