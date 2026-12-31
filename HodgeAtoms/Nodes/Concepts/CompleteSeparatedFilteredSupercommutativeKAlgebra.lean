module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse.supercommutative_ring
public import Mathlib.RingTheory.Ideal.Operations
public import TauCeti.LinearAlgebra.Submodule.CompleteFiltration

public section

open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse

namespace HodgeAtoms.Nodes.Concepts.CompleteSeparatedFilteredSupercommutativeKAlgebra

/-- A complete separated multiplicative filtration `F` on the supercommutative
`k`-algebra structure `hA`: `F 0 = ⊤`, `F` is decreasing and multiplicative, and
the image of `k` lies in bidegree `(0, 0)`. -/
structure completeSeparatedFilteredSupercommutativeKAlgebraOn
    (k A : Type*) [CommRing k] [Ring A] [Algebra k A]
    (hA : SupercommutativeRing A) (F : ℕ → Ideal A) : Prop where
  /-- The zeroth filtration ideal is the whole algebra. -/
  zero_eq_top : F 0 = ⊤
  /-- Later filtration ideals are contained in earlier ones. -/
  antitone : Antitone F
  /-- Multiplication adds filtration orders. -/
  mul_le : ∀ i j, F i * F j ≤ F (i + j)
  /-- The image of the base ring lies in bidegree `(0, 0)`. -/
  algebraMap_mem_zero : ∀ c : k, algebraMap k A c ∈ hA.grading (0, 0)
  /-- The filtration is complete and separated in the sense of Tau Ceti. -/
  isCompleteFiltration : TauCeti.IsCompleteFiltration (fun n => (F n : Submodule A A))

-- `change.3ed15e545fb5107910602ad5` (`completeSeparatedFilteredSupercommutativeKAlgebra`) is
-- retired for `completeSeparatedFilteredSupercommutativeKAlgebraOn` above, which takes the
-- supercommutative grading `hA` and filtration `F` as supplied inputs rather than quantifying
-- existentially over them.

end HodgeAtoms.Nodes.Concepts.CompleteSeparatedFilteredSupercommutativeKAlgebra
