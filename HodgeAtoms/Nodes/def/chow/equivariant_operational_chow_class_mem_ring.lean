module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.cb7e60ecb3a37d9e66566772

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A homogeneous operational class of any degree lies in the ring of finite sums of
homogeneous operational classes. -/
theorem equivariantOperationalChowClass_mem_ring {k : Type u} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) (p : ℤ) (c : EquivariantOperationalChowClass X p) :
    c.val ∈ equivariantOperationalChowRing X :=
  Algebra.subset_adjoin (Set.mem_iUnion_of_mem p (SetLike.mem_coe.mpr c.property))

end HodgeAtoms.Stack
