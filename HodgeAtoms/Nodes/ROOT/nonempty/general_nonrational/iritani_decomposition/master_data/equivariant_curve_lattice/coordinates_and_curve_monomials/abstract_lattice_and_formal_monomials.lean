module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.MonoidAlgebra.Defs

@[expose] public section

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.abstract_lattice_and_formal_monomials

/-- The group algebra `R[L]` over a coefficient semiring `R` of the abstract lattice `L = A ⊕ ℤ³`, with `L = A × (Fin 3 → ℤ)`
under componentwise addition. Here `A` stands for the numerical curve group `N₁(X)`. The basis
element at `(d, k, l, m)` is `AddMonoidAlgebra.single (d, k, l, m) 1`, written `Q^d x^k y^l S^m`,
and multiplication adds indices. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.abstract_lattice_and_formal_monomials"]
abbrev AbstractLatticeAlgebra (R : Type*) [Semiring R] (A : Type*) [AddCommGroup A] : Type _ :=
  AddMonoidAlgebra R (A × (Fin 3 → ℤ))

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.abstract_lattice_and_formal_monomials
