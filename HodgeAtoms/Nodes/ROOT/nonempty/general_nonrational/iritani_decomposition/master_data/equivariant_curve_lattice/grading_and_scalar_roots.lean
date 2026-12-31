module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.MonoidAlgebra.Defs

@[expose] public section

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots


/-- The exponent of `q = y S⁻¹` in the existing lattice `A × ℤ³`, with
coordinates ordered as the exponents of `x`, `y`, and `S`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.q_exponent"]
def qExponent (A : Type*) [AddCommGroup A] : A × (Fin 3 → ℤ) :=
  (0, fun i => if i.val = 1 then 1 else if i.val = 2 then -1 else 0)

universe u v

/-- The basis monomial `q = y S⁻¹` in the group algebra on `A × ℤ³`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.q_monomial", no_expose]
noncomputable def qMonomial (A : Type u) [AddCommGroup A] (R : Type v) [Semiring R] :
    AddMonoidAlgebra R (A × (Fin 3 → ℤ)) :=
  AddMonoidAlgebra.single (qExponent A) (1 : R)

/-- The scalar symbols tracked by the grading, for an integer `r ≥ 2`: one lattice
monomial `Q^d x^k y^l S^m` for each lattice point `(d, k, l, m)`, the variable `z`, the
equivariant parameter `λ`, and the distinguished ramified root `𝔮^(1/𝔰(r))` of
`𝔮 = y S⁻¹`, with `𝔰(r)` given by `ramificationIndex r hr`. The four constructors are
disjoint. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.scalar_variable"]
inductive ScalarVariable (A : Type*) [AddCommGroup A] (r : ℤ) (hr : 2 ≤ r) where
  | latticeMonomial : A × (Fin 3 → ℤ) → ScalarVariable A r hr
  | z : ScalarVariable A r hr
  | equivariantParameter : ScalarVariable A r hr
  | ramifiedQRoot : ScalarVariable A r hr

/-- Give each scalar its degree and its parity, for an integer `r ≥ 2`. Here
`𝔮 = y S⁻¹` has exponent `qExponent A`, and `𝔰(r) = ramificationIndex r hr` is `r - 1`
for even `r` and `2 (r - 1)` for odd `r`. A lattice monomial has the degree of its
exponent under the parent degree map, an explicit input subject to
`deg 𝔮 = 2 (r - 1)`. Both `z` and `λ` have degree `2`. The root `𝔮^(1/𝔰(r))` has degree
`deg 𝔮 / 𝔰(r)` (which is `2` for even `r` and `1` for odd `r`). Every parity is zero,
also when the root degree is odd. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots", no_expose]
def scalarBidegree {A : Type*} [AddCommGroup A] (r : ℤ) (hr : 2 ≤ r)
    (degree : (A × (Fin 3 → ℤ)) →+ ℤ)
    (_hq : degree (qExponent A) = 2 * (r - 1)) :
    ScalarVariable A r hr → ℤ × ZMod 2 :=
  fun scalar =>
    match scalar with
    | .latticeMonomial exponent => (degree exponent, 0)
    | .z => (2, 0)
    | .equivariantParameter => (2, 0)
    | .ramifiedQRoot =>
      (degree (qExponent A) /
        (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index.ramificationIndex
          r hr : ℤ), 0)


end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots

