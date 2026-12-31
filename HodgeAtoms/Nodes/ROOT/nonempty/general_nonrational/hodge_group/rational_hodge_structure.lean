module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action_public.Bigrading

/-!
# Rational Hodge structures

A rational Hodge structure on a finite-dimensional ℚ-vector space `H` is the
all-weights Hodge bigrading of `ℂ ⊗[ℚ] H` with Tau Ceti's lattice conjugation.

Mathlib and Tau Ceti present the complexification on the left: `H_C = ℂ ⊗[ℚ] H`
and `H_R = ℝ ⊗[ℚ] H`, with conjugation `z ⊗ h ↦ conj z ⊗ h`. The node's
`H ⊗[ℚ] ℂ`, `H ⊗[ℚ] ℝ` and `h ⊗ z ↦ h ⊗ conj z` correspond under the tensor
symmetry `h ⊗ z ↦ z ⊗ h`, as in the live child
`HodgeAtoms.CircleAction.circle_action`.

Tau Ceti's `HodgeStructureOn` / `IsHodgeDecomposition` are pure of one weight.
The node's family `H^{p,q}` for all `(p, q) ∈ ℤ × ℤ` is the already-constructed
`HodgeAtoms.CircleAction.Bigrading` on that conjugation. The weight homomorphism
`h_H : S¹ → GL(H_R)` is `HodgeAtoms.CircleAction.circle_action`; the identity
`ι ∘ h_H(λ) = w_H(λ) ∘ ι` is `circle_action_apply`.

This adapter does not add a finite-free integral lattice or a polarization
(`PolarizableHodgeStructureCat`); those are Tau Ceti extras not in the node.
-/

@[expose] public section

open scoped TensorProduct
open TauCeti TauCeti.Hodge HodgeAtoms.CircleAction

universe u

/-- A rational Hodge structure on a finite-dimensional ℚ-vector space `H`: Tau Ceti's
lattice conjugation on `ℂ ⊗[ℚ] H`, with the all-weights Hodge bigrading of
`HodgeAtoms.CircleAction.Bigrading`. The associated homomorphism
`h_H : S¹ → GL(ℝ ⊗[ℚ] H)` is `HodgeAtoms.CircleAction.circle_action`. -/
@[blueprint "ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure"]
abbrev RationalHodgeStructure (H : Type u) [AddCommGroup H] [Module ℚ H]
    [FiniteDimensional ℚ H] :=
  Bigrading (ℂ ⊗[ℚ] H) (latticeConjugation (isBaseChange_ratTensorMap ℂ H))

end
