module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.oriented_fundamental_class_normalization.general_chain_coefficient_change

/-!
# Change of coefficients on singular homology from `ℤ` to `ℂ`

For a topological space `X` and `n : ℕ`, the additive homomorphism
`ι_{X,n} : H_n(X;ℤ) →+ H_n(X;ℂ)` is the homology of the chain-level coefficient
cast provided by the general coefficient-change construction.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicTopology.Singular

namespace HodgeAtoms

/-- The additive change-of-coefficients homomorphism `ι_{X,n} : H_n(X;ℤ) →+ H_n(X;ℂ)`
induced by the canonical embedding `ℤ → ℂ`. Source and target are the HodgeConjecture
singular homology objects `Homology ℤ (TopCat.of X) n` and `Homology ℂ (TopCat.of X) n`.
This is the `ℂ` specialization of the general ring coefficient-change map
`generalChainCoefficientChange` at `Int.castRingHom ℂ`, not a separate homology construction. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology"]
def integralToComplexHomology (X : Type) [TopologicalSpace X] (n : ℕ) :
    ↑(Homology ℤ (TopCat.of X) n) →+ ↑(Homology ℂ (TopCat.of X) n) :=
  (generalChainCoefficientChange.1 (Int.castRingHom ℂ)).2.2.2.1 (TopCat.of X) n

end HodgeAtoms
