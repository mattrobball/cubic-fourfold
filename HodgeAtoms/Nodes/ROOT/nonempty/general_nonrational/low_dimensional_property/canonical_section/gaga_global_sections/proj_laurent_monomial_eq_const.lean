module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.twist_laurent_cech_comparisonChild1

public section

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- The Laurent monomial section `c · x^e` of `O(a)` over `W` is the library's section
`r / s` of the twisting sheaf (`Proj.twistingSheaf.const`) for the homogeneous numerator
`r = c · ∏ x_i^{max(e_i,0)}` of degree `∑ max(e_i,0)` and the homogeneous denominator
`s = ∏ x_i^{max(-e_i,0)}` of degree `∑ max(-e_i,0)`, which does not vanish on `W`. -/
@[blueprint "proj_laurent_monomial_eq_const"]
theorem projLaurentMonomialSection_eq_const (N : ℕ) (a : ℤ) (e : Fin (N + 1) → ℤ)
    (he : ∑ i, e i = a)
    (W : (Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ)).Opens)
    (hW : ∀ i, e i < 0 →
      W ≤ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) (MvPolynomial.X i))
    (c : ℂ) :
    projLaurentMonomialSection N a e he W hW c =
      Proj.twistingSheaf.const (projLaurentMonomialSection_hdeg e he)
        (c • ∏ i, MvPolynomial.X i ^ (e i).toNat) (∏ i, MvPolynomial.X i ^ (-e i).toNat)
        (Submodule.smul_mem _ c
          (MvPolynomial.IsHomogeneous.prod _ _ _ fun i _ => MvPolynomial.isHomogeneous_X_pow i _))
        (MvPolynomial.IsHomogeneous.prod _ _ _ fun i _ => MvPolynomial.isHomogeneous_X_pow i _)
        W (projLaurentMonomialSection_le_basicOpen_den e W hW) :=
  rfl

end HodgeAtoms
