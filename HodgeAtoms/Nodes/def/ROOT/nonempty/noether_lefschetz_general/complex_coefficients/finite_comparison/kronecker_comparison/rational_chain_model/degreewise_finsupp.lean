module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Basic

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open scoped Simplicial

noncomputable section

namespace HodgeAtoms.Nodes

/-- The degree-`n` rational singular chains (coefficients `ULift ℚ`) of `T` as finitely supported
rational functions on continuous maps from the standard `n`-simplex: Tau Ceti's
`SSet.chainsLinearEquivFinsupp`, followed by `ULift.down` on values and the identification
`TopCat.toSSetObjEquiv` of singular simplices with continuous maps. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_coefficients.finite_comparison.kronecker_comparison.rational_chain_model.degreewise_finsupp"]
noncomputable def degreewiseFinsupp (T : TopCat) (n : ℕ) :
    (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat ℚ)).obj
      (ModuleCat.of ℚ (ULift ℚ))).obj T).X n ≃ₗ[ℚ]
      (C(Convexity.StdSimplex ℝ (Fin (n + 1)), T) →₀ ℚ) :=
  ((TopCat.toSSet.obj T).chainsLinearEquivFinsupp (k := ℚ) (ULift ℚ) n).trans
    ((Finsupp.mapRange.linearEquiv (ULift.moduleEquiv (R := ℚ) (M := ℚ))).trans
      (Finsupp.domLCongr (TopCat.toSSetObjEquiv T (Opposite.op ⦋n⦌))))

end HodgeAtoms.Nodes
