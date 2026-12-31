module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
public import TauCeti.AlgebraicTopology.Singular.Relative

/-!
# Relative singular homology: HodgeConjecture versus Tau Ceti

For a commutative ring `R` and a topological pair `(X, A)`, HodgeConjecture's relative singular
homology `AlgebraicTopology.Singular.RelativeHomology R (X, A) n` is the homology of the cokernel
`C_*(X; R) / C_*(A; R)` (Mathlib's `Limits.coker`), and Tau Ceti's
`TopPair.singularHomology (ModuleCat.of R R) n` is the homology of its relative singular chain
complex, which Tau Ceti presents as the cokernel of the same chain map
(`TopPair.isColimitCokernelCoforkSingularChainComplex`).  The two cokernels are identified by
the unique isomorphism compatible with the quotient maps from `C_*(X; R)`; its homology in
degree `n` is the comparison isomorphism.  Coefficients are `ModuleCat.of R R` on both sides,
the convention of the HC <-> TC integral cohomology comparison
`HodgeAtoms.cochainModelComparison ℤ`.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace HodgeAtoms

/-- For a commutative ring `R`, a topological pair `(X, A)` and `n ≥ 0`, the isomorphism from
HodgeConjecture's relative singular homology `H_n(X, A; R)` to Tau Ceti's
`TopPair.singularHomology (ModuleCat.of R R) n`.  It is the homology in degree `n` of the unique
isomorphism between the two cokernel presentations of `C_*(X; R) / C_*(A; R)` that commutes with
the quotient maps from `C_*(X; R)`: the class of a relative cycle goes to the class of the same
relative cycle. -/
@[blueprint "def.relative_homology_tau_ceti_comparison"]
noncomputable def relativeHomologyTauCetiIso (R : Type u) [CommRing R] (X : TopPair.{u})
    (n : ℕ) :
    AlgebraicTopology.Singular.RelativeHomology R X n ≅
      X.singularHomology (ModuleCat.of R R) n :=
  (HomologicalComplex.homologyFunctor _ _ n).mapIso
    (IsColimit.coconePointUniqueUpToIso
      (cokernelIsCokernel
        (SSet.chainComplexMap (TopPair.toSSetPair.obj X).hom (ModuleCat.of R R)))
      (X.isColimitCokernelCoforkSingularChainComplex (ModuleCat.of R R)))

end HodgeAtoms
