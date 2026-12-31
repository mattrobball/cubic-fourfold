module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».relative_homology_tau_ceti_comparison
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology

/-!
# The relative homology comparison and the quotient maps

The isomorphism `HodgeAtoms.relativeHomologyTauCetiIso` carries HodgeConjecture's projection
`H_n(X; R) → H_n(X, A; R)` (`relativeHomologyProjection`) to Tau Ceti's
`TopPair.singularHomologyπ`: both are induced by the quotient map of chains, and the comparison
is compatible with the quotient maps.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicTopology.Singular

universe u

namespace HodgeAtoms

/-- For a commutative ring `R`, a topological pair `(X, A)` and `n ≥ 0`, HodgeConjecture's
projection `H_n(X; R) → H_n(X, A; R)` followed by the comparison isomorphism is Tau Ceti's
projection from absolute to relative singular homology. -/
@[blueprint "def.relative_homology_tau_ceti_comparison.projection"]
theorem relativeHomologyProjection_comp_relativeHomologyTauCetiIso (R : Type u) [CommRing R]
    (X : TopPair.{u}) (n : ℕ) :
    relativeHomologyProjection R X n ≫ (relativeHomologyTauCetiIso R X n).hom =
      X.singularHomologyπ (ModuleCat.of R R) n := by
  simp only [relativeHomologyTauCetiIso, relativeHomologyProjection]
  change HomologicalComplex.homologyMap _ n ≫ HomologicalComplex.homologyMap _ n =
    HomologicalComplex.homologyMap _ n
  rw [← HomologicalComplex.homologyMap_comp]
  congr 1
  exact IsColimit.comp_coconePointUniqueUpToIso_hom (cokernelIsCokernel _)
    (X.isColimitCokernelCoforkSingularChainComplex (ModuleCat.of R R)) WalkingParallelPair.one

end HodgeAtoms
