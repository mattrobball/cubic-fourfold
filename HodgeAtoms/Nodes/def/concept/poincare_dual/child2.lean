module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass

@[expose] public section

open AlgebraicTopology.Singular

namespace HodgeAtoms

/-- For a compact Hausdorff topological n-manifold M with a homological orientation o (Tau Ceti)
and a commutative ring R, the R-coefficient fundamental class in H_n(M; R) is the image under
change of coefficients Z → R of the integral fundamental class, given by Tau Ceti's
`HomologicalOrientation.fundamentalClassOver`. -/
@[blueprint "def.concept.poincare_dual.child2"]
noncomputable def coefficientFundamentalClass
    (R : Type) [CommRing R] (n : ℕ) (M : Type) [TopologicalSpace M]
    [T2Space M] [ChartedSpace (Fin n → ℝ) M] [CompactSpace M]
    (o : TauCeti.HomologicalOrientation M (Fin n → ℝ) n) :
    Homology R (TopCat.of M) n :=
  o.fundamentalClassOver (Module.finrank_fin_fun ℝ) R

end HodgeAtoms
