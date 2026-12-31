module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import Other.AlgebraicTopology.LocalHomology.ChartFundamentalClassInvariance
public import Other.AlgebraicTopology.LocalHomology.ChartPointClassNormalization
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Compact
public import TauCeti.Geometry.Manifold.MFDeriv.ModelChart

/-!
# The integral fundamental class of the complex points of a smooth projective variety

Let `Y` be a smooth connected projective variety over `ℂ` of complex dimension `N`, and
`X = Y(ℂ)` with its analytic topology and complex manifold structure (HodgeConjecture's
`ComplexPoint`). For a holomorphic chart `φ` and a point `x` in its source, `chartLocalClass`
is the class `o_{φ,x}` in `H_{2N}(X, X ∖ {x}; ℤ)`, built from HodgeConjecture's normalized
complex generator `standardComplexLocalClass ℤ N`: translate it to `φ x`, pull it back along
the point-excision map, and transport it by `φ⁻¹` and inclusion. The main theorem says that
exactly one integral class `c ∈ H_{2N}(X; ℤ)` restricts to `o_{φ,x}` at every point and for
every holomorphic chart. It is reduced to three children: chart independence of `o_{φ,x}`,
local consistency of the family `x ↦ o_x`, and the existence and uniqueness of a global class
restricting to a locally consistent family on a compact Hausdorff space with complex charts.
-/

@[expose] public section

open CategoryTheory AlgebraicTopology.Singular Filter
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The local class `o_{φ,x} ∈ H_{2N}(M, M ∖ {x}; ℤ)` of a chart `φ : U ≅ V ⊆ ℂ^N` at a point
`x ∈ U` of a `T₁` space `M`. Put `p = φ x`. Translate the normalized complex class
`standardComplexLocalClass ℤ N ∈ H_{2N}(ℂ^N, ℂ^N ∖ {0}; ℤ)` to `p` by `w ↦ w + p`, take its
inverse image under the point-excision map `H_{2N}(V, V ∖ {p}; ℤ) → H_{2N}(ℂ^N, ℂ^N ∖ {p}; ℤ)`
induced by inclusion (a bijection, by integral excision, so `Function.invFun` is its inverse),
and transport it by `φ⁻¹ : (V, V ∖ {p}) → (U, U ∖ {x})` and the inclusion into
`(M, M ∖ {x})`. The model `Fin N → ℂ` and the coefficients `ℤ` are the notion: the chart fixes
the complex orientation (the `(Re z₀, Im z₀, …)` ordering in `standardComplexLocalClass`), and
HodgeConjecture's `AlgebraicTopology.Singular.localClassOfChart` is the same pushforward over
`ℚ` only, so it does not supply this integral class. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class.chart_local_class"]
noncomputable def chartLocalClass (N : ℕ) {M : Type} [TopologicalSpace M] [T1Space M]
    (φ : OpenPartialHomeomorph M (Fin N → ℂ)) (x : M) (_hx : x ∈ φ.source) :
    RelativeHomology ℤ (pointComplementPair x) (2 * N) :=
  -- translation of the punctured pair at `0` to the punctured pair at `φ x`
  let τ : puncturedPair ℂ N ⟶ pointComplementPair (φ x) :=
    TopPair.ofSubsetHom
      (TopCat.ofHom ⟨fun w => w + φ x, by fun_prop⟩)
      (fun w hw h => hw (by simpa using h))
  relativeHomologyMap ℤ (2 * N) (chartTargetInverseAtSourcePairMap N φ x)
    (Function.invFun
      (relativeHomologyMap ℤ (2 * N) (neighborhoodPointComplementPairMap φ.target (φ x)))
      (relativeHomologyMap ℤ (2 * N) τ (standardComplexLocalClass ℤ N)))











end HodgeAtoms
