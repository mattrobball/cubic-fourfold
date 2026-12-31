module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.normal_euler_class.gysin_orientation

public section

open CategoryTheory AlgebraicTopology.Singular
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The Gysin pushforward of degree-zero classes along a map of compact complex manifolds does
not depend on the real charts and homological orientations used, as long as these have the
local classes of the holomorphic charts. -/
theorem bettiOrientedGysinPushforward_eq_of_chartLocalClass (d n : ℕ) (D B : Type)
    [TopologicalSpace D] [T2Space D] [CompactSpace D] [ChartedSpace (Fin d → ℂ) D]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω D]
    [TopologicalSpace B] [T2Space B] [CompactSpace B] [ChartedSpace (Fin n → ℂ) B]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω B]
    (j : TopCat.of D ⟶ TopCat.of B)
    (chartD chartD' : ChartedSpace (Fin (2 * d) → ℝ) D)
    (chartB chartB' : ChartedSpace (Fin (2 * n) → ℝ) B)
    (oD : @TauCeti.HomologicalOrientation D (Fin (2 * d) → ℝ) _ _ _ _ _ chartD (2 * d))
    (oD' : @TauCeti.HomologicalOrientation D (Fin (2 * d) → ℝ) _ _ _ _ _ chartD' (2 * d))
    (oB : @TauCeti.HomologicalOrientation B (Fin (2 * n) → ℝ) _ _ _ _ _ chartB (2 * n))
    (oB' : @TauCeti.HomologicalOrientation B (Fin (2 * n) → ℝ) _ _ _ _ _ chartB' (2 * n))
    (hD : letI := chartD
      ∀ (y : D) (φ : OpenPartialHomeomorph D (Fin d → ℂ)),
        φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin d → ℂ) ω D → ∀ hy : y ∈ φ.source,
          (relativeHomologyProjection ℤ (pointComplementPair y) (2 * d)).hom
            ((TauCeti.uliftIntHomologyIso (TopCat.of D) (2 * d)).hom
              (oD.fundamentalClass (Module.finrank_fin_fun ℝ))) = chartLocalClass d φ y hy)
    (hD' : letI := chartD'
      ∀ (y : D) (φ : OpenPartialHomeomorph D (Fin d → ℂ)),
        φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin d → ℂ) ω D → ∀ hy : y ∈ φ.source,
          (relativeHomologyProjection ℤ (pointComplementPair y) (2 * d)).hom
            ((TauCeti.uliftIntHomologyIso (TopCat.of D) (2 * d)).hom
              (oD'.fundamentalClass (Module.finrank_fin_fun ℝ))) = chartLocalClass d φ y hy)
    (hB : letI := chartB
      ∀ (y : B) (φ : OpenPartialHomeomorph B (Fin n → ℂ)),
        φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin n → ℂ) ω B → ∀ hy : y ∈ φ.source,
          (relativeHomologyProjection ℤ (pointComplementPair y) (2 * n)).hom
            ((TauCeti.uliftIntHomologyIso (TopCat.of B) (2 * n)).hom
              (oB.fundamentalClass (Module.finrank_fin_fun ℝ))) = chartLocalClass n φ y hy)
    (hB' : letI := chartB'
      ∀ (y : B) (φ : OpenPartialHomeomorph B (Fin n → ℂ)),
        φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin n → ℂ) ω B → ∀ hy : y ∈ φ.source,
          (relativeHomologyProjection ℤ (pointComplementPair y) (2 * n)).hom
            ((TauCeti.uliftIntHomologyIso (TopCat.of B) (2 * n)).hom
              (oB'.fundamentalClass (Module.finrank_fin_fun ℝ))) = chartLocalClass n φ y hy)
    (t : ℕ) (hshift : 0 + 2 * n = t + 2 * d)
    (a : (TopCat.of D).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 0) :
    @bettiOrientedGysinPushforward ℂ _ (2 * d) (2 * n) D B _ _ chartD _ _ _ chartB _
        oD oB j 0 t hshift a =
      @bettiOrientedGysinPushforward ℂ _ (2 * d) (2 * n) D B _ _ chartD' _ _ _ chartB' _
        oD' oB' j 0 t hshift a := by
  refine ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ)
    t).mapIso (bettiHcCochainIso ℂ (TopCat.of B))).toLinearEquiv.injective ?_
  refine (@bettiOrientedGysinPushforward_eq_nat ℂ _ (2 * d) (2 * n) D B _ _ chartD _ _ _ chartB _
    oD oB j 0 t hshift a).trans ?_
  refine Eq.trans ?_ (@bettiOrientedGysinPushforward_eq_nat ℂ _ (2 * d) (2 * n) D B _ _ chartD'
    _ _ _ chartB' _ oD' oB' j 0 t hshift a).symm
  exact complexOrientedGysinPushforwardNat_congr_fundamentalClass ℂ (2 * d) (2 * n) D B j
    chartD chartD' chartB chartB' oD oD' oB oB'
    (coefficientFundamentalClass_eq_of_chartLocalClass ℂ d D chartD chartD' oD oD' hD hD')
    (coefficientFundamentalClass_eq_of_chartLocalClass ℂ n B chartB chartB' oB oB' hB hB')
    0 t hshift (Nat.zero_le _) _

end HodgeAtoms
