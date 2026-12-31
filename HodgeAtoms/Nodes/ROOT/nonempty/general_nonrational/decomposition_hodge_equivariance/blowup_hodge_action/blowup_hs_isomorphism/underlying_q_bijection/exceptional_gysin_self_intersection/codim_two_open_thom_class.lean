module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.codim_two_pair_restrict_scalars
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.Manifold
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.Basic
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass

public section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology TopologicalSpace

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts
attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace HodgeAtoms

/-- A compactly supported Thom-type class on an open subset, for a general homology class.

Let `M` be a Hausdorff topological manifold of dimension `nB` with a Tau Ceti homological
orientation `oM`, let `j : U → M` be an open embedding of a Hausdorff topological manifold
`U` of dimension `nB`, and let `q ≤ nB`. For every rational homology class
`ξ ∈ H_q(U; ℚ)` there is a compact subset `K` of `U` and a relative rational cohomology
class `τ ∈ H^(nB-q)(U, U ∖ K; ℚ)` whose cap product with the rational image of the integral
fundamental class of the restricted orientation along `K` is `ξ`. This is the class obtained
from Poincaré duality with compact supports on `U` (Tau Ceti `bijective_dualityMap`),
transported from integral chains with rational values to rational chains by
`pair_singularCap_restrictScalars`. -/
@[blueprint "codim_two_open_thom_class"]
theorem codim_two_open_thom_class (nB q : ℕ) (hq : q ≤ nB)
    (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (Fin nB → ℝ) M]
    (oM : TauCeti.HomologicalOrientation M (Fin nB → ℝ) nB)
    (U : Type) [TopologicalSpace U] [T2Space U] [ChartedSpace (Fin nB → ℝ) U]
    (j : C(U, M)) (hj : Topology.IsOpenEmbedding j)
    (ξ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of U)) :
    ∃ K : Compacts (TopCat.of U), ∃ τ : (TopPair.ofSubset (K : Set (TopCat.of U))ᶜ).singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (nB - q),
      (TopPair.ofSubset (K : Set (TopCat.of U))ᶜ).singularCap ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv
          (ρ_ (ModuleCat.of ℚ ℚ)).hom (nB - q) q nB (by omega) τ
        (SSetPair.intCastHomologyMap ℚ
          (TopPair.toSSetPair.obj (TopPair.ofSubset (K : Set (TopCat.of U))ᶜ)) nB
          ((oM.comap hj).fundamentalClassOn (Module.finrank_fin_fun ℝ) K.isCompact)) = ξ := by
  classical
  let oU := oM.comap hj
  have hn : Module.finrank ℝ (Fin nB → ℝ) = nB := Module.finrank_fin_fun ℝ
  have hcap : (nB - q) + q = nB := by omega
  let L' : ModuleCat.{0} ℤ :=
    (ModuleCat.restrictScalars (Int.castRingHom ℚ)).obj (𝟙_ (ModuleCat.{0} ℚ))
  set ξii : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L').obj
      (TopCat.of U) :=
    (inv ((TopCat.of U).restrictScalarsHomologyMap (Int.castRingHom ℚ) (𝟙 _) q)) ξ with hξii
  obtain ⟨ηc, hηc⟩ := (oU.bijective_dualityMap hn L' (nB - q) q hcap).2 ξii
  obtain ⟨K, -, ηZ, hηZ⟩ := TopCat.exists_compactSupportCohomologyι_eq ηc ⊥
  have hcapZ : (TopPair.ofSubset (K : Set (TopCat.of U))ᶜ).singularCap ℤ
        (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv (ρ_ L').hom (nB - q) q nB hcap ηZ
        (oU.fundamentalClassOn hn K.isCompact) = ξii := by
    have h := oU.dualityMap_compactSupportCohomologyι_apply hn L' (nB - q) q hcap K ηZ
    rw [hηZ] at h
    exact h.symm.trans hηc
  have key : ∀ (i : Linear ℤ (ModuleCat.{0} ℤ))
      (_ : letI := i; MonoidalLinear ℤ (ModuleCat.{0} ℤ)),
      ∃ η : (letI := i; (TopPair.ofSubset (K : Set (TopCat.of U))ᶜ).singularCohomology
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L' (nB - q)),
        (letI := i; (TopPair.ofSubset (K : Set (TopCat.of U))ᶜ).singularCap ℤ
          (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv (ρ_ L').hom (nB - q) q nB hcap) η
          (oU.fundamentalClassOn hn K.isCompact) = ξii := by
    intro i mi
    have hi : i = Linear.preadditiveIntLinear := Subsingleton.elim _ _
    subst hi
    exact ⟨ηZ, hcapZ⟩
  obtain ⟨ηZ', hcapZ'⟩ := key ModuleCat.instLinear inferInstance
  haveI := pairRestrictScalarsCohomologyMap_isIso (TopPair.ofSubset (K : Set (TopCat.of U))ᶜ) (nB - q)
  obtain ⟨τ, hτ⟩ := (ConcreteCategory.bijective_of_isIso
    (pairRestrictScalarsCohomologyMap (TopPair.ofSubset (K : Set (TopCat.of U))ᶜ) (nB - q))).2 ηZ'
  refine ⟨K, τ, ?_⟩
  have hpair := ConcreteCategory.congr_hom
    (pair_singularCap_restrictScalars (TopPair.ofSubset (K : Set (TopCat.of U))ᶜ) (nB - q) q nB hcap τ)
    (oU.fundamentalClassOn hn K.isCompact)
  simp only [ConcreteCategory.comp_apply] at hpair
  rw [hτ] at hpair
  have h3 : ((TopCat.of U).restrictScalarsHomologyMap (Int.castRingHom ℚ) (𝟙 _) q) ξii = ξ := by
    rw [hξii]
    exact IsIso.inv_hom_id_apply ((TopCat.of U).restrictScalarsHomologyMap (Int.castRingHom ℚ) (𝟙 _) q) ξ
  exact Eq.trans hpair (Eq.trans (congrArg _ hcapZ') h3)

end HodgeAtoms
