module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1_cap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.singular_cap_cohomology_model_comparison
import HodgeAtoms.Nodes.Concepts.ComplexOrientedGysinPushforward.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_comparison_unique
public import Mathlib.Analysis.CStarAlgebra.Classes

public section

open CategoryTheory AlgebraicTopology.Singular

namespace HodgeAtoms

/-- Transverse pullback for the degree-two Betti Gysin pushforward, from the homology
(cap with fundamental classes) form of transversality. -/
@[blueprint "transverse_betti_gysin_pullback"]
theorem bettiGysinPullbackTransverse
    (p d x y : ℕ) (hx : x = p + 2) (hy : y = d + 2) (P D X Y : Type)
    [TopologicalSpace P] [T2Space P] [ChartedSpace (Fin p → ℝ) P] [CompactSpace P]
    [TopologicalSpace D] [T2Space D] [ChartedSpace (Fin d → ℝ) D] [CompactSpace D]
    [TopologicalSpace X] [T2Space X] [ChartedSpace (Fin x → ℝ) X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace (Fin y → ℝ) Y] [CompactSpace Y]
    (oP : TauCeti.HomologicalOrientation P (Fin p → ℝ) p)
    (oD : TauCeti.HomologicalOrientation D (Fin d → ℝ) d)
    (oX : TauCeti.HomologicalOrientation X (Fin x → ℝ) x)
    (oY : TauCeti.HomologicalOrientation Y (Fin y → ℝ) y)
    (a : TopCat.of P ⟶ TopCat.of D) (b : TopCat.of P ⟶ TopCat.of X)
    (j : TopCat.of D ⟶ TopCat.of Y) (f : TopCat.of X ⟶ TopCat.of Y)
    (m : ℕ) (hmP : m ≤ p) (hmD : m ≤ d)
    (α : (TopCat.of D).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) m)
    (hhom : (complexCoefficientCap (TopCat.of X) (m + 2) (p - m) x (by omega)
        ((TopCat.singularCohomologyMap f (m + 2)).hom
          (bettiOrientedGysinPushforward ℂ d y D Y oD oY j m (m + 2) (by omega)
            α))).hom
        (coefficientFundamentalClass ℂ x X oX) =
      homologyMap ℂ (p - m) b
        ((complexCoefficientCap (TopCat.of P) m (p - m) p (Nat.add_sub_cancel' hmP)
          ((TopCat.singularCohomologyMap a m).hom α)).hom
          (coefficientFundamentalClass ℂ p P oP))) :
    (TopCat.singularCohomologyMap f (m + 2)).hom
        (bettiOrientedGysinPushforward ℂ d y D Y oD oY j m (m + 2) (by omega) α) =
      bettiOrientedGysinPushforward ℂ p x P X oP oX b m (m + 2) (by omega)
        ((TopCat.singularCohomologyMap a m).hom α) := by
  have hcap_b : (complexCoefficientCap (TopCat.of X) (m + 2) (p - m) x (by omega)
        (bettiOrientedGysinPushforward ℂ p x P X oP oX b m (m + 2) (by omega)
          ((TopCat.singularCohomologyMap a m).hom α))).hom
        (coefficientFundamentalClass ℂ x X oX) =
      homologyMap ℂ (p - m) b
        ((complexCoefficientCap (TopCat.of P) m (p - m) p (Nat.add_sub_cancel' hmP)
          ((TopCat.singularCohomologyMap a m).hom α)).hom
          (coefficientFundamentalClass ℂ p P oP)) :=
    (bettiDivisorGysin_cap p x P X oP oX b hx m hmP _).symm
  have hinj : ∀ β₁ β₂ : (TopCat.of X).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) (m + 2),
      (complexCoefficientCap (TopCat.of X) (m + 2) (p - m) x (by omega) β₁).hom
          (coefficientFundamentalClass ℂ x X oX) =
        (complexCoefficientCap (TopCat.of X) (m + 2) (p - m) x (by omega) β₂).hom
          (coefficientFundamentalClass ℂ x X oX) →
      β₁ = β₂ := by
    intro β₁ β₂ hβ
    classical
    let cX := Classical.choose (betti_hc_cochain_comparison ℂ) (TopCat.of X)
    have hcX : cX = bettiHcCochainIso ℂ (TopCat.of X) :=
      betti_hc_cochain_comparison_unique ℂ (TopCat.of X) cX
        ((Classical.choose_spec (betti_hc_cochain_comparison ℂ)).1 (TopCat.of X))
    let eX := ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ)
      (m + 2)).mapIso cX).toLinearEquiv
    have compareX (n : ℕ) (hn : (m + 2) + (p - m) = n)
        (z : Homology ℂ (TopCat.of X) n)
        (β : (TopCat.of X).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)
          (m + 2)) :
        (complexCoefficientCap (TopCat.of X) (m + 2) (p - m) n hn β).hom z =
          standardCapCohomologyLinear ℂ (TopCat.of X) (m + 2) (p - m) (eX β)
            (cast (congrArg (fun i => (Homology ℂ (TopCat.of X) i : Type)) hn.symm) z) := by
      subst n
      exact singularCapCohomologyModelComparison ℂ (TopCat.of X) (m + 2) (p - m) β z
    apply eX.injective
    apply (capFundamentalClass_bijective ℂ x X oX (m + 2) (p - m)
      (by omega)).injective
    have hk : (m + 2) + (p - m) = x := by omega
    simp only [capFundamentalClass_standard]
    rw [← compareX x hk (coefficientFundamentalClass ℂ x X oX) β₁,
      ← compareX x hk (coefficientFundamentalClass ℂ x X oX) β₂]
    exact hβ
  exact hinj _ _ (by rw [hcap_b]; exact hhom)

end HodgeAtoms
