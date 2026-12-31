module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child4
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1.api
import HodgeAtoms.Nodes.Concepts.ComplexOrientedGysinPushforward.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.singular_cap_cohomology_model_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_comparison_unique
public import Mathlib.Analysis.CStarAlgebra.Classes

public section

open CategoryTheory AlgebraicTopology.Singular

namespace HodgeAtoms

/-- The complex Gysin map across a real dimension difference of two is characterized
by capping with the oriented fundamental classes. -/
@[blueprint "betti_divisor_gysin_cap"]
theorem bettiDivisorGysin_cap
    (d x : ℕ) (D X : Type) [TopologicalSpace D] [T2Space D]
    [ChartedSpace (Fin d → ℝ) D] [CompactSpace D]
    [TopologicalSpace X] [T2Space X]
    [ChartedSpace (Fin x → ℝ) X] [CompactSpace X]
    (oD : TauCeti.HomologicalOrientation D (Fin d → ℝ) d)
    (oX : TauCeti.HomologicalOrientation X (Fin x → ℝ) x)
    (j : TopCat.of D ⟶ TopCat.of X) (hx : x = d + 2) (m : ℕ) (hm : m ≤ d)
    (α : (TopCat.of D).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) m) :
    homologyMap ℂ (d - m) j
        ((complexCoefficientCap (TopCat.of D) m (d - m) d
          (Nat.add_sub_cancel' hm) α).hom (coefficientFundamentalClass ℂ d D oD)) =
      (complexCoefficientCap (TopCat.of X) (m + 2) (d - m) x (by omega)
        (bettiOrientedGysinPushforward ℂ d x D X oD oX j m (m + 2) (by omega) α)).hom
          (coefficientFundamentalClass ℂ x X oX) := by
  have hshift : m + x = (m + 2) + d := by omega
  have hk : (m + 2) + (d - m) = x := by omega
  rw [show bettiOrientedGysinPushforward ℂ d x D X oD oX j m (m + 2) ?hs α =
      bettiOrientedGysinPushforward ℂ d x D X oD oX j m (m + 2) hshift α from
    congr_arg (fun h => bettiOrientedGysinPushforward ℂ d x D X oD oX j m (m + 2) h α)
      (proof_irrel ?hs hshift)]
  rw [show complexCoefficientCap (TopCat.of X) (m + 2) (d - m) x ?hq
        (bettiOrientedGysinPushforward ℂ d x D X oD oX j m (m + 2) hshift α) =
      complexCoefficientCap (TopCat.of X) (m + 2) (d - m) x hk
        (bettiOrientedGysinPushforward ℂ d x D X oD oX j m (m + 2) hshift α) from
    congr_arg (fun h => complexCoefficientCap (TopCat.of X) (m + 2) (d - m) x h
        (bettiOrientedGysinPushforward ℂ d x D X oD oX j m (m + 2) hshift α))
      (proof_irrel ?hq hk)]
  let cD := Classical.choose (betti_hc_cochain_comparison ℂ) (TopCat.of D)
  let cX := Classical.choose (betti_hc_cochain_comparison ℂ) (TopCat.of X)
  have hcD : cD = bettiHcCochainIso ℂ (TopCat.of D) :=
    betti_hc_cochain_comparison_unique ℂ (TopCat.of D) cD
      ((Classical.choose_spec (betti_hc_cochain_comparison ℂ)).1 (TopCat.of D))
  have hcX : cX = bettiHcCochainIso ℂ (TopCat.of X) :=
    betti_hc_cochain_comparison_unique ℂ (TopCat.of X) cX
      ((Classical.choose_spec (betti_hc_cochain_comparison ℂ)).1 (TopCat.of X))
  let eD := ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ)
      m).mapIso cD).toLinearEquiv
  let eX := ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ)
      (m + 2)).mapIso cX).toLinearEquiv
  have hPos :
      eX (bettiOrientedGysinPushforward ℂ d x D X oD oX j m (m + 2) hshift α) =
        complexOrientedGysinPushforwardNat ℂ d x D X oD oX j m (m + 2) hshift (eD α) := by
    simpa [eD, eX, hcD, hcX] using
      bettiOrientedGysinPushforward_pos d x D X oD oX j hx m hm hshift α
  have compareD (n : ℕ) (hn : m + (d - m) = n) (z : Homology ℂ (TopCat.of D) n) :
      (complexCoefficientCap (TopCat.of D) m (d - m) n hn α).hom z =
        standardCapCohomologyLinear ℂ (TopCat.of D) m (d - m) (eD α)
          (cast (congrArg (fun i => (Homology ℂ (TopCat.of D) i : Type)) hn.symm) z) := by
    subst n
    exact singularCapCohomologyModelComparison ℂ (TopCat.of D) m (d - m) α z
  have compareX (n : ℕ) (hn : (m + 2) + (d - m) = n)
      (z : Homology ℂ (TopCat.of X) n)
      (β : (TopCat.of X).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (m + 2)) :
      (complexCoefficientCap (TopCat.of X) (m + 2) (d - m) n hn β).hom z =
        standardCapCohomologyLinear ℂ (TopCat.of X) (m + 2) (d - m) (eX β)
          (cast (congrArg (fun i => (Homology ℂ (TopCat.of X) i : Type)) hn.symm) z) := by
    subst n
    exact singularCapCohomologyModelComparison ℂ (TopCat.of X) (m + 2) (d - m) β z
  rw [compareD d (Nat.add_sub_cancel' hm) (coefficientFundamentalClass ℂ d D oD)]
  rw [← capFundamentalClass_standard ℂ d D oD m (d - m) (Nat.add_sub_cancel' hm) (eD α)]
  rw [← complexOrientedGysinPushforwardNat_cap ℂ d x D X oD oX j m (m + 2) hshift hm (eD α)]
  rw [show capFundamentalClass ℂ x X oX (m + 2) (d - m) ?hp
        (complexOrientedGysinPushforwardNat ℂ d x D X oD oX j m (m + 2) hshift (eD α)) =
      capFundamentalClass ℂ x X oX (m + 2) (d - m) hk
        (complexOrientedGysinPushforwardNat ℂ d x D X oD oX j m (m + 2) hshift (eD α)) from
    congr_arg (fun h => capFundamentalClass ℂ x X oX (m + 2) (d - m) h
        (complexOrientedGysinPushforwardNat ℂ d x D X oD oX j m (m + 2) hshift (eD α)))
      (proof_irrel ?hp hk)]
  rw [capFundamentalClass_standard]
  rw [← hPos]
  rw [← compareX x hk (coefficientFundamentalClass ℂ x X oX)
      (bettiOrientedGysinPushforward ℂ d x D X oD oX j m (m + 2) hshift α)]
  · exact hk
  · exact hk
  · exact hshift

end HodgeAtoms
