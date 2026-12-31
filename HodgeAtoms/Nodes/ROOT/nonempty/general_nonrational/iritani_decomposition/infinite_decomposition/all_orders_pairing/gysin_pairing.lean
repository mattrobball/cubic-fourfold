module

public import HodgeAtoms.Nodes.Concepts.ComplexOrientedGysinPushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.mixedKroneckerPairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
import HodgeAtoms.Nodes.Concepts.ComplexOrientedGysinPushforward.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.cycle_class_hodge.component_class_hodge.poincare_dual_pushforward_pairing.cup_cap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.chern_pairing_to_chow_degree.coeff_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.naturality

public section
open CategoryTheory MonoidalCategory AlgebraicTopology.Singular
namespace HodgeAtoms

/-- The oriented pushforward is adjoint to pullback when the cup pairing is
computed on complexifications of rational classes. No parity sign occurs with
the Gysin argument first. -/
theorem complexOrientedGysinPushforwardNat_pairing
    (nD nZ : ℕ) (D Z : Type) [TopologicalSpace D] [T2Space D]
    [ChartedSpace (Fin nD → ℝ) D] [CompactSpace D]
    [TopologicalSpace Z] [T2Space Z] [ChartedSpace (Fin nZ → ℝ) Z] [CompactSpace Z]
    (oD : TauCeti.HomologicalOrientation D (Fin nD → ℝ) nD)
    (oZ : TauCeti.HomologicalOrientation Z (Fin nZ → ℝ) nZ)
    (f : TopCat.of D ⟶ TopCat.of Z)
    (m t : ℕ) (hs : m + nZ = t + nD) (hm : m ≤ nD)
    (α : (TopCat.of D).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) m)
    (β : (TopCat.of Z).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (nD - m)) :
    let q := nD - m
    let a := bettiOrientedGysinPushforward ℚ nD nZ D Z oD oZ f m t hs α
    mixedKroneckerPairing ℂ (TopCat.of Z) nZ
      ((TopCat.of Z).singularCup ℂ (λ_ _).inv (λ_ _).hom t q nZ (by dsimp [q]; omega)
        (rationalToComplexCohomology _ _ a)
        (rationalToComplexCohomology _ q β)) (coefficientFundamentalClass ℚ nZ Z oZ) =
    mixedKroneckerPairing ℂ (TopCat.of D) nD
      ((TopCat.of D).singularCup ℂ (λ_ _).inv (λ_ _).hom m q nD (Nat.add_sub_cancel' hm)
        (rationalToComplexCohomology _ _ α)
        (rationalToComplexCohomology _ q ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ)
          (k := ℚ) (M := ModuleCat.of ℚ ℚ) f q).hom β)))
      (coefficientFundamentalClass ℚ nD D oD) := by
  intro q a
  have hadj : (cochainModelComparison ℚ (TopCat.of Z) t).symm.toLinearEquiv.toLinearMap a =
      complexOrientedGysinPushforwardNat ℚ nD nZ D Z oD oZ f m t hs
        ((cochainModelComparison ℚ (TopCat.of D) m).symm.toLinearEquiv.toLinearMap α) := by
    rw [cochainModelComparison_eq_homologyMapIso, cochainModelComparison_eq_homologyMapIso]
    exact bettiOrientedGysinPushforward_eq_nat ℚ nD nZ D Z oD oZ f m t hs α
  rw [mixedKronecker_rationalToComplex_cup_eq_cap, mixedKronecker_rationalToComplex_cup_eq_cap,
    hadj, ← ChernPairing.changeQC_mixedKronecker, ← ChernPairing.changeQC_mixedKronecker]
  have hcap := complexOrientedGysinPushforwardNat_cap ℚ nD nZ D Z oD oZ f m t hs hm
    ((cochainModelComparison ℚ (TopCat.of D) m).symm.toLinearEquiv.toLinearMap α)
  dsimp only at hcap
  rw [capFundamentalClass_standard, capFundamentalClass_standard] at hcap
  rw [hcap, ← rationalToComplexCohomology_naturality f q β]
  exact (mixedKroneckerPairing_naturality ℂ f q (rationalToComplexCohomology _ q β) _).symm

end HodgeAtoms
