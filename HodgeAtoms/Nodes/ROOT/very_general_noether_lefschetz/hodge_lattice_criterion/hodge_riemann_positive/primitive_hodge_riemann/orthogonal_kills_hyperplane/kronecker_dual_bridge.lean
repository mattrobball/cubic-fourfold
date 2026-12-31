module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.serre_one_chern_pairing.rational_hodge_tau_ceti_kronecker_comparison
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
@[expose] public section
open CategoryTheory AlgebraicTopology.Singular
/-- Over any field `K`, Tau Ceti Kronecker evaluation agrees with HodgeConjecture dual evaluation via the betti cochain comparison. -/
@[blueprint "kronecker_dual_bridge"]
theorem kroneckerDualBridge (K : Type) [Field K] (T : TopCat) (n : Nat)
    (γ : T.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n)
    (z : AlgebraicTopology.Singular.Homology K T n) :
    (T.singularKronecker K n γ).hom z =
      AlgebraicTopology.Singular.cohomologyEquivDualHomology K T n
        ((HodgeAtoms.cochainModelComparison K T n).inv γ) z := by
  have h := HodgeAtoms.rationalHodgeTauCetiKroneckerComparison T n
    ((HodgeAtoms.cochainModelComparison K T n).inv γ) z
  have hγ : (HodgeAtoms.cochainModelComparison K T n).hom
      ((HodgeAtoms.cochainModelComparison K T n).inv γ) = γ :=
    ConcreteCategory.congr_hom (HodgeAtoms.cochainModelComparison K T n).inv_hom_id γ
  rw [hγ] at h
  exact h.symm
end
