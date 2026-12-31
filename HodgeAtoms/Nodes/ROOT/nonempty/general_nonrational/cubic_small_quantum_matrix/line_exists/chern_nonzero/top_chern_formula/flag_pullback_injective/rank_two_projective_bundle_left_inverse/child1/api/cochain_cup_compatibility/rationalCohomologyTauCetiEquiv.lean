module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic

public section

open CategoryTheory AlgebraicTopology.Singular

namespace HodgeAtoms

/-- The comparison of rational singular cohomology with Tau Ceti singular cohomology, chosen once
and for all: the equivalence provided directly by
`HodgeAtoms.cochainModelComparison`. Exposed so the API lemmas
`rationalCohomologyTauCetiEquiv_naturality` and `rationalCohomologyTauCetiEquiv_cup` in their own
files can see through it to that comparison. -/
@[expose] noncomputable def rationalCohomologyTauCetiEquiv (T : TopCat.{0}) (n : ℕ) :
    Cohomology ℚ T n ≃ₗ[ℚ]
      T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n :=
  (cochainModelComparison ℚ T n).toLinearEquiv

end HodgeAtoms
