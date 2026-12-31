module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.ComplexOrientedGysinPushforward
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Basic
import HodgeAtoms.Nodes.Concepts.ComplexOrientedGysinPushforward.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api
import HodgeAtoms.Nodes.«def».concept.poincare_dual.child2.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.singular_cap_cohomology_model_comparison.api

public section

open CategoryTheory MonoidalCategory AlgebraicTopology AlgebraicTopology.Singular

namespace HodgeAtoms

/-- Capping a Tau Ceti cohomology class with the rational fundamental class of a compact
oriented manifold is Poincaré duality of the corresponding class in the standard model. -/
@[blueprint "codim_two_cap_bridge"]
theorem codim_two_cap_bridge (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Fin n → ℝ) M] [CompactSpace M]
    (o : TauCeti.HomologicalOrientation M (Fin n → ℝ) n)
    (p q : ℕ) (h : p + q = n)
    (α : (TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{0} ℚ)) ℚ
      (𝟙_ (ModuleCat.{0} ℚ)) p) :
    ((TopCat.of M).singularCap ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
        (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom p q n h α)
        (o.fundamentalClassOver (Module.finrank_fin_fun ℝ) ℚ) =
      capFundamentalClass ℚ n M o p q h
        ((cochainModelComparison ℚ (TopCat.of M) p).inv α) := by
  subst h
  rw [capFundamentalClass_standard, cast_eq, coefficientFundamentalClass.eq_def,
    cochainModelComparison_eq_homologyMapIso]
  have hu : (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom = (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom :=
    unitors_equal
  rw [← hu]
  exact singularCapCohomologyModelComparison_bettiHcCochainIso ℚ (TopCat.of M) p q α
    (o.fundamentalClassOver (Module.finrank_fin_fun ℝ) ℚ)

end HodgeAtoms
