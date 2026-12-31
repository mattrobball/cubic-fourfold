module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_iso
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_iso

public section

open CategoryTheory
open AlgebraicTopology.Singular

universe u

/-- The cochain comparison takes a module morphism to its underlying linear map. -/
theorem bettiHcCochainIso_hom_f_apply (R : Type u) [CommRing R] (T : TopCat.{u}) (k : ℕ)
    (v : (SingularChainComplex R T).X k ⟶ ModuleCat.of R R) :
    (bettiHcCochainIso R T).hom.f k v = v.hom := by
  rfl
