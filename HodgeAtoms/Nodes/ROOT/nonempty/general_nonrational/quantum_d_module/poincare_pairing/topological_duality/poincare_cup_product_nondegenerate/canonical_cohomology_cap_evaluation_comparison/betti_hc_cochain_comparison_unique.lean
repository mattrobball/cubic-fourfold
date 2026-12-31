module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_iso
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import TauCeti.AlgebraicTopology.Cohomology.Basic

@[expose] public section

open CategoryTheory

universe u

/-- Every cochain comparison at a space `T` that acts as the identity on cochains equals the
constructed comparison `bettiHcCochainIso K T`. Hence any witness of
`betti_hc_cochain_comparison` yields the same comparison at each `T`. -/
@[blueprint "betti_hc_cochain_comparison_unique"]
theorem betti_hc_cochain_comparison_unique (K : Type u) [Field K] (T : TopCat.{u})
    (c : TopCat.singularCochainComplex (ModuleCat.of K K) K (ModuleCat.of K K) T ≅
        AlgebraicTopology.Singular.SingularCochainComplex K T)
    (hc : ∀ (j : ℕ)
      (φ : (TopCat.singularCochainComplex (ModuleCat.of K K) K (ModuleCat.of K K) T).X j),
      c.hom.f j φ = φ.hom) :
    c = bettiHcCochainIso K T := by
  apply Iso.ext
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  exact hc n φ
