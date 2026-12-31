module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_comparison
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology

@[expose] public section

open CategoryTheory

/-- The rational cup product on HodgeConjecture's singular cohomology with ℚ coefficients,
obtained by transporting the Tau Ceti Alexander–Whitney cup product along the canonical
cochain comparison `betti_hc_cochain_comparison`. For `X : TopCat`, degrees `p q`, and classes
`a ∈ H^p(X;ℚ)`, `b ∈ H^q(X;ℚ)`, `a ∪ b` is the image under the comparison of the Tau Ceti cup
of the transported classes. This is the rational `∪` in the projective-bundle identity, with
bilinearity, associativity, unit and naturality inherited from `TopCat.singularCup`. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.top_chern_formula.flag_pullback_injective.rank_two_projective_bundle_left_inverse.child1"]
noncomputable def HodgeAtoms.rationalCohomologyCupOnHC
    (X : TopCat.{0}) (p q : ℕ) :
    AlgebraicTopology.Singular.Cohomology ℚ X p →
      AlgebraicTopology.Singular.Cohomology ℚ X q →
        AlgebraicTopology.Singular.Cohomology ℚ X (p + q) := by
  classical
  let c := Classical.choose (betti_hc_cochain_comparison ℚ)
  let e : ∀ j : ℕ,
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) j).obj
        (Opposite.op X) ≃ₗ[ℚ] AlgebraicTopology.Singular.Cohomology ℚ X j :=
    fun j =>
      ((Iso.refl _).trans
        ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) j).mapIso
          (c X))).toLinearEquiv
  exact fun a b =>
    (e (p + q)).toFun
      (X.singularCup ℚ
        (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).inv
        (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).hom p q (p + q) rfl
        ((e p).symm.toFun a) ((e q).symm.toFun b))
