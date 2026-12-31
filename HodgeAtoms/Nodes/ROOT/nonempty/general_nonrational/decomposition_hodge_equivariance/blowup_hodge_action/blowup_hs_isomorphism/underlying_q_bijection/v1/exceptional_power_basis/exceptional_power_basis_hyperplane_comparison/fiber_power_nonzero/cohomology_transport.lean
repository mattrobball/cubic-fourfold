module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.local_trivialization_power_basis.leray_hirsch_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.local_trivialization_power_basis.leray_hirsch_data.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.top_chern_formula.flag_pullback_injective.rank_two_projective_bundle_left_inverse.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.top_chern_formula.flag_pullback_injective.rank_two_projective_bundle_left_inverse.child1.api.cochain_cup_compatibility

@[expose] public section

open AlgebraicTopology AlgebraicTopology.Singular

namespace HodgeAtoms

/-- A homeomorphism that carries a restricted degree-two class to a class with a nonzero
power also makes the corresponding restricted power nonzero. -/
@[blueprint "exceptional_power_basis_hyperplane_comparison.fiber_power_nonzero.cohomology_transport"]
theorem exceptional_power_basis_hyperplane_comparison_cohomology_transport
    {T F P : TopCat.{0}} (i : F ⟶ T) (e : F ≅ P)
    (r : ℕ)
    (p : Cohomology ℚ T 2) (q : Cohomology ℚ P 2)
    (hClass : cohomologyMap ℚ 2 e.inv (cohomologyMap ℚ 2 i p) = q)
    (l : Fin (r - 1))
    (hQPow : localTrivRationalCohomologyPowers P q l.val ≠ 0) :
    cohomologyMap ℚ (2 * (l.val + 1)) i (localTrivRationalCohomologyPowers T p l.val) ≠ 0 := by
  intro h0
  obtain ⟨c, hmap, hcup⟩ := rationalCohomologyCupOnHC_tauCeti_transport
  have hnat : ∀ {A B : TopCat.{0}} (f : A ⟶ B) (m k : ℕ) (a : Cohomology ℚ B m)
      (b : Cohomology ℚ B k),
      cohomologyMap ℚ (m + k) f (rationalCohomologyCupOnHC B m k a b) =
        rationalCohomologyCupOnHC A m k (cohomologyMap ℚ m f a) (cohomologyMap ℚ k f b) := by
    intro A B f m k a b
    apply (c A (m + k)).injective
    rw [hmap, hcup, hcup, hmap, hmap]
    exact (TopCat.singularCup_naturality f ℚ
      (CategoryTheory.MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).inv
      (CategoryTheory.MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).hom m k (m + k) rfl _ _).symm
  have hpow : ∀ t : ℕ, cohomologyMap ℚ (2 * (t + 1)) e.inv
      (cohomologyMap ℚ (2 * (t + 1)) i (localTrivRationalCohomologyPowers T p t)) =
      localTrivRationalCohomologyPowers P q t := by
    simp only [localTrivRationalCohomologyPowers_apply]
    intro t
    induction t with
    | zero => exact hClass
    | succ t ih =>
      dsimp only
      change cohomologyMap ℚ (2 * (t + 1) + 2) e.inv
        (cohomologyMap ℚ (2 * (t + 1) + 2) i _) = _
      rw [hnat, hnat, ih, hClass]
  apply hQPow
  exact (hpow l.val).symm.trans ((congrArg _ h0).trans (map_zero _))

end HodgeAtoms
