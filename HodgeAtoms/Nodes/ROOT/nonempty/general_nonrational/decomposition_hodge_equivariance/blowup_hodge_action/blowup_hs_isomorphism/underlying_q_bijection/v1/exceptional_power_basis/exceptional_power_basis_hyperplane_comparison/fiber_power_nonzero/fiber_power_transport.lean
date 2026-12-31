module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.top_chern_formula.flag_pullback_injective.rank_two_projective_bundle_left_inverse.child1
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.exceptional_power_basis_hyperplane_comparison.fiber_power_nonzero.cohomology_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.exceptional_power_basis_hyperplane_comparison.fiber_power_nonzero.cup_power_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.local_trivialization_power_basis.leray_hirsch_data.api

public section

open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular

namespace HodgeAtoms

/-- A homeomorphism over the base carries nonvanishing of a power of a degree-two class on a
fiber, computed in the graded cohomology ring, to nonvanishing of the restriction of the
corresponding power defined by repeated right cup product. -/
@[blueprint "exceptional_power_basis_hyperplane_comparison.fiber_power_nonzero.fiber_power_transport"]
theorem cohomologyMap_fiber_cupPower_ne_zero_of_iso
    {T T' B : TopCat.{0}} (E : T ≅ T') (π : T ⟶ B) (π' : T' ⟶ B) (hπ : E.hom ≫ π' = π)
    (p : Cohomology ℚ T 2) (p' : Cohomology ℚ T' 2) (hp : p = cohomologyMap ℚ 2 E.hom p')
    (z : B) (r : ℕ) (l : Fin (r - 1))
    (hpow :
      let F' : TopCat.{0} := TopCat.of {x : T' | π'.hom x = z}
      let H : ℕ → Type := fun k ↦
        F'.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k
      (DirectSum.of H 2 ((cochainModelComparison ℚ F' 2).hom
        (cohomologyMap ℚ 2 (TopCat.ofHom (ContinuousMap.subtypeVal {x : T' | π'.hom x = z}))
          p'))) ^ (l.val + 1) ≠ 0) :
    let pPow : ∀ t : ℕ, Cohomology ℚ T (2 * (t + 1)) :=
      fun t => Nat.rec
        (motive := fun t => Cohomology ℚ T (2 * (t + 1)))
        p
        (fun s prev => rationalCohomologyCupOnHC T (2 * (s + 1)) 2 prev p)
        t
    cohomologyMap ℚ (2 * (l.val + 1))
      (TopCat.ofHom (ContinuousMap.subtypeVal {x : T | π.hom x = z})) (pPow l.val) ≠ 0 := by
  let F : TopCat.{0} := TopCat.of {x : T | π.hom x = z}
  let F' : TopCat.{0} := TopCat.of {x : T' | π'.hom x = z}
  let i : F ⟶ T := TopCat.ofHom (ContinuousMap.subtypeVal {x : T | π.hom x = z})
  let i' : F' ⟶ T' := TopCat.ofHom (ContinuousMap.subtypeVal {x : T' | π'.hom x = z})
  have hinv : E.inv ≫ π = π' := by rw [← hπ, Iso.inv_hom_id_assoc]
  let e : F ≅ F' := {
    hom := TopCat.ofHom ⟨fun x => ⟨E.hom x.1, by
        have h := ConcreteCategory.congr_hom hπ x.1
        exact h.trans x.2⟩, by fun_prop⟩
    inv := TopCat.ofHom ⟨fun x => ⟨E.inv x.1, by
        have h := ConcreteCategory.congr_hom hinv x.1
        exact h.trans x.2⟩, by fun_prop⟩
    hom_inv_id := by
      ext x
      exact ConcreteCategory.congr_hom E.hom_inv_id x.1
    inv_hom_id := by
      ext x
      exact ConcreteCategory.congr_hom E.inv_hom_id x.1 }
  have hsq : e.inv ≫ i ≫ E.hom = i' := by
    ext x
    exact ConcreteCategory.congr_hom E.inv_hom_id x.1
  have hClass : cohomologyMap ℚ 2 e.inv (cohomologyMap ℚ 2 i p) = cohomologyMap ℚ 2 i' p' := by
    rw [hp, ← hsq, cohomologyMap_comp, cohomologyMap_comp]
    rfl
  have hQPow : localTrivRationalCohomologyPowers F' (cohomologyMap ℚ 2 i' p') l.val ≠ 0 := by
    intro h0
    apply hpow
    have h := rationalCohomologyCupOnHC_pow_comparison F' (cohomologyMap ℚ 2 i' p') l.val
    have h1 :=
      (congrArg (fun x => (cochainModelComparison ℚ F' (2 * (l.val + 1))).hom x) h0).trans
        (map_zero (cochainModelComparison ℚ F' (2 * (l.val + 1))).hom.hom)
    exact h.symm.trans ((congrArg (DirectSum.of
      (fun k : ℕ ↦ (F'.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k : Type))
        (2 * (l.val + 1))) h1).trans (map_zero _))
  simpa only [localTrivRationalCohomologyPowers_apply] using
    exceptional_power_basis_hyperplane_comparison_cohomology_transport i e r p
      (cohomologyMap ℚ 2 i' p') hClass l hQPow

end HodgeAtoms
