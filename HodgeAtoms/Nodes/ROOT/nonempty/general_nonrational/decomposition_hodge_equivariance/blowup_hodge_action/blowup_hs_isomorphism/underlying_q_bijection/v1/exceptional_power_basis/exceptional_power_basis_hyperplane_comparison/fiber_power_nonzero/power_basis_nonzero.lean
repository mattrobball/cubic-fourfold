module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild1
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild1.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api.rational_naturality
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring

public section

open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular

namespace HodgeAtoms

/-- If the powers of the restriction of a rational class to a subspace form a basis of the
cohomology of that subspace, then each of these powers is nonzero. -/
@[blueprint "exceptional_power_basis_hyperplane_comparison.fiber_power_nonzero.power_basis_nonzero"]
theorem power_ne_zero_of_fiber_power_basis (T : TopCat.{0}) (q : T → Prop)
    (c : Cohomology ℤ T 2) (r : ℕ)
    (h :
      let F : TopCat.{0} := TopCat.of {x : T // q x}
      let iz : F ⟶ T := TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩
      let pz : F.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
          (M := ModuleCat.of ℚ ℚ) iz 2).hom
          ((integralCoefficientMap T 2).hom ((cochainModelComparison ℤ T 2).hom c))
      let H : ℕ → Type := fun k ↦
        F.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k
      ∃ b : Module.Basis (Fin r) ℚ (DirectSum ℕ H), ∀ k : Fin r,
        b k = (DirectSum.of H 2 pz) ^ k.val) (a : ℕ) (ha : a < r) :
    let F' : TopCat.{0} := TopCat.of {x : T | q x}
    let H : ℕ → Type := fun k ↦
      F'.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k
    (DirectSum.of H 2 ((cochainModelComparison ℚ F' 2).hom
      (cohomologyMap ℚ 2 (TopCat.ofHom (ContinuousMap.subtypeVal {x : T | q x}))
        (integralToRationalCohomology T 2 c)))) ^ a ≠ 0 := by
  intro F' H
  obtain ⟨b, hb⟩ := h
  have hne := b.ne_zero ⟨a, ha⟩
  rw [hb ⟨a, ha⟩] at hne
  have hcls : ∀ (T F : TopCat.{0}) (j : F ⟶ T) (c : Cohomology ℤ T 2),
      (cochainModelComparison ℚ F 2).hom
        (cohomologyMap ℚ 2 j (integralToRationalCohomology T 2 c)) =
      TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ) j 2
        ((integralCoefficientMap T 2).hom ((cochainModelComparison ℤ T 2).hom c)) := by
    intro T F j c
    have hc : (cochainModelComparison ℚ T 2).hom (integralToRationalCohomology T 2 c) =
        (integralCoefficientMap T 2).hom ((cochainModelComparison ℤ T 2).hom c) :=
      (congrArg (fun x => (cochainModelComparison ℚ T 2).hom x)
        (integralToRationalCohomology_apply T 2 c)).trans
        (Iso.inv_hom_id_apply (cochainModelComparison ℚ T 2) _)
    exact (rationalCochainModelComparison_naturality 2 j _).trans
      (congrArg (fun x => TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
        (M := ModuleCat.of ℚ ℚ) j 2 x) hc)
  rw [hcls]
  exact hne

end HodgeAtoms
