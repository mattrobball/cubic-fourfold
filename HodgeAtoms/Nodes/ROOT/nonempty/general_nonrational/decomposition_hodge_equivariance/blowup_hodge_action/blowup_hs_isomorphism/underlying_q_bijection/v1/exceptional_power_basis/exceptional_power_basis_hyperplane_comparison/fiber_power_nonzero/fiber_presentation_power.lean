module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild1
public import Mathlib.RingTheory.GradedAlgebra.AlgHom
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.RingTheory.GradedAlgebra.DirectSum
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.exceptional_power_basis_hyperplane_comparison.fiber_power_nonzero.power_basis_nonzero
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGAlgebra

public section

open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular

namespace HodgeAtoms

/-- If the rational cohomology ring of a subspace is presented as `ℚ[t]/(t^r)` by the restriction of a
class, and the powers of that restriction form a basis, then each of these powers is nonzero. -/
@[blueprint "exceptional_power_basis_hyperplane_comparison.fiber_power_nonzero.fiber_presentation_power"]
theorem fiber_pow_ne_zero_of_presentation (T : TopCat.{0}) (q : T → Prop)
    (c : Cohomology ℤ T 2) (r : ℕ)
    (h :
      let Dz : TopCat.{0} := TopCat.of {x : T | q x}
      let iz : Dz ⟶ T := TopCat.ofHom (ContinuousMap.subtypeVal {x : T | q x})
      let pz : Dz.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
          (M := ModuleCat.of ℚ ℚ) iz 2).hom
          ((integralCoefficientMap T 2).hom ((cochainModelComparison ℤ T 2).hom c))
      let H : ℕ → Type := fun k ↦
        Dz.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k
      let w : Unit → ℕ := fun _ ↦ 2
      letI : GradedAlgebra (MvPolynomial.weightedHomogeneousSubmodule ℚ w) :=
        MvPolynomial.weightedGradedAlgebra ℚ w
      let I : HomogeneousIdeal (MvPolynomial.weightedHomogeneousSubmodule ℚ w) :=
        ⟨Ideal.span {(MvPolynomial.X () : MvPolynomial Unit ℚ) ^ r},
          Ideal.isHomogeneous_span_singleton _ ⟨r • 2, by
            rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
            exact (MvPolynomial.isWeightedHomogeneous_X ℚ w ()).pow r⟩⟩
      letI : GradedAlgebra I.quotientGrading :=
        TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece _ _ I.isHomogeneous
      (∃ φ : I.quotientGrading →ₐᵍ[ℚ] DirectSum.summand ℚ H,
        φ (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X ())) = DirectSum.of H 2 pz ∧
        Function.Bijective φ) ∧
      (∃ b : Module.Basis (Fin r) ℚ (DirectSum ℕ H),
        ∀ k : Fin r,
          b k = (DirectSum.of H 2 pz) ^ k.val ∧
      b k ∈ DirectSum.summand ℚ H (2 * k.val))) (a : ℕ) (ha : a < r) :
    let F' : TopCat.{0} := TopCat.of {x : T | q x}
    let H : ℕ → Type := fun k ↦
      F'.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k
    (DirectSum.of H 2 ((cochainModelComparison ℚ F' 2).hom
      (cohomologyMap ℚ 2 (TopCat.ofHom (ContinuousMap.subtypeVal {x : T | q x}))
        (integralToRationalCohomology T 2 c)))) ^ a ≠ 0 := by
  obtain ⟨-, b, hb⟩ := h
  exact power_ne_zero_of_fiber_power_basis T q c r ⟨b, fun k => (hb k).1⟩ a ha

end HodgeAtoms
