module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.tau_ceti_poincare_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.tau_ceti_poincare_pairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.cycle_class_hodge.component_class_hodge.poincare_dual_pushforward_pairing.cup_cap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.cup_at_zero.degree_zero_primary_correlators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.product_coefficients.degree_two_letters

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory

namespace HodgeAtoms

/-- Two homogeneous classes whose degrees do not add up to the real dimension pair to zero. -/
theorem tauCetiPoincarePairing_of_of_eq_zero (N : ℕ) (Y : Over (Spec (CommRingCat.of ℂ)))
    [SmoothOfRelativeDimension N Y.hom] [IsProjective Y.hom] [ConnectedSpace Y.left]
    (p q : ℕ) (h : p + q ≠ 2 * N)
    (a : (TopCat.of (ComplexPoint Y)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) p)
    (b : (TopCat.of (ComplexPoint Y)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) q) :
    tauCetiPoincarePairing N Y (DirectSum.of _ p a) (DirectSum.of _ q b) = 0 := by
  have h0 : ∀ (m : ℕ) (_ : m ≠ 2 * N) (v : (TopCat.of (ComplexPoint Y)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) m),
      integration N Y (DirectSum.lmap
        (fun n => (complexBettiCompare (TopCat.of (ComplexPoint Y)) n).toLinearMap)
        (DirectSum.of _ m v)) = 0 := by
    intro m hm v
    rw [integration_eq_mixedKroneckerPairing, DirectSum.lmap_of, DirectSum.of_eq_of_ne _ _ _ hm.symm]
    simp
  rw [tauCetiPoincarePairing_apply, DirectSum.of_mul_of]
  exact h0 (p + q) h _

/-- The Poincaré pairing with `1` on the left is that with `1` on the right. -/
theorem tauCetiPoincarePairing_one_left (N : ℕ) (Y : Over (Spec (CommRingCat.of ℂ)))
    [SmoothOfRelativeDimension N Y.hom] [IsProjective Y.hom] [ConnectedSpace Y.left]
    (z : OrdinaryCohomologyRing (ComplexPoint Y) ℂ) :
    tauCetiPoincarePairing N Y (1 : OrdinaryCohomologyRing (ComplexPoint Y) ℂ) z =
      tauCetiPoincarePairing N Y z (1 : OrdinaryCohomologyRing (ComplexPoint Y) ℂ) := by
  refine (tauCetiPoincarePairing_apply N Y _ z).trans
    (Eq.trans ?_ (tauCetiPoincarePairing_apply N Y z _).symm)
  exact congrArg (integration N Y) (congrArg _ ((one_mul z).trans (mul_one z).symm))

/-- The three-point invariant in class zero with one insertion `1` is the Poincaré pairing of the two
other insertions. -/
theorem complexDescendantCorrelator_threePoint_one (Y : SmoothProjectiveComplexVariety) (N : ℕ)
    [SmoothOfRelativeDimension N Y.structureMap] [SmoothOfRelativeDimension N Y.over.hom]
    (a b : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :
    complexDescendantCorrelator Y 3 (fun _ => 0) 0 ![a, b, 1] =
      tauCetiPoincarePairing N Y.over a b := by
  rw [complexDescendantCorrelator_zero_eq_numericalPrimaryCorrelator, tauCetiPoincarePairing_apply]
  refine ((degree_zero_primary_correlators Y N).1 a b 1).trans ?_
  exact congrArg (integration N Y.over) (congrArg _ (mul_one (a * b)))

end HodgeAtoms
