module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.chosen_witness_transport_eq
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexPointULiftToBetti
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.canonical_poincare_pairing

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct Classical

namespace HodgeAtoms

/-- The first basis in `quantumPoincareBasis` is the rational basis transported through
the canonical Betti coefficient comparisons. -/
theorem quantumPoincareBasis_fst_apply (Y : SmoothProjectiveComplexVariety)
    {J : Type} [Fintype J] [DecidableEq J]
    (φ : Module.Basis J ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)) (i : J) :
    let T := TopCat.of Y.analyticPoint
    let liftRational := DirectSum.congrLinearEquiv fun k : ℕ =>
      let rawToTauCeti :=
        (HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) k).mapIso
          (bettiHcCochainIso ℚ T).symm
      rawToTauCeti.toLinearEquiv.trans
        (actualComplexPointSingularCohomologyULiftIso Y.over ℚ k).symm.toLinearEquiv
    (quantumPoincareBasis Y φ).1 i =
      complexPointULiftToBetti Y.over
        ((smoothProjectiveTotalBettiCoefficientComparison Y.over).1
          ((1 : ℂ) ⊗ₜ[ℚ] liftRational (φ i))) := by
  intro T liftRational
  have hunlift : complexPointULiftToBetti Y.over = _ :=
    congrArg DirectSum.congrLinearEquiv (funext fun n : ℕ =>
      congrArg (fun e => (actualComplexPointSingularCohomologyULiftIso Y.over ℂ n).toLinearEquiv.trans e)
        (complexBettiCompare_eq_choose T n))
  have hlift : liftRational = _ :=
    congrArg DirectSum.congrLinearEquiv (funext fun n : ℕ =>
      congrArg (fun (e : ↥(T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n)
          ≃ₗ[ℚ] Singular.Cohomology ℚ T n) =>
        e.symm.trans (actualComplexPointSingularCohomologyULiftIso Y.over ℚ n).toLinearEquiv.symm)
        (LinearEquiv.ext (chosenWitnessTransportEq T n)).symm)
  rw [hunlift, hlift]
  unfold quantumPoincareBasis
  simp only [Module.Basis.map_apply, Module.Basis.baseChange_apply]
  rfl

/-- The pairing component of `quantumPoincareBasis` is the canonical Poincaré pairing. -/
theorem quantumPoincareBasis_snd (Y : SmoothProjectiveComplexVariety)
    {J : Type} [Fintype J] [DecidableEq J]
    (φ : Module.Basis J ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)) :
    (quantumPoincareBasis Y φ).2.2 = (canonicalPoincarePairing Y).1 := by
  rw [quantumPoincareBasis.eq_def, canonicalPoincarePairing.eq_def]

end HodgeAtoms
