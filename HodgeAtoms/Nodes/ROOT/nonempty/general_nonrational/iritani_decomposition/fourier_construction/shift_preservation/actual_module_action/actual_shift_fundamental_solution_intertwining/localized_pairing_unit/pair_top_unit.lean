module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.ordinary_loop_pairing.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.mixedKroneckerPairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.tau_ceti_poincare_pairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.cycle_class_hodge.component_class_hodge.poincare_dual_pushforward_pairing.cup_cap

public noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped DirectSum

namespace HodgeAtoms

set_option linter.style.haveILetI false

/-- For a smooth projective complex variety `Y`, pairing a top-degree complex singular cohomology
class with the unit by the ordinary Poincaré pairing equals evaluating it on the rational
fundamental class by the mixed Kronecker pairing. -/
theorem ordinaryPoincarePairing_integral_unit (Y : SmoothProjectiveComplexVariety)
    (a : (TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) (2 * TopologicalSpace.dim Y.over.left)) :
    ordinaryPoincarePairing Y
        (DirectSum.of (fun q : ℕ => OrdinaryPiece (ComplexPoint Y.over) q)
          (2 * TopologicalSpace.dim Y.over.left) a)
        1 =
      mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint Y.over))
        (2 * TopologicalSpace.dim Y.over.left) a
        (rationalFundamentalClass (TopologicalSpace.dim Y.over.left) Y.over) := by
  let m := TopologicalSpace.dim Y.over.left
  letI : SmoothOfRelativeDimension m Y.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
  let x : DirectSum ℕ (fun j => OrdinaryPiece (ComplexPoint Y.over) j) :=
    DirectSum.of (fun q : ℕ => OrdinaryPiece (ComplexPoint Y.over) q) (2 * m) a
  change ordinaryPoincarePairing Y x 1 =
    mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint Y.over)) (2 * m) a
      (rationalFundamentalClass m Y.over)
  calc
    ordinaryPoincarePairing Y x 1
        = tauCetiPoincarePairing m Y.over x 1 :=
          ordinaryPoincarePairing_eq_tauCeti Y x 1
    _ = integration m Y.over
          (DirectSum.lmap
            (fun n => (complexBettiCompare (TopCat.of (ComplexPoint Y.over)) n).toLinearMap)
            (x * 1)) :=
          tauCetiPoincarePairing_apply m Y.over x 1
    _ = integration m Y.over
          (DirectSum.lmap
            (fun n => (complexBettiCompare (TopCat.of (ComplexPoint Y.over)) n).toLinearMap)
            x) := by
          rw [mul_one]
    _ = integration m Y.over
          (DirectSum.lof ℂ ℕ
            (fun n => AlgebraicTopology.Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)
            (2 * m) (complexBettiCompare (TopCat.of (ComplexPoint Y.over)) (2 * m) a)) := by
          congr 1
          dsimp only [x]
          have hx : DirectSum.of (fun q : ℕ => OrdinaryPiece (ComplexPoint Y.over) q) (2 * m) a =
              DirectSum.lof ℂ ℕ (fun q : ℕ => OrdinaryPiece (ComplexPoint Y.over) q)
                (2 * m) a :=
            (DirectSum.lof_eq_of ℂ ℕ
              (fun q : ℕ => OrdinaryPiece (ComplexPoint Y.over) q) (2 * m) a).symm
          rw [hx, DirectSum.lmap_lof]
          rfl
    _ = mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint Y.over)) (2 * m) a
          (rationalFundamentalClass m Y.over) :=
          integration_lof_complexBettiCompare m Y.over a

end HodgeAtoms
