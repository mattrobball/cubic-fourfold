module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_law
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_law
public noncomputable section
open CategoryTheory
open MonoidalCategory CartesianMonoidalCategory

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory TensorProduct Classical

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Laur" => LaurentPolynomial ℂ

/-- The stage law unfolds to its homogeneous testing formula. -/
theorem bigJFixed_stage_law_eq {n s b : ℕ} {Y B : TopCat}
    (D : FiniteBorelDescendantStage PUnit.{1} n s b Y B)
    (x : Fin n → OrdinaryCohomologyRing Y ℂ)
    (X : AffineEquivariantDMStack ℂ 1) (hX : Nonempty (GeometricPoint X.toStackOver.X))
    (Φ : equivariantChowTotalModule X →+ OrdinaryCohomologyRing B ℂ) :
    bigJFixed_stage_law D x X hX Φ =
      ∀ (j : ℤ) (hc : X.toStackOver.chowDimension - j < (↑(s + 1) : ℤ)),
      let a := mkStandardStablePair (k := ℂ) (r := 1) j X.toStackOver.chowDimension (s + 1) hc
      a.mixed (stackActionQuotientForget _ X.stack X.action) = D.M PUnit.unit →
      ∀ (t : ℕ), j + a.pair.dimension - 1 = (t : ℤ) →
      ∀ (u : EquivariantChowGroup X j) (z : rationalChowGroup (D.M PUnit.unit).X (t : ℤ)),
      HEq (equivariantChowEval X j hX a u) z →
      Φ (DirectSum.lof ℚ ℤ (fun i => EquivariantChowGroup X i) j u) =
        bigJFixed_mixed_integral D x t z := by rfl

/-- The shifted test unfolds to its stage evaluation identity. -/
theorem bigJFixed_shifted_test_eq (s t : ℕ) (term : Laur)
    (v : OrdinaryCohomologyRing (borelApproximation PUnit.{1} s) ℂ) :
    bigJFixed_shifted_test s t term v =
      (borelStageRestriction PUnit.{1} s (Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ)
        (LaurentPolynomial.trunc (LaurentPolynomial.T t * term))) =
      borelStageRestriction PUnit.{1} s (Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ)
        (Polynomial.X ^ t)) * v) := by rfl

end HodgeAtoms
