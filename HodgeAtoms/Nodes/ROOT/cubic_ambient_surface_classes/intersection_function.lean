module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.rational_integration
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Analysis.CStarAlgebra.Classes
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Kronecker
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class
import TauCeti.AlgebraicGeometry.Chow.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry.Chow
open AlgebraicTopology.Singular

namespace HodgeAtoms

/-- The rational intersection number of two `H⁴` classes on a smooth connected
projective complex fourfold, as TauCeti's cup pairing against the rational
fundamental class. -/
@[blueprint "cubic_fiber_intersection_function"]
noncomputable def fourfoldIntersection
    (Y : Over (Spec (CommRingCat.of ℂ)))
    [Smooth Y.hom] [SmoothOfRelativeDimension 4 Y.hom] [IsProjective Y.hom]
    [ConnectedSpace Y.left] :
    (TopCat.of (ComplexPoint Y)).singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 4 → (TopCat.of (ComplexPoint Y)).singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 4 → ℚ :=
  let T : TopCat := TopCat.of (ComplexPoint Y)
  let R : ModuleCat ℚ := ModuleCat.of ℚ ℚ
  fun (v w : T.singularCohomology R ℚ R 4) =>
    T.singularCupPairing ℚ (p := 4) (q := 4) (n := 8) rfl
      (HodgeAtoms.rationalFundamentalClass 4 Y) v w

end HodgeAtoms
