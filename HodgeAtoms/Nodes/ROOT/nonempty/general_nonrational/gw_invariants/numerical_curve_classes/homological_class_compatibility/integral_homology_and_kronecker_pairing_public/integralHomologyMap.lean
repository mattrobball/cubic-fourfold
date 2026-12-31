module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Subdivision.AffinePrism
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.MapHomologicalComplex
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import SymplecticGeometry.AlgebraicTopology.Cohomology.IntegralKronecker

/-!
# Integral singular homology and the Kronecker pairing

HodgeConjecture supplies the singular chains, cohomology and pullback. Mathlib's
natural comparison for singular chains and the functor forgetting integer scalars
identifies `IntegralSingularHomology` with `Singular.Homology ℤ`. The integral pairing itself is
Tau Ceti's Kronecker map `TopCat.singularKronecker`, read on HodgeConjecture's integral cohomology
through `HodgeAtoms.cochainModelComparison ℤ`. The resulting pairing retains integral
coefficients and asserts no perfectness or Poincaré duality.
-/

public noncomputable section

open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular

namespace HodgeAtoms.IntegralKronecker


/-- Pushforward on exactly the integral singular homology named in the contract. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing.homology_pushforward"]
def integralHomologyMap {X Y : TopCat} (n : ℕ) (f : X ⟶ Y) :
    IntegralSingularHomology n X →+ IntegralSingularHomology n Y :=
  (((singularHomologyFunctor AddCommGrpCat n).obj (AddCommGrpCat.of ℤ)).map f).hom


-- `ModuleCat ℤ` with its `ℤ`-linear structure as a category of modules, as in
-- `HodgeAtoms.cochainModelComparison ℤ`.




end HodgeAtoms.IntegralKronecker
