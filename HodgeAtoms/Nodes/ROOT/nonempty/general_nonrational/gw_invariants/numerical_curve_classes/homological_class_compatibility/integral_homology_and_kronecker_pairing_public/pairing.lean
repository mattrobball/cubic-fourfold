module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Subdivision.AffinePrism
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.MapHomologicalComplex
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import SymplecticGeometry.AlgebraicTopology.Cohomology.IntegralKronecker
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.homologyComparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison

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




-- `ModuleCat ℤ` with its `ℤ`-linear structure as a category of modules, as in
-- `HodgeAtoms.cochainModelComparison ℤ`.
attribute [local instance 2000] ModuleCat.Algebra.instLinear

/-- The integral Kronecker pairing, additive in each variable: Tau Ceti's Kronecker map
`TopCat.singularKronecker` with coefficients `ℤ`, on HodgeConjecture's integral cohomology through
`cochainModelComparison ℤ` and on `IntegralSingularHomology` through `homologyComparison`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing.integral_pairing"]
def pairing (X : TopCat) (n : ℕ) :
    Cohomology ℤ X n →+ (IntegralSingularHomology n X →+ ℤ) where
  toFun a := (X.singularKronecker ℤ n
      ((cochainModelComparison ℤ X n).hom a)).hom.toAddMonoidHom.comp
    (homologyComparison X n).toAddMonoidHom
  map_zero' := by ext z; simp
  map_add' a b := by ext z; simp



end HodgeAtoms.IntegralKronecker
