module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products
import Mathlib.Topology.Sheaves.Presheaf

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum

namespace HodgeAtoms

/-- The degree `r` comparison from Tau Ceti's complex singular cohomology of `T` to
HodgeConjecture's: the inverse of `cochainModelComparison`. -/
@[blueprint "HodgeAtoms.complexBettiCompare"]
noncomputable def complexBettiCompare (T : TopCat.{0}) (r : ℕ) :
    ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r) ≃ₗ[ℂ]
      Singular.Cohomology ℂ T r :=
  (cochainModelComparison ℂ T r).symm.toLinearEquiv




end HodgeAtoms
