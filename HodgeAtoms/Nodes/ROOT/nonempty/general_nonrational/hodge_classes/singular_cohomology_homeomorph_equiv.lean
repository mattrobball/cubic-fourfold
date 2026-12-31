module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import Mathlib.Basic.Complex.Basic

public section

open CategoryTheory

namespace HodgeAtoms

/-- Singular cohomology with plain complex coefficients is functorial under
isomorphisms of topological spaces. -/
@[blueprint "singular_cohomology_homeomorph_equiv"]
noncomputable def singularCohomologyHomeomorphEquiv {X Y : TopCat.{0}} (i : X ≅ Y) (k : ℕ) :
    (X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k) ≃ₗ[ℂ]
      (Y.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k) :=
  ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k).mapIso
    i.symm.op).toLinearEquiv

end HodgeAtoms
