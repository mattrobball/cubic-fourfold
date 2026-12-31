module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.Cohomology.GlobalSections

public section

open CategoryTheory AlgebraicTopology.Singular

namespace HodgeAtoms.TwistInvariance

universe u

/-- The ordinary top-open equivalence is induced by the cochain comparisons and forgetting
scalars. -/
@[blueprint "betti_constant_sheaf_complexification_equiv.coefficient_map_compatibility.raw_to_betti.ordinary_equiv_factorization"]
theorem ordinarySingularCohomologyEquivGlobalRaw_factorization
    (R : Type u) [CommRing R] (T : TopCat.{u}) (n : ℕ) :
    let F := forget₂ (ModuleCat R) AddCommGrpCat
    let A := (TopOpenSingularChainComplex R T).linearDualCochainComplex
    ordinarySingularCohomologyEquivGlobalRaw R T n =
      ((F.mapIso (HomologicalComplex.homologyMapIso (singularCochainComplexIsoTopOpen R T) n)
        ).addCommGroupIsoToAddEquiv.trans ((A.sc n).mapHomologyIso F).symm.addCommGroupIsoToAddEquiv
      ).trans (HomologicalComplex.homologyMapIso
        (globalRawSingularCochainComplexIso R T) n).symm.addCommGroupIsoToAddEquiv := by
  intro F A
  apply AddEquiv.ext
  intro x
  simp only [ordinarySingularCohomologyEquivGlobalRaw.eq_def,
    topOpenForgottenSingularCochainHomologyIso.eq_def, AddEquiv.trans_apply, F, A]
  rfl

end HodgeAtoms.TwistInvariance
