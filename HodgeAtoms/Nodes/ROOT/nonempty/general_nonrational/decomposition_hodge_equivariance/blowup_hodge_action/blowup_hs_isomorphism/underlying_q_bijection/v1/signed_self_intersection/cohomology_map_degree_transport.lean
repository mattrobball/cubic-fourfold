module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology

public section

open CategoryTheory AlgebraicTopology.Singular


namespace HodgeAtoms

/-- Over any commutative ring `R`, a cohomology map commutes with transport along an equality of degrees. -/
@[blueprint "singular_cohomology_map_degree_transport"]
theorem singularCohomologyMap_degree_transport
    {R : Type} [CommRing R] {T₁ T₂ : TopCat} (f : T₁ ⟶ T₂) {a b : ℕ} (h : a = b)
    (x : Cohomology R T₂ a) :
    Eq.mp (congrArg (fun j => (Cohomology R T₁ j : Type)) h)
        (cohomologyMap R a f x) =
      cohomologyMap R b f
        (Eq.mp (congrArg (fun j => (Cohomology R T₂ j : Type)) h) x) := by
  cases h
  rfl

end HodgeAtoms
