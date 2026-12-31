module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison

/-!
# Naturality of the comparison of integral singular cohomology models

The comparison `HodgeAtoms.cochainModelComparison ℤ` between HodgeConjecture's
`AlgebraicTopology.Singular.Cohomology ℤ` and Tau Ceti's `TopCat.singularCohomology` with
coefficients `ℤ` commutes with pullback along continuous maps: HodgeConjecture's
`cohomologyMap ℤ n f` corresponds to Tau Ceti's `TopCat.singularCohomologyMap f n`.
-/

@[expose] public section

open CategoryTheory AlgebraicTopology.Singular

attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- The integral specialization of `cochainModelComparison` commutes with pullback along a
continuous map between spaces in universe 0. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.naturality"]
theorem integralCochainModelComparison_naturality {X Y : TopCat.{0}} (n : ℕ) (f : X ⟶ Y)
    (a : Cohomology ℤ Y n) :
    (cochainModelComparison ℤ X n).hom (cohomologyMap ℤ n f a) =
      TopCat.singularCohomologyMap f n ((cochainModelComparison ℤ Y n).hom a) := by
  let E (T : TopCat.{0}) := (bettiHcCochainIso ℤ T).symm
  have hsq : singularCochainComplexMap ℤ f ≫ (E X).hom =
      (E Y).hom ≫ TopCat.singularCochainComplexMap f := by
    ext; rfl
  change ((HomologicalComplex.homologyMap (singularCochainComplexMap ℤ f) n) ≫
    HomologicalComplex.homologyMap (E X).hom n) a =
    (HomologicalComplex.homologyMap (E Y).hom n ≫
      HomologicalComplex.homologyMap (TopCat.singularCochainComplexMap f) n) a
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp, hsq]

end HodgeAtoms
