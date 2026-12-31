module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
import all HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison

public section

open CategoryTheory AlgebraicTopology.Singular

namespace HodgeAtoms

/-- The rational cochain model comparison commutes with pullback. -/
@[blueprint "HodgeAtoms.rationalCochainModelComparison_naturality"]
theorem rationalCochainModelComparison_naturality {X Y : TopCat.{0}} (n : ℕ) (f : X ⟶ Y)
    (a : Cohomology ℚ Y n) :
    (cochainModelComparison ℚ X n).hom (cohomologyMap ℚ n f a) =
      TopCat.singularCohomologyMap f n ((cochainModelComparison ℚ Y n).hom a) := by
  let E (T : TopCat.{0}) := (bettiHcCochainIso ℚ T).symm
  have hsq : singularCochainComplexMap ℚ f ≫ (E X).hom =
      (E Y).hom ≫ TopCat.singularCochainComplexMap f := by
    ext
    rfl
  change ((HomologicalComplex.homologyMap (singularCochainComplexMap ℚ f) n) ≫
      HomologicalComplex.homologyMap (E X).hom n) a =
    (HomologicalComplex.homologyMap (E Y).hom n ≫
      HomologicalComplex.homologyMap (TopCat.singularCochainComplexMap f) n) a
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp, hsq]

end HodgeAtoms
