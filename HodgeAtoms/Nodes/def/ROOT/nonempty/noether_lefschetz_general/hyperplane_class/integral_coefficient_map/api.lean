module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
import all HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map

/-! API for `integralCoefficientMap`: it is the homology map of the cochain-level change of
coefficients, followed by the identification of homology with restricted scalars. -/

public section

open CategoryTheory

attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

/-- `integralCoefficientMap T k` is the degree-`k` homology map of the cochain map
`ULift`-comparison, change of coefficients along `ℤ → ℚ`, `ULift`-comparison, followed by
the comparison of homology with restriction of scalars. -/
@[blueprint "HodgeAtoms.integralCoefficientMap_eq"]
theorem integralCoefficientMap_eq (T : TopCat.{0}) (k : ℕ) :
    integralCoefficientMap T k =
      HomologicalComplex.homologyMap
        ((singularCochainULiftIso ℤ T).1.inv ≫
          (singularCoefficientChange.{0} (Int.castRingHom ℚ) T).1.1 ≫
            ((ModuleCat.restrictScalars.{0} (Int.castRingHom ℚ)).mapHomologicalComplex
              (ComplexShape.up ℕ)).map (singularCochainULiftIso ℚ T).1.hom) k ≫
        (((T.singularCochainComplex (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)).sc k).mapHomologyIso
          (ModuleCat.restrictScalars.{0} (Int.castRingHom ℚ))).hom := by
  unfold integralCoefficientMap
  with_reducible rfl

end HodgeAtoms
