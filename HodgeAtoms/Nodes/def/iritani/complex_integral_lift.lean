module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv
public import HodgeAtoms.Nodes.def.singular_cohomology_coefficient_change
public import Mathlib.Analysis.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.coefficient_naturality

import TauCeti.CategoryTheory.Linear.Int

public section

open CategoryTheory

namespace HodgeAtoms

attribute [local instance 2000] ModuleCat.Algebra.instLinear

/-- Lift a complexified class by complexifying a given integral lift. -/
theorem complex_lift_of_integral_lift {X B : TopCat.{0}} (i : X ⟶ B)
    (z : X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)
    (L : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ))
    (c : @TopCat.singularCohomology (ModuleCat.{0} ℤ) _ _ _ (ModuleCat.of ℤ ℤ) ℤ _
      L (ModuleCat.of ℤ ℤ) B 2)
    (hc : HEq ((@TopCat.singularCohomologyMap (ModuleCat.{0} ℤ) _ _ _
      (ModuleCat.of ℤ ℤ) ℤ _ L (ModuleCat.of ℤ ℤ) _ _ i 2).hom c)
      (singularCohomologyULiftEquiv ℤ X 2 z)) :
    ∃ a : B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2,
      TopCat.singularCohomologyMap i 2 a =
        singularCohomologyULiftEquiv ℂ X 2
          (((singularCoefficientChange (Int.castRingHom ℂ) X).1.2 2) z) := by
  -- Compare linear structures before applying coefficient naturality. Otherwise
  -- the kernel compares the entire singular cochain functors at the two instances.
  obtain rfl : L = ModuleCat.instLinear := Subsingleton.elim _ _
  let ψ := Int.castRingHom ℂ
  refine ⟨coefficientMap ψ B 2 c, ?_⟩
  refine (singularCohomologyMap_coefficientMap ψ i 2 c).trans ?_
  refine (congrArg (coefficientMap ψ X 2) (eq_of_heq hc)).trans ?_
  rw [coefficientMap_apply, LinearEquiv.symm_apply_apply]

end HodgeAtoms
