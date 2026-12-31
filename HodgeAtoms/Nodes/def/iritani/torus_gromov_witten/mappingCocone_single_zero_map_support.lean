module

public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone
public import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
public import Mathlib.Algebra.Homology.Single

public section

open CategoryTheory

namespace HodgeAtoms.Stack

/-- The mapping cocone of a map between two modules placed in degree zero is concentrated
in cohomological degrees zero and one. -/
theorem mappingCocone_single_zero_map_support
    {C : Type*} [Category* C] [Abelian C]
    {Ω M : C} (m : Ω ⟶ M) (i : ℤ) (hi0 : i ≠ 0) (hi1 : i ≠ 1) :
    Limits.IsZero ((CochainComplex.mappingCocone
      ((CochainComplex.singleFunctor C 0).map m)).X i) := by
  let φ : (CochainComplex.singleFunctor C 0).obj Ω ⟶
      (CochainComplex.singleFunctor C 0).obj M :=
    (CochainComplex.singleFunctor C 0).map m
  rw [CochainComplex.mappingCocone, CochainComplex.shiftFunctor_obj_X']
  rw [CochainComplex.mappingCone.isZero_X_iff]
  constructor
  · have hEq : i + (-1) + 1 = i := by omega
    rw [hEq]
    exact HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 Ω i hi0
  · exact HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M (i + (-1))
      (by omega)

end HodgeAtoms.Stack
