module

public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.mappingCocone_single_zero_map_support

public section

open CategoryTheory Limits

namespace HodgeAtoms.Stack

/-- In degree zero, the mapping cocone of a map between modules placed in degree zero is the
source module. -/
theorem mappingCocone_single_zero_map_X_zero_iso
    {C : Type*} [Category* C] [Abelian C]
    {Ω M : C} (m : Ω ⟶ M) :
    Nonempty (((CochainComplex.mappingCocone
      ((CochainComplex.singleFunctor C 0).map m)).X 0) ≅ Ω) := by
  let φ : (CochainComplex.singleFunctor C 0).obj Ω ⟶
      (CochainComplex.singleFunctor C 0).obj M :=
    (CochainComplex.singleFunctor C 0).map m
  let eShift : (CochainComplex.mappingCocone φ).X 0 ≅
      (CochainComplex.mappingCone φ).X (-1) := by
    rw [CochainComplex.mappingCocone, CochainComplex.shiftFunctor_obj_X']
    exact Iso.refl _
  let eBip : (CochainComplex.mappingCone φ).X (-1) ≅
      ((CochainComplex.singleFunctor C 0).obj Ω).X 0 ⊞
        ((CochainComplex.singleFunctor C 0).obj M).X (-1) :=
    HomologicalComplex.homotopyCofiber.XIsoBiprod φ (-1) 0 (by simp [ComplexShape.up])
  let hM : IsZero (((CochainComplex.singleFunctor C 0).obj M).X (-1)) :=
    HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M (-1) (by norm_num)
  let eTerm : ((CochainComplex.singleFunctor C 0).obj Ω).X 0 ≅ Ω :=
    HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 Ω 0 rfl
  exact ⟨eShift ≪≫ eBip ≪≫ (CategoryTheory.Limits.isoBiprodZero hM).symm ≪≫ eTerm⟩

/-- In degree one, the mapping cocone of a map between modules placed in degree zero is the
target module. -/
theorem mappingCocone_single_zero_map_X_one_iso
    {C : Type*} [Category* C] [Abelian C]
    {Ω M : C} (m : Ω ⟶ M) :
    Nonempty (((CochainComplex.mappingCocone
      ((CochainComplex.singleFunctor C 0).map m)).X 1) ≅ M) := by
  let φ : (CochainComplex.singleFunctor C 0).obj Ω ⟶
      (CochainComplex.singleFunctor C 0).obj M :=
    (CochainComplex.singleFunctor C 0).map m
  let eShift : (CochainComplex.mappingCocone φ).X 1 ≅
      (CochainComplex.mappingCone φ).X 0 := by
    rw [CochainComplex.mappingCocone, CochainComplex.shiftFunctor_obj_X']
    have h : (1 : ℤ) + (-1) = 0 := by norm_num
    rw [h]
  let eBip : (CochainComplex.mappingCone φ).X 0 ≅
      ((CochainComplex.singleFunctor C 0).obj Ω).X 1 ⊞
        ((CochainComplex.singleFunctor C 0).obj M).X 0 :=
    HomologicalComplex.homotopyCofiber.XIsoBiprod φ 0 1 rfl
  let hΩ : IsZero (((CochainComplex.singleFunctor C 0).obj Ω).X 1) :=
    HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 Ω 1 (by norm_num)
  let eTerm : ((CochainComplex.singleFunctor C 0).obj M).X 0 ≅ M :=
    HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 M 0 rfl
  exact ⟨eShift ≪≫ eBip ≪≫ (CategoryTheory.Limits.isoZeroBiprod hΩ).symm ≪≫ eTerm⟩

end HodgeAtoms.Stack
