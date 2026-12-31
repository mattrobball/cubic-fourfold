module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.derived_two_term_restriction_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.derived_two_term_restriction_iso.api

public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

/-- The chosen isomorphism of `cochainDoubleFunctor_mapComplex` agrees with
`cochainDoubleFunctorMapComplexIso`. -/
theorem cochainDoubleFunctor_mapComplex_choose_eq
    {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C] [HasZeroMorphisms D]
    [HasZeroObject C] [HasZeroObject D] (F : C ⥤ D) [F.PreservesZeroMorphisms] (n : ℤ)
    (a : Arrow C) :
    ((cochainDoubleFunctor_mapComplex F n).choose.hom.app a) =
      (cochainDoubleFunctorMapComplexIso F n).hom.app a := by
  let h : (ComplexShape.up ℤ).Rel n (n + 1) := rfl
  apply HomologicalComplex.from_double_hom_ext (hi₀₁ := h)
  · exact ((cochainDoubleFunctor_mapComplex F n).choose_spec a).1.trans
      (cochainDoubleFunctorMapComplexIso_spec F n a).1.symm
  · exact ((cochainDoubleFunctor_mapComplex F n).choose_spec a).2.trans
      (cochainDoubleFunctorMapComplexIso_spec F n a).2.symm

/-- Explicit formula for the forward morphism of `derivedTwoTermRestrictionIso`
using `cochainDoubleFunctorMapComplexIso`. -/
theorem derivedTwoTermRestrictionIso_hom_eq
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (n : ℤ) {a : Arrow C} {b : Arrow D} (e : b ≅ F.mapArrow.obj a) :
    (derivedTwoTermRestrictionIso F n e).hom =
      DerivedCategory.Q.map (((cochainDoubleFunctor D n).mapIso e ≪≫
        (cochainDoubleFunctorMapComplexIso F n).app a).hom) ≫
        F.mapDerivedCategoryFactors.inv.app ((cochainDoubleFunctor C n).obj a) := by
  have hcomp : (cochainDoubleFunctor_mapComplex F n).choose.app a =
      (cochainDoubleFunctorMapComplexIso F n).app a := by
    apply Iso.ext
    rw [Iso.app_hom, Iso.app_hom]
    exact cochainDoubleFunctor_mapComplex_choose_eq F n a
  rw [HodgeAtoms.derivedTwoTermRestrictionIso_hom, hcomp]

/-- Explicit formula for the inverse morphism of `derivedTwoTermRestrictionIso`
using `cochainDoubleFunctorMapComplexIso`. -/
theorem derivedTwoTermRestrictionIso_inv_eq
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (n : ℤ) {a : Arrow C} {b : Arrow D} (e : b ≅ F.mapArrow.obj a) :
    (derivedTwoTermRestrictionIso F n e).inv =
      F.mapDerivedCategoryFactors.hom.app ((cochainDoubleFunctor C n).obj a) ≫
        DerivedCategory.Q.map (((cochainDoubleFunctor D n).mapIso e ≪≫
          (cochainDoubleFunctorMapComplexIso F n).app a).inv) := by
  have hcomp : (cochainDoubleFunctor_mapComplex F n).choose.app a =
      (cochainDoubleFunctorMapComplexIso F n).app a := by
    apply Iso.ext
    rw [Iso.app_hom, Iso.app_hom]
    exact cochainDoubleFunctor_mapComplex_choose_eq F n a
  rw [HodgeAtoms.derivedTwoTermRestrictionIso_def, hcomp]
  simp only [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Iso.app_hom]

end HodgeAtoms
