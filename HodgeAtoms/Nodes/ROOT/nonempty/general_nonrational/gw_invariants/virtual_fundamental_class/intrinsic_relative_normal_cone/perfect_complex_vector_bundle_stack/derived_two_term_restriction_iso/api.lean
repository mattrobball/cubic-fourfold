module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.derived_two_term_restriction_iso
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.derived_two_term_restriction_iso

public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

/-- Unfolding formula for `derivedTwoTermRestrictionIso`. -/
theorem derivedTwoTermRestrictionIso_def
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (n : ℤ) {a : Arrow C} {b : Arrow D} (e : b ≅ F.mapArrow.obj a) :
    derivedTwoTermRestrictionIso F n e =
      DerivedCategory.Q.mapIso ((cochainDoubleFunctor D n).mapIso e ≪≫
        (cochainDoubleFunctor_mapComplex F n).choose.app a) ≪≫
        (F.mapDerivedCategoryFactors.app ((cochainDoubleFunctor C n).obj a)).symm := by
  unfold derivedTwoTermRestrictionIso
  rfl

/-- Explicit formula for the `.hom` component of `derivedTwoTermRestrictionIso`. -/
theorem derivedTwoTermRestrictionIso_hom
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (n : ℤ) {a : Arrow C} {b : Arrow D} (e : b ≅ F.mapArrow.obj a) :
    (derivedTwoTermRestrictionIso F n e).hom =
      DerivedCategory.Q.map (((cochainDoubleFunctor D n).mapIso e ≪≫
        (cochainDoubleFunctor_mapComplex F n).choose.app a).hom) ≫
        F.mapDerivedCategoryFactors.inv.app ((cochainDoubleFunctor C n).obj a) := by
  unfold derivedTwoTermRestrictionIso
  rfl

end HodgeAtoms
