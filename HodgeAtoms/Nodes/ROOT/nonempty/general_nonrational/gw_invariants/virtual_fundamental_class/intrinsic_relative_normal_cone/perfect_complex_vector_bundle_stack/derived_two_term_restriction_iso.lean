module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor_map_complex
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

/-- An isomorphism to the image of an arrow under an exact functor induces the
corresponding isomorphism of two-term complexes in the derived category. -/
@[blueprint "derived_two_term_restriction_iso"]
def derivedTwoTermRestrictionIso
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (n : ℤ) {a : Arrow C} {b : Arrow D} (e : b ≅ F.mapArrow.obj a) :
    DerivedCategory.Q.obj ((cochainDoubleFunctor D n).obj b) ≅
      F.mapDerivedCategory.obj (DerivedCategory.Q.obj ((cochainDoubleFunctor C n).obj a)) :=
  DerivedCategory.Q.mapIso ((cochainDoubleFunctor D n).mapIso e ≪≫
    (cochainDoubleFunctor_mapComplex F n).choose.app a) ≪≫
    (F.mapDerivedCategoryFactors.app ((cochainDoubleFunctor C n).obj a)).symm

end HodgeAtoms
