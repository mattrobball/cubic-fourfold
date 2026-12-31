module
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.comparison_natural.ext_pullback_compatibility.ext_pullback_cochain_pullback_map
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.comparison_natural.ext_pullback_compatibility.singular_cochain_restriction_mate
import all HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.comparison_natural.ext_pullback_compatibility.ext_pullback_cochain_pullback_map
public section
open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicTopology.Singular
namespace HodgeAtoms.SheafSingular

universe u

/-- The cochain pullback map is the canonical `mapExtendCanonicalIso` comparison followed
by the extension of the counit mate `singularCochainRestrictionMate R g` from `ℕ`-indexed
to `ℤ`-indexed complexes. -/
theorem singularCochainSheafPullbackMap_eq (R : Type u) [CommRing R]
    {Y' Z' : TopCat.{u}} (g : Y' ⟶ Z')
    [(TopCat.Sheaf.pullback AddCommGrpCat.{u} g).Additive] :
    singularCochainSheafPullbackMap R g =
      (HomologicalComplex.mapExtendCanonicalIso (TopCat.Sheaf.pullback AddCommGrpCat.{u} g)
        (singularCochainSheafComplex R Z') ComplexShape.embeddingUpNat).hom ≫
      HomologicalComplex.extendMap (singularCochainRestrictionMate R g)
        ComplexShape.embeddingUpNat := by
  rfl

end HodgeAtoms.SheafSingular
