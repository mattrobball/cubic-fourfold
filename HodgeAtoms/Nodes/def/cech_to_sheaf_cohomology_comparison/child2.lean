module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Abelian.Injective.Extend
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import HodgeConjecture.Definitions.AlgebraicGeometry.Cohomology.GlobalSections
public import HodgeConjecture.Definitions.AlgebraicTopology.Sheaf.FlasqueBoundedBelow
public import HodgeConjecture.Mathlib.Algebra.Homology.MapExtend

@[expose] public section

noncomputable section

open CategoryTheory TopologicalSpace Limits HomologicalComplex

namespace HodgeAtoms

/-- The canonical identification between the natural-number-indexed and integer-indexed
cohomology of the global-sections complex of an injective resolution, induced by the
canonical extension isomorphism of `R.cocomplex` and `HomologicalComplex.extendHomologyIso`. -/
@[blueprint "def.cech_to_sheaf_cohomology_comparison.child2"]
noncomputable def cechToSheafCohomologyComparison_globalSections_homology_iso
    (X : TopCat.{0})
    {F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}}
    (R : CategoryTheory.InjectiveResolution F) (n : ℕ) :
    (((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj R.cocomplex).homology n ≅
      (TopCat.Sheaf.globalSectionsComplexInt X R.cochainComplex).homology (n : ℤ) :=
  let Γ := TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
  let K_ℕ := (Γ.mapHomologicalComplex (ComplexShape.up ℕ)).obj R.cocomplex
  let K_ℤ := TopCat.Sheaf.globalSectionsComplexInt X R.cochainComplex
  let e_complex : K_ℕ.extend ComplexShape.embeddingUpNat ≅ K_ℤ :=
    (HomologicalComplex.mapExtendCanonicalIso Γ R.cocomplex ComplexShape.embeddingUpNat).symm
  (K_ℕ.extendHomologyIso ComplexShape.embeddingUpNat (j := n) (j' := (n : ℤ)) rfl).symm ≪≫
    (HomologicalComplex.homologyFunctor AddCommGrpCat.{0} (ComplexShape.up ℤ) (n : ℤ)).mapIso
      e_complex

end HodgeAtoms

end
