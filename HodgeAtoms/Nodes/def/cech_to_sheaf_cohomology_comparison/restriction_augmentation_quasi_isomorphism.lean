module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.cech_to_sheaf_cohomology_comparison.restriction_augmentation_quasi_isomorphism.restriction_augmentation
import HodgeAtoms.Nodes.def.cech_to_sheaf_cohomology_comparison.restriction_augmentation_quasi_isomorphism.row_exactness
import HodgeAtoms.Nodes.def.cech_to_sheaf_cohomology_comparison.restriction_augmentation_quasi_isomorphism.total_comparison
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution


@[expose] public section

open CategoryTheory TopologicalSpace

universe u v w

attribute [local instance] CategoryTheory.Limits.hasZeroObject_of_hasTerminal_object

namespace HodgeAtoms

/-- For any open cover and injective resolution, the Čech restriction augmentation
induces an isomorphism on homology in every degree. -/
@[blueprint "def.cech_to_sheaf_cohomology_comparison.restriction_augmentation_quasi_isomorphism"]
theorem restrictionAugmentationQuasiIsomorphism
    (X : TopCat.{u}) (A : Type v) (U : A → Opens X)
    (_hU : IsOpenCover U)
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{max v w})
    (R : InjectiveResolution F) (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap (restrictionAugmentation X A U R.cocomplex) n) := by
  apply restrictionAugmentationHomologyIsoOfRows X A U R.cocomplex
  intro q
  let : Injective (R.cocomplex.X q) := R.injective q
  exact injectiveSheafCechAugmentationQuasiIso X A U _hU (R.cocomplex.X q)

end HodgeAtoms
