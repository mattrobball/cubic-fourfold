module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Basic
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Topology.Sheaves.Sheaf
import HodgeAtoms.Nodes.def.cech_to_sheaf_cohomology_comparison.restriction_augmentation_quasi_isomorphism.positive_exactness
import HodgeAtoms.Nodes.def.cech_to_sheaf_cohomology_comparison.restriction_augmentation_quasi_isomorphism.augmentation_degree_zero

@[expose] public section
open CategoryTheory TopologicalSpace CategoryTheory.Limits
universe u v w
namespace HodgeAtoms
/-- For an arbitrary open cover, the Čech augmentation of an injective sheaf of abelian groups is a quasi-isomorphism. -/
@[blueprint "def.cech_to_sheaf_cohomology_comparison.restriction_augmentation_quasi_isomorphism.row_exactness"]
theorem injectiveSheafCechAugmentationQuasiIso
    (X : TopCat.{u}) (A : Type v) (U : A → Opens X) (hU : IsOpenCover U)
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{max v w}) [Injective F] :
    QuasiIso (TauCeti.CategoryTheory.cechAugmentation U isTerminalTop F.obj) := by
  rw [TauCeti.CategoryTheory.quasiIso_cechAugmentation_iff]
  constructor
  · intro E
    exact (TauCeti.CategoryTheory.quasiIsoAt_cechAugmentation_zero_iff U isTerminalTop F.obj).1
      (sheafCechAugmentationDegreeZero X A U hU F) E
  · intro n
    exact injectiveSheafCechPositiveExact X A U F n
end HodgeAtoms
