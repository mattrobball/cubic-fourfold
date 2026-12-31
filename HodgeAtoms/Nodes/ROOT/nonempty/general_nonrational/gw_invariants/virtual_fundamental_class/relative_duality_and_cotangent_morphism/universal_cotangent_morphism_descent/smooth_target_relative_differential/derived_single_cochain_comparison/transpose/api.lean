module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison.transpose
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison.transpose

open CategoryTheory HomologicalComplex

namespace HodgeAtoms.Stack

/-- Detect invertibility on zeroth cohomology before inserting the single-complex isomorphism. -/
public theorem isIso_homology_derivedSingleDirectImageComparison
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] (G : B ⥤ A) [G.Additive]
    (R : DerivedCategory B ⥤ DerivedCategory A)
    (β : G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q ⟶
      DerivedCategory.Q ⋙ R) (N : B)
    (h : IsIso ((DerivedCategory.homologyFunctor A 0).map
      (β.app ((single B (ComplexShape.up ℤ) 0).obj N)))) :
    IsIso ((DerivedCategory.homologyFunctor A 0).map
      (derivedSingleDirectImageComparison G R β N)) := by
  unfold derivedSingleDirectImageComparison
  rw [Functor.map_comp]
  infer_instance

end HodgeAtoms.Stack
