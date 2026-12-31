module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.induced_cohomology_linearization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.derived_pullback_homology_comparison
import all HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.induced_cohomology_linearization

public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- The induced cohomology-linearization condition holds given comparison isomorphisms for
both pullbacks, each satisfying the derived pullback homology comparison condition, with the
square commuting at the complex. This is the constructor for the condition for everything
outside its module. -/
theorem isInducedCohomologyLinearization_of_comparisons
    {P X : StackInGroupoids.{u}}
    (p a : StackInGroupoids.Hom P X) (hX : IsDeligneMumford X) (hP : IsDeligneMumford P)
    [HasDerivedCategory.{u + 1} (DifferentialStackModules X)]
    [HasDerivedCategory.{u + 1} (DifferentialStackModules P)]
    (K : DerivedCategory.{u + 1} (DifferentialStackModules X))
    (α : (dmStackDerivedPullback p hX hP).obj K ⟶ (dmStackDerivedPullback a hX hP).obj K)
    (n : ℤ)
    (l : (dmModulePullback p hX hP).obj
          ((DerivedCategory.homologyFunctor (DifferentialStackModules X) n).obj K) ⟶
        (dmModulePullback a hX hP).obj
          ((DerivedCategory.homologyFunctor (DifferentialStackModules X) n).obj K))
    (ep : DerivedCategory.homologyFunctor (DifferentialStackModules X) n ⋙
        dmModulePullback p hX hP ≅
      dmStackDerivedPullback p hX hP ⋙
        DerivedCategory.homologyFunctor (DifferentialStackModules P) n)
    (ea : DerivedCategory.homologyFunctor (DifferentialStackModules X) n ⋙
        dmModulePullback a hX hP ≅
      dmStackDerivedPullback a hX hP ⋙
        DerivedCategory.homologyFunctor (DifferentialStackModules P) n)
    (hep : IsDerivedPullbackHomologyComparison.{u + 1} (inducedEtaleRingedToposMorphism p hX hP) n
      (by simpa only [dmModulePullback, dmStackDerivedPullback] using ep))
    (hea : IsDerivedPullbackHomologyComparison.{u + 1} (inducedEtaleRingedToposMorphism a hX hP) n
      (by simpa only [dmModulePullback, dmStackDerivedPullback] using ea))
    (hsq : l ≫ ea.hom.app K =
      ep.hom.app K ≫
        (DerivedCategory.homologyFunctor (DifferentialStackModules P) n).map α) :
    IsInducedCohomologyLinearization p a hX hP K α n l := by
  let HP := DerivedCategory.homologyFunctor (DifferentialStackModules P) n
  have hsq' : l ≫ ea.hom.app K = ep.hom.app K ≫ HP.map α := hsq
  exact ⟨ep, ea, hep, hea, hsq'⟩

end HodgeAtoms.Stack
