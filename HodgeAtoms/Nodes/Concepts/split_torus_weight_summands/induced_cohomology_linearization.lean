module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.derived_pullback_homology_comparison
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules

public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- The ordinary linearization on a cohomology sheaf is induced by the derived descent
map when there are comparison isomorphisms for both pullbacks, each satisfying the derived
pullback homology comparison condition, and the resulting square commutes at the complex. -/
@[blueprint "induced_cohomology_linearization"]
def IsInducedCohomologyLinearization {P X : StackInGroupoids.{u}}
    (p a : StackInGroupoids.Hom P X) (hX : IsDeligneMumford X) (hP : IsDeligneMumford P)
    [HasDerivedCategory.{u + 1} (DifferentialStackModules X)]
    [HasDerivedCategory.{u + 1} (DifferentialStackModules P)]
    (K : DerivedCategory.{u + 1} (DifferentialStackModules X))
    (α : (dmStackDerivedPullback p hX hP).obj K ⟶ (dmStackDerivedPullback a hX hP).obj K)
    (n : ℤ)
    (l : (dmModulePullback p hX hP).obj
          ((DerivedCategory.homologyFunctor (DifferentialStackModules X) n).obj K) ⟶
        (dmModulePullback a hX hP).obj
          ((DerivedCategory.homologyFunctor (DifferentialStackModules X) n).obj K)) : Prop :=
  let HX := DerivedCategory.homologyFunctor (DifferentialStackModules X) n
  let HP := DerivedCategory.homologyFunctor (DifferentialStackModules P) n
  ∃ (ep : HX ⋙ dmModulePullback p hX hP ≅ dmStackDerivedPullback p hX hP ⋙ HP)
    (ea : HX ⋙ dmModulePullback a hX hP ≅ dmStackDerivedPullback a hX hP ⋙ HP),
    IsDerivedPullbackHomologyComparison (inducedEtaleRingedToposMorphism p hX hP) n
      (by simpa only [HX, HP, dmModulePullback, dmStackDerivedPullback] using ep) ∧
    IsDerivedPullbackHomologyComparison (inducedEtaleRingedToposMorphism a hX hP) n
      (by simpa only [HX, HP, dmModulePullback, dmStackDerivedPullback] using ea) ∧
    l ≫ ea.hom.app K = ep.hom.app K ≫ HP.map α

end HodgeAtoms.Stack
