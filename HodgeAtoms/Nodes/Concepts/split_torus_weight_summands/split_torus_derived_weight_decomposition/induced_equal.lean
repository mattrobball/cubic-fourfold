module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.induced_cohomology_linearization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.derived_pullback_homology_comparison
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.induced_cohomology_linearization.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.EquivariantActionGroupoidDescent
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.equality_iso_refl.api
public noncomputable section
open CategoryTheory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open HodgeAtoms
universe u
set_option backward.isDefEq.respectTransparency false
/-- When the two maps agree, the same homology comparison on both
sides witnesses that the conjugate of the descent map is induced. -/
theorem isInducedCohomologyLinearization_of_equal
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
    (hep : IsDerivedPullbackHomologyComparison.{u + 1} (inducedEtaleRingedToposMorphism p hX hP) n
      (by simpa only [dmModulePullback, dmStackDerivedPullback] using ep))
    (e : a = p)
    (hsq : l ≫ (dmModulePullbackCongr hX hP e).hom.app _ =
      ep.hom.app K ≫ (DerivedCategory.homologyFunctor (DifferentialStackModules P) n).map
        (α ≫ (dmStackDerivedPullbackEqualityAppIso a p e hX hP K).hom) ≫ ep.inv.app K) :
    IsInducedCohomologyLinearization p a hX hP K α n l := by
  subst a
  refine isInducedCohomologyLinearization_of_comparisons p p hX hP K α n l ep ep hep hep ?_
  rw [dmModulePullbackCongr_hom_app, dmStackDerivedPullbackEqualityAppIso_rfl,
    Iso.refl_hom, Category.comp_id] at hsq
  have h : l = ep.hom.app K ≫
      (DerivedCategory.homologyFunctor (DifferentialStackModules P) n).map α ≫ ep.inv.app K :=
    (Category.comp_id l).symm.trans hsq
  rw [h, Category.assoc, Category.assoc,
    show ep.inv.app K ≫ ep.hom.app K = 𝟙 _ from (ep.app K).inv_hom_id]
  erw [Category.comp_id]

end HodgeAtoms.Stack
