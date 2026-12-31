module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.cochainComparison_isIso_of_flat_kflat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.isFiniteLocallyFree_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
import TauCeti.Algebra.Homology.Monoidal.KFlat.Basic

/-!
# Derived pullback of a bounded complex of bundles
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

attribute [local instance] _root_.Child1

/-- On ringed topoi, the derived pullback of a bounded complex of finite locally free modules is
represented by a complex with the same bounds whose terms are the pullbacks of the terms. -/
theorem exists_termwise_derivedPullback_of_finiteLocallyFree
    {C D : Type u} [SmallCategory.{u} C] [SmallCategory.{u} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{u}} {S : Sheaf K CommRingCat.{u}}
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf R))]
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf S))]
    (φ : RingedToposMorphism R S) (a b : ℤ)
    (X : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ)
    [X.IsStrictlyGE a] [X.IsStrictlyLE b]
    (hX : ∀ i, SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) (X.X i)) :
    ∃ X' : CochainComplex (SheafOfModules.{u} (ringCatSheaf S)) ℤ,
      X'.IsStrictlyGE a ∧ X'.IsStrictlyLE b ∧
      (∀ i, Nonempty (X'.X i ≅ (modulePullback R S φ).obj (X.X i))) ∧
      Nonempty (DerivedCategory.Q.obj X' ≅
        (ringedToposTotalLeftPullback R S φ).obj (DerivedCategory.Q.obj X)) := by
  let F := modulePullback R S φ
  letI : F.Additive := (modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
  have hflat : ∀ i : ℤ, Flat.{u} R (X.X i) := fun i => Sheaf.isFiniteLocallyFree_flat R _ (hX i)
  haveI := fun i => (hflat i).1
  haveI := fun i => (hflat i).2
  have := Sheaf.cochainComparison_isIso_of_flat_kflat R S φ X hflat
    (CochainComplex.isKFlat_of_bounded_flat X a b)
  refine ⟨(F.mapHomologicalComplex (ComplexShape.up ℤ)).obj X, ?_, ?_, fun i => ⟨Iso.refl _⟩,
    ⟨(asIso ((ringedToposPullbackCochainComparison R S φ).app X)).symm⟩⟩
  · exact (CochainComplex.isStrictlyGE_iff _ a).2 fun i hi =>
      F.map_isZero ((CochainComplex.isStrictlyGE_iff X a).1 inferInstance i hi)
  · exact (CochainComplex.isStrictlyLE_iff _ b).2 fun i hi =>
      F.map_isZero ((CochainComplex.isStrictlyLE_iff X b).1 inferInstance i hi)

/-- The derived pullback along a map of Deligne-Mumford stacks of a bounded complex of finite
locally free modules is represented by a complex with the same bounds whose terms are the pullbacks
of the terms. -/
theorem exists_termwise_dmStackDerivedPullback {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    [HasDerivedCategory.{u + 1} (DifferentialStackModules X)]
    [HasDerivedCategory.{u + 1} (DifferentialStackModules X')] (a b : ℤ)
    (E : CochainComplex (DifferentialStackModules X) ℤ) [E.IsStrictlyGE a] [E.IsStrictlyLE b]
    (hE : ∀ i, SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) (E.X i)) :
    ∃ E' : CochainComplex (DifferentialStackModules X') ℤ,
      E'.IsStrictlyGE a ∧ E'.IsStrictlyLE b ∧
      (∀ i, Nonempty (E'.X i ≅ (dmModulePullback g hX hX').obj (E.X i))) ∧
      Nonempty (DerivedCategory.Q.obj E' ≅
        (dmStackDerivedPullback g hX hX').obj (DerivedCategory.Q.obj E)) := by
  rw [dmModulePullback_def]
  exact exists_termwise_derivedPullback_of_finiteLocallyFree
    (inducedEtaleRingedToposMorphism g hX hX') a b E hE

end HodgeAtoms
