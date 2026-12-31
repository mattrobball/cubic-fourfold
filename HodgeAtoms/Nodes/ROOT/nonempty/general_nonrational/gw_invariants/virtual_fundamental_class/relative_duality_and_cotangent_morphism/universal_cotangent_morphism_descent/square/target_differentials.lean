module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.smooth_differentials
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.etale_differentials_finite_locally_free_of_zariski
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_finite_interval_single.affine_sections_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.projective_coherent_cohomology_finite.closed_immersion_pushforward_preserves_coherence.pushforward_finite_type.pushforward_finite_type_for_coherent_module.local_finite_type_from_open_cover_public.instHasWeakSheafifyAddCommGrpCat_hodgeAtoms

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u w

private theorem finiteLocallyFree_of_localGeneratorsData
    {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    [∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{w}]
    [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J RingCat.{w}} {M : SheafOfModules.{w} R}
    (q : M.LocalGeneratorsData.{w})
    (hqLF : q.IsLocallyFreeData)
    (hqFin : ∀ i, Finite (q.generators i).I) :
    SheafOfModules.isFiniteLocallyFree R M := by
  have : q.IsLocallyFreeData := hqLF
  have : q.IsFiniteType := ⟨fun i => ⟨hqFin i⟩⟩
  exact ⟨q.isLocallyFree, q.isFinitePresentation⟩

/-- The relative differential module of the induced small étale ringed-topos morphism of a
smooth morphism of schemes whose scheme stacks are Deligne–Mumford is finite locally free. -/
theorem etaleNodalTargetDifferentials_isFiniteLocallyFree
    {Y S : Scheme.{u}} (p : Y ⟶ S) [Smooth p]
    (hY : IsDeligneMumford (schemeStack Y))
    (hS : IsDeligneMumford (schemeStack S)) :
    SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))
      (sheafDifferentialPair
        (inducedEtaleRingedToposMorphism (schemeStackMap p) hS hY).structureMap).1 := by
  obtain ⟨q, hqLF, hqFin⟩ :=
    HodgeAtoms.Stack.EtaleDiffLF.smoothEtaleCotangentComparisonDifferentialsFiniteLocallyFreeOfZariski
      p hY hS (HodgeAtoms.Stack.schemeDifferentialPair_isFiniteLocallyFree p)
  exact finiteLocallyFree_of_localGeneratorsData
    (M := (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism (schemeStackMap p) hS hY).structureMap).1)
    q hqLF hqFin

end HodgeAtoms.Stack
