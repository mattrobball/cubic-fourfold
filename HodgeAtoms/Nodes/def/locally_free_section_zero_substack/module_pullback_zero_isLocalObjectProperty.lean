module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.local_saturated_predicates_public.IsLocalObjectProperty
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_test_point_arrow_public.projectiveBundlePoint
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.module_pullback_zero_restrict
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.geometric_stalks_detect_zero_morphism
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.module_pullback_stalk_map_zero
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.fppf_sieve_geometric_point_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.StalkSemilinearComparison

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Vanishing of a pulled-back module morphism is fppf-local: for a morphism `q : M ⟶ N` of
arbitrary sheaves of `R`-modules (no quasi-coherence assumed) on the small étale site of a
Deligne–Mumford stack `X`, the object property requiring that the module pullback of `q`
vanishes along a test-scheme morphism holds at an object `x` of `X` over `T` whenever it
holds on every restriction of `x` along an fppf covering sieve of `T`. The proof is the
geometric-stalk argument: stalks of module pullbacks are scalar extensions (Stacks Project
Tag 05V5), flat scheme morphisms induce faithfully flat local maps on geometric stalks
(Tag 04NG), and geometric stalks detect vanishing on the small étale site of a scheme
(Tag 03PU); pullback composition then gives locality. -/
@[blueprint "module_pullback_zero_isLocalObjectProperty"]
theorem modulePullback_zero_isLocalObjectProperty
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (M N : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (q : M ⟶ N) :
    let P : X.toSchPseudofunctor.ObjectProperty :=
      ⟨fun T x =>
        (Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
          (structureSheafCommRing (schemeStack T.as.unop).toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism
            (projectiveBundlePoint (⟨T.as.unop, x⟩ : X.toSchPseudofunctor.CoGrothendieck))
            hX (schemeStack_isDeligneMumford T.as.unop))).map
          q = 0⟩
    SmoothArtin.IsLocalObjectProperty Scheme.fppfTopology P := by
  intro P T x R hR hmem
  show (Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism
        (projectiveBundlePoint (⟨T, x⟩ : X.toSchPseudofunctor.CoGrothendieck))
        hX (schemeStack_isDeligneMumford T))).map q = 0
  refine geometricStalks_detectZeroMorphism (schemeStack_isDeligneMumford T) _ _ _ ?_
  intro p hp
  obtain ⟨T', f, hfR, p', hp', ⟨e⟩, hff⟩ :=
    exists_lift_geometricPoint_of_fppfSieve hR p hp
  have h1 := modulePullback_map_eq_zero_of_restrict hX M N q x f (hmem f hfR)
  refine modulePullback_stalkMap_eq_zero_of_faithfullyFlat (schemeStackMap f)
    (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford T') _ _ _ p p' e hff ?_
  rw [h1]
  simp

end HodgeAtoms.Stack
