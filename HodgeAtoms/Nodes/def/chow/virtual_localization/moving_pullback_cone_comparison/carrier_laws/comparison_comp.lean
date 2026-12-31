module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePullbackComparison
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.carrier_laws.section_pasting
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePullbackComparison.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackProjectiveBundleEtaleComparisonMate
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.comp_etale.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso.api

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

/-- The small étale module of a bundle on a stack. -/
local notation "et[" X ", " E "]" =>
  (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
    (stackFiniteLocallyFree_toEtale E)
/-- The map of small étale modules given by a map of bundles. -/
local notation "etMap[" X ", " A ", " B ", " f "]" =>
  (SheafOfModules.restrictScalars (structureSheafComparison X).hom).map
    (stackFiniteLocallyFree_toEtaleMap (M₀ := A) (M₁ := B) f)
/-- The pullback of a bundle along a map of stacks. -/
local notation "pb[" A ", " B ", " g ", " E "]" =>
  stackFiniteLocallyFree_pullback (Z := A) (Y := B) g E
/-- The comparison of the étale pullback of a bundle with the étale module of its pullback. -/
local notation "cmp[" Y ", " X ", " g ", " hX ", " hY ", " E "]" =>
  (show (dmModulePullback g hX hY).obj et[X, E] ⟶ et[Y, pb[Y, X, g, E]] from by
    unfold dmModulePullback
    exact stackFiniteLocallyFree_etalePullbackComparison g hX hY E)

variable {X Y Z : StackInGroupoids.{u}} (f : StackInGroupoids.Hom Y X)
  (g : StackInGroupoids.Hom Z Y) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
  (hZ : IsDeligneMumford Z) (E : StackFiniteLocallyFreeModule X)

unseal dmModulePullback in
/-- The comparison of the étale pullback of a bundle with the étale module of its pullback is
compatible with composition of maps of stacks. -/
theorem dmBundleComparison_comp :
    (dmModulePullbackComp g f hZ hY hX).hom.app et[X, E] ≫ cmp[Z, X, g.vcomp f, hX, hZ, E] =
      (dmModulePullback g hY hZ).map cmp[Y, X, f, hX, hY, E] ≫
        cmp[Z, Y, g, hY, hZ, pb[Y, X, f, E]] ≫
        etMap[Z, pb[Z, Y, g, pb[Y, X, f, E]], pb[Z, X, g.vcomp f, E],
          (stackFiniteLocallyFree_pullbackCompIso g f E).hom] := by
  have h := stackProjectiveBundle_etaleComparison_comp_of_pasting f g hX hY hZ E
    (stackFiniteLocallyFree_pullbackCompIso g f E).hom
    (etalePullbackSection_pasting f g hX hY hZ E)
  have e := congrArg (fun i => i.hom.app et[X, E])
    ((dmModulePullbackComp_eq_etaleModuleCompIso g f hZ hY hX).trans
      (congrArg Iso.symm (etaleModuleCompIso_eq f g hX hY hZ)))
  exact (congrArg (fun k => k ≫ stackFiniteLocallyFree_etalePullbackComparison
    (g.vcomp f) hX hZ E) e).trans h

unseal dmModulePullback in
/-- The comparison of the étale pullback of a bundle with the étale module of its pullback is
natural in the bundle. -/
theorem dmBundleComparison_naturality {A B : StackFiniteLocallyFreeModule X}
    (c : A.carrier ⟶ B.carrier) :
    (dmModulePullback f hX hY).map etMap[X, A, B, c] ≫ cmp[Y, X, f, hX, hY, B] =
      cmp[Y, X, f, hX, hY, A] ≫
        etMap[Y, pb[Y, X, f, A], pb[Y, X, f, B], stackFiniteLocallyFree_pullbackMap f c] :=
  stackFiniteLocallyFree_etalePullbackComparison_naturality f hX hY c

unseal dmModulePullback in
/-- The comparison of the étale pullback of a bundle with the étale module of its pullback is an
isomorphism. -/
theorem isIso_dmBundleComparison : IsIso cmp[Y, X, f, hX, hY, E] :=
  stackFiniteLocallyFree_etalePullbackComparison_iso f hX hY E

end HodgeAtoms
