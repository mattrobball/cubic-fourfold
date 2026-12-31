module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram
public import HodgeAtoms.Nodes.«def».chow.stack_points
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs

import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_presentation_helpers.compact_atlas
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_presentation_helpers.finite_weights_cover
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_presentation_helpers.finite_weights_vanishing
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_sieve_mem_of_point_surj
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_chart_site_point_lift
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_chart.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_chart_full_surjective
import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import TauCeti.Algebra.Category.ModuleCat.Sheaf.GeneratingSections
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ULiftUnit

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

/-- For a finite locally free equivariant module on a finite-type separated DM stack, only
finitely many weight subsheaves are nonzero. -/
theorem exists_finset_isZero_moduleWeightSubsheaf
    {k : Type u} [Field k] {r : ℕ} {F : FppfSliceStack (Spec (CommRingCat.of k))}
    (hF : IsSeparatedDMFiniteType (OnBase F))
    (H : DifferentialStackModules (OnBase F).X)
    (hLF : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing (OnBase F).X.toSchPseudofunctor)) H)
    (hH : (SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (OnBase F).X.toSchPseudofunctor))) H)
    (lin : DmStackModuleLinearization (Spec (CommRingCat.of k))
      (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))).X hF.1
      (trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) F)
      (groupSchemeActionProduct_isDeligneMumford
        (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) (OnBase F) hF.1)
      (groupSchemeActionTriple_isDeligneMumford
        (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) (OnBase F) hF.1)
      H) :
    ∃ S : Finset (Fin r →₀ ℤ), ∀ χ : Fin r →₀ ℤ, χ ∉ S →
      Limits.IsZero (moduleWeightSubsheaf r F hF.1 H hH lin (Multiplicative.ofAdd χ)) := by
  classical
  let X := (OnBase F).X
  have hcompact : @CompactSpace _ (StackPoints.instTopologicalSpace X) :=
    compactSpace_stackPoints_of_isFiniteTypeStack hF.2.2
  obtain ⟨m, C, Ik, hfin, e, hCov⟩ := exists_chart_free_basis_cover hF.1 hcompact H hLF
  obtain ⟨S, hS⟩ :=
    exists_finset_moduleWeightProjector_eq_zero_of_chart_cover hF H hH lin m C Ik hfin hCov e
  refine ⟨S, fun χ hχ => ?_⟩
  let P : H ⟶ H := moduleWeightProjector r F hF.1 H hH lin (Multiplicative.ofAdd χ)
  have hPzero : P = 0 := hS χ hχ
  have hι : Limits.image.ι P = 0 := by
    apply (cancel_epi (Limits.factorThruImage P)).mp
    rw [Limits.image.fac P, hPzero, Limits.comp_zero]
  have hid : 𝟙 (Limits.image P) = 0 := by
    apply (cancel_mono (Limits.image.ι P)).mp
    rw [Category.id_comp, Limits.zero_comp, hι]
  change Limits.IsZero (Limits.image P)
  exact (CategoryTheory.Limits.IsZero.iff_id_eq_zero _).mpr hid

end HodgeAtoms
