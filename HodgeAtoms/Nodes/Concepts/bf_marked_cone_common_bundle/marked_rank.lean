module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_assembly
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_assembly.api
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_rank
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.dualModules
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.flat_sections.flat_pullback_sections
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.dual_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_module_pullback_rank
import HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.proper_pushforward_compat.restrict_scalars_cancel_iso
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank.api
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale_hasRank
import HodgeAtoms.Nodes.def.chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge

import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.dual_marking
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_etale
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
  (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
  (hStk : F.IsStack (Scheme.fppfTopology.over S))
  (site : @StackBigFlatSite S F (fun T => hF (op T)))

set_option quotPrecheck false
local notation "Msl" => (StackOver.ofSlice F hF hStk).X
local notation "Rfl" => site.structureSheafAsSmall.{0, 1, 1}
local notation "Rsl" => structureSheafCommRing (sliceExtension F)
local notation "basePts" => sliceExtensionTotalComparison F ⋙ (AsSmall.up : _ ⥤ AsSmall.{1} F.CoGrothendieck)
local notation "comm(" X ")" => SheafOfModules.restrictScalars (structureSheafComparison X).hom

local notation "FlatMod" => SheafOfModules.{1} (ringCatSheaf Rfl)
local notation "pts(" e ")" => Pseudofunctor.CoGrothendieck.map (Bicategory.Equivalence.inv e) ⋙ basePts
attribute [local instance] smallEtaleHasDerivedCategory CategoryTheory.uliftCategory


theorem rankData_of_moduleIso {B : Type*} [Category* B] {J : GrothendieckTopology B}
    {R : Sheaf J RingCat.{1}} [∀ X, HasWeakSheafify (J.over X) AddCommGrpCat.{1}]
    [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{1}]
    {M N : SheafOfModules.{1} R} (e : M ≅ N) {r : ℕ}
    (h : ∃ q : M.LocalGeneratorsData.{1}, q.IsLocallyFreeData ∧ ∀ i, Nonempty ((q.generators i).I ≃ Fin r)) :
    ∃ q : N.LocalGeneratorsData.{1}, q.IsLocallyFreeData ∧ ∀ i, Nonempty ((q.generators i).I ≃ Fin r) := by
  obtain ⟨q, hq, hr⟩ := h
  refine ⟨q.ofIso e, ⟨fun i => ?_⟩, fun i => hr i⟩
  show IsIso (((q.generators i).ofEpi ((SheafOfModules.overFunctor R (q.X i)).mapIso e).hom).π)
  rw [SheafOfModules.GeneratingSections.ofEpi_π]
  exact IsIso.comp_isIso' (hq.isIso i) inferInstance

theorem flatRank_of_bundleIso (hM : IsDeligneMumford Msl)
    (v : Sheaf.RingedToposMorphism Rsl Rfl)
    (hv : IsCanonicalBigFlatToSmallEtaleRingedTopos F hF hStk site hM v)
    (N : StackFiniteLocallyFreeModule Msl) (r : ℕ)
    (hr : ∀ x t, (N.pullback x).rank t = r)
    {D : FlatMod}
    (e : (Sheaf.modulePullback Rsl Rfl v).obj (comm(Msl).obj (stackFiniteLocallyFree_toEtale N)) ≅ D) :
    ∃ q : D.LocalGeneratorsData.{1}, q.IsLocallyFreeData ∧ ∀ i, Nonempty ((q.generators i).I ≃ Fin r) := by
  obtain ⟨q, hq, h⟩ := (stackFiniteLocallyFree_toEtale_hasRank hM N r hr).exists_frames
  exact rankData_of_moduleIso e ((rankData_flatPullback_iff F hF hStk site hM v hv _
    (etaleModuleHasRank_comm_isFiniteLocallyFree hM N r hr) r).mp
    (transport_rank_scalars (structureSheafComparison Msl) _ r q hq h))

theorem markedFlatRank {X : StackInGroupoids.{0}} (hM : IsDeligneMumford Msl)
    (v : Sheaf.RingedToposMorphism Rsl Rfl)
    (hv : IsCanonicalBigFlatToSmallEtaleRingedTopos F hF hStk site hM v)
    (e : Bicategory.Equivalence (Msl).toSchPseudofunctor X.toSchPseudofunctor)
    (N : StackFiniteLocallyFreeModule X) (r : ℕ) (hr : ∀ x t, (N.pullback x).rank t = r)
    (D : FlatMod)
    (s : N.carrier.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1} ≅ (pts(e)).op ⋙ D.val.presheaf)
    (hs : IsLinearFlatMarking F hF hStk site e N D s) :
    ∃ q : D.LocalGeneratorsData.{1}, q.IsLocallyFreeData ∧ ∀ i, Nonempty ((q.generators i).I ≃ Fin r) := by
  obtain ⟨_c, lift⟩ := exists_markedDualSectionIso F hF hStk site hM v hv e N D
  obtain ⟨i, -⟩ := lift s ((IsLinearFlatMarking.iff F hF hStk site e N D s).mp hs)
  exact flatRank_of_bundleIso F hF hStk site hM v hv _ r
    (stackFiniteLocallyFree_pullback_rank e.hom N r hr) i

end HodgeAtoms.Stack
