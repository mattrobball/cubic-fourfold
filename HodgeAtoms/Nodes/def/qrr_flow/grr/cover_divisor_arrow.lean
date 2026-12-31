module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.canonicalSection_zero_iff
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_family_ideal

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiPresheafLiftTensor
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.rank_stabilization.linearization_laws.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.sheaf_of_modules_is_invertible_restrict_scalars_of_is_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.sheaf_of_modules_is_invertible_module_pullback
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.restrict_scalars_cancel_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank.rank_one_of_isInvertible
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.dualModules
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.fully_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.psi_line_scheme_comparison.scheme_realization_comparison
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

/-- Realize the pullback of the Cartier ideal inclusion on a test scheme as the étale realization of an arrow from an invertible sheaf to the structure sheaf. -/
theorem qrrCover_divisorArrow {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (D : StackEffectiveCartierDivisor X hX) {C : Scheme.{0}}
    (L : StackInGroupoids.Hom (schemeStack C) X) :
    ∃ (M : InvertibleSheaf C) (f : M.obj ⟶ SheafOfModules.unit C.ringCatSheaf),
      Nonempty (Arrow.mk ((normalChartEtaleModule C).map f) ≅
        Arrow.mk ((dmModulePullback L hX (schemeStack_isDeligneMumford C)).map D.inclusion)) := by
  let hC := schemeStack_isDeligneMumford C
  let G := dmModulePullback L hX hC
  let F := normalChartEtaleModule C
  let : G.Monoidal := dmModulePullback_monoidal L hX hC
  let := (nativeZariskiModuleLift_monoidal_exists C).choose
  let := Sheaf.modulePullbackMonoidal _ _ (SchemeEtaleZariski.etaleZariskiRingedToposMorphism C)
  let : F.Monoidal := inferInstanceAs (normalChartEtaleModule C).Monoidal
  have := etaleSite_hasPullbacks X.toSchPseudofunctor
  have := etaleSite_hasPullbacks (schemeStack C).toSchPseudofunctor
  have := D.isInvertible_ideal
  have hG : TauCeti.SheafOfModules.IsInvertible (G.obj D.ideal) := by
    unfold G
    rw [dmModulePullback_def]
    exact isInvertible_modulePullback _ _ (inducedEtaleRingedToposMorphism L hX hC) D.ideal
  obtain ⟨N, hN, ⟨e⟩⟩ := exists_normalChartEtaleModule_iso_of_isFiniteLocallyFree C
    (G.obj D.ideal) ⟨inferInstance, inferInstance⟩
  let c := structureSheafComparison (schemeStack C)
  have hi := isInvertible_restrictScalars_of_isIso c.inv (G.obj D.ideal)
  obtain ⟨B, hB, ⟨b⟩⟩ := stackFiniteLocallyFree_ofEtale_hasRank hC _
    1 (etaleModuleHasRank_one_of_isInvertible _ (hMInv := hi))
  obtain ⟨cancel, -⟩ := sheafOfModules_restrictScalars_cancel_iso c (G.obj D.ideal)
  obtain ⟨j⟩ := stackFiniteLocallyFree_pullback_id_iso_of_normalChartEtaleModule C hC B N hN
    ((SheafOfModules.restrictScalars c.hom).mapIso b ≪≫ cancel ≪≫ e.symm)
  let v : (schemeStack C).toSchPseudofunctor.CoGrothendieck := ⟨C, ⟨⟨𝟙 C⟩⟩⟩
  let M : InvertibleSheaf C := ⟨(B.pullback v).obj,
    (FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one (B.pullback v)).mpr (hB v)⟩
  let i : F.obj M.obj ≅ G.obj D.ideal := F.mapIso j ≪≫ e
  let u := (Functor.Monoidal.εIso F).symm ≪≫ Functor.Monoidal.εIso G
  obtain ⟨f, hf⟩ := (normalChartEtaleModule_map_bijective_of_isFiniteLocallyFree C
    (M := M.obj) (N := SheafOfModules.unit C.ringCatSheaf)
    ⟨inferInstance, inferInstance⟩ ⟨inferInstance, inferInstance⟩).surjective
    (i.hom ≫ G.map D.inclusion ≫ u.inv)
  refine ⟨M, f, ⟨Arrow.isoMk' _ _ i u ?_⟩⟩
  rw [hf, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end HodgeAtoms
