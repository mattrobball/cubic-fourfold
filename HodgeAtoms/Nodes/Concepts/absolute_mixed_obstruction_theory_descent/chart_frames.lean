module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.etale_module_pullback_has_rank
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.resolution.realize_geometric
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_presentation_helpers.connected_realization
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2.sheaf_equivalence
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.hasRanks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.resolution.atlas_frames
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_transport
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Rank on a cover gives frames on every chart factoring through it,
with the scalar transports used by the small étale test pullback. -/
theorem projectiveBundleTestEtalePullback_frames_of_factored_rank
    {X P : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hP : IsDeligneMumford P)
    (c : StackInGroupoids.Hom P X) {T : Scheme.{u}}
    (l : StackInGroupoids.Hom (schemeStack T) P)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (r : ℕ)
    (h : EtaleModuleHasRank
      ((SheafOfModules.restrictScalars (structureSheafComparison P).inv).obj
        ((Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism c hX hP)).obj M)) r) :
    let G := (SheafOfModules.restrictScalars (structureSheafComparison X).inv).obj M
    ∃ q : (projectiveBundleTestEtalePullback hX G (l.vcomp c)).LocalGeneratorsData.{u + 1},
      q.IsLocallyFreeData ∧ ∀ i, Nonempty ((q.generators i).I ≃ Fin r) := by
  intro G
  let hT := schemeStack_isDeligneMumford T
  obtain ⟨q, hq, hr⟩ := (etaleModuleHasRank_modulePullback hP hT l _ r h).exists_frames
  obtain ⟨q', hq', hr'⟩ :=
    rankData_of_restrictScalars_cancel (structureSheafComparison (schemeStack T)) _ r q hq hr
  let e : M ≅ (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj G :=
    ((sheafRestrictEquiv (structureSheafComparison X)).counitIso.app M).symm
  let j := ((etaleModuleCompIso c l hX hP hT).app M).symm ≪≫
    (Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism (l.vcomp c) hX hT)).mapIso e
  obtain ⟨q'', hq'', hr''⟩ := exists_localGeneratorsData_ofIsIso_rank j.hom q' r hr'
  exact projectiveBundleTestEtalePullback_localGeneratorsData_of_modulePullback
    hX G (l.vcomp c) r q'' hq'' hr''

set_option backward.isDefEq.respectTransparency false in
/-- A morphism through which some surjective étale chart factors
detects the rank of finite locally free modules. -/
theorem etaleModuleHasRank_of_atlasPullback
    {X P : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hP : IsDeligneMumford P)
    (c : StackInGroupoids.Hom P X) {T : Scheme.{u}}
    (l : StackInGroupoids.Hom (schemeStack T) P)
    (het : IsRepresentableWith (HoldsViaSome @Etale) (l.vcomp c))
    (hsur : IsRepresentableWith (HoldsViaSome @Surjective) (l.vcomp c))
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (hM : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) M)
    (r : ℕ)
    (h : EtaleModuleHasRank
      ((SheafOfModules.restrictScalars (structureSheafComparison P).inv).obj
        ((Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism c hX hP)).obj M)) r) :
    EtaleModuleHasRank ((SheafOfModules.restrictScalars (structureSheafComparison X).inv).obj M) r := by
  have hqc : M.IsQuasicoherent := by
    have : M.IsLocallyFree := hM.1
    have : M.IsFinitePresentation := hM.2
    infer_instance
  obtain ⟨q, hq, hr⟩ := projectiveBundleTestEtalePullback_frames_of_factored_rank hX hP c l M r h
  exact etaleModuleHasRank_of_atlas_frames hX _ r
    (isQuasicoherent_restrictScalars_of_iso (structureSheafComparison X).symm hqc)
    T (l.vcomp c) het hsur q hq hr

end HodgeAtoms.Stack
