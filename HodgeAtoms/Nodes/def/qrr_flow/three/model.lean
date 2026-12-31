module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.three.whitney
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.zariski_etale_module_finite_locally_free
public import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.resolution.chart_frames
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_module_pullback_rank
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank.api
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.dualModules
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2.sheaf_equivalence

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

/-- A bundle on the connected target has a constant rank Cartesian realization. -/
theorem qrrFlowZero_model (Y : SmoothProjectiveComplexVariety)
    (V : FiniteLocallyFreeSheaf Y.scheme) :
    ∃ (E : StackFiniteLocallyFreeModule (schemeStack Y.scheme)) (r : ℕ),
      (∀ x t, (E.pullback x).rank t = r) ∧ (∀ x, V.rank x = r) ∧
      Nonempty ((SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
        (stackFiniteLocallyFree_toEtale E) ≅ (normalChartEtaleModule Y.scheme).obj V.obj) := by
  let : IsIntegral Y.scheme := Y.isIntegral
  let r := V.rank (Classical.arbitrary Y.scheme)
  have hr : ∀ x, V.rank x = r := fun x => V.rank.apply_eq_of_preconnectedSpace x _
  obtain ⟨q, hq, hqr⟩ := normalChartEtaleModule_frames_of_rank Y.scheme V r hr
  let e := structureSheafComparison (schemeStack Y.scheme)
  obtain ⟨q', hq', hqr'⟩ := transport_rank_scalars e.symm _ r q hq hqr
  obtain ⟨E, hE, ⟨i⟩⟩ := stackFiniteLocallyFree_ofEtale_hasRank
    (schemeStack_isDeligneMumford Y.scheme) _ r (EtaleModuleHasRank.intro q' hq' hqr')
  exact ⟨E, r, hE, hr, ⟨(SheafOfModules.restrictScalars e.hom).mapIso i ≪≫
    (sheafRestrictEquiv e).counitIso.app _⟩⟩

/-- The index of an arbitrary target bundle in degree zero acts by the Chern
character of its Cartesian pullback at the chosen marking. -/
theorem qrrFlowZero_evalCharacter (Y : SmoothProjectiveComplexVariety)
    (n : ℕ) (i : Fin n) (V : FiniteLocallyFreeSheaf Y.scheme)
    (E : StackFiniteLocallyFreeModule (schemeStack Y.scheme)) (r : ℕ)
    (hr : ∀ x t, (E.pullback x).rank t = r)
    (e : (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
      (stackFiniteLocallyFree_toEtale E) ≅ (normalChartEtaleModule Y.scheme).obj V.obj) :
    let M := stableMapDMRealization Y n 0
    let hM := stableMapDMRealization_dm Y n 0
    let ev : StackInGroupoids.Hom M.X (schemeStack Y.scheme) :=
      (evaluationProductMorphism Y n 0).left ≫
        schemeStackMap (Limits.WidePullback.π (fun _ : Fin n => Y.over.hom) i)
    ∀ k m, stableMapIndexChernCharacter n 0 ((normalChartEtaleModule Y.scheme).obj V.obj)
      (SchemeEtaleZariski.zariskiEtaleModule_isFiniteLocallyFree Y.scheme V) k m =
      (dmStackChernCharacter M hM).1 (stackFiniteLocallyFree_pullback ev E) r
        (stackFiniteLocallyFree_pullback_rank ev E r hr) k m := by
  intro M hM ev k m
  let hY := schemeStack_isDeligneMumford Y.scheme
  let P := Sheaf.modulePullback.{1} _ _ (inducedEtaleRingedToposMorphism ev hY hM.1)
  let c := structureSheafComparison M.X
  let G := SheafOfModules.restrictScalars.{1} c.hom
  let H := SheafOfModules.restrictScalars.{1} c.inv
  obtain ⟨j⟩ := stackFiniteLocallyFree_toEtale_pullback_iso ev hY hM.1 E
  refine qrrFlowZero_character Y n i _ _ _ r (stackFiniteLocallyFree_pullback_rank ev E r hr) ?_ k m
  exact G.mapIso (j.symm ≪≫ H.mapIso (P.mapIso e)) ≪≫
    (sheafRestrictEquiv c).counitIso.app _
end HodgeAtoms.Stack
