module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_presentation_helpers.connected_realization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.grr_etale_frames
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_euler_cap_independent.foundations
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_euler_cap_independent.presentation_lemmas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_perfect_pullback_chart_model
import HodgeAtoms.Nodes.«def».chow.stack_points_topology.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.scheme_open_from_projection.points_surjective

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack

set_option backward.isDefEq.respectTransparency false

/-- A bundle on a smooth projective complex variety can be replaced by one of constant rank
`r` with the same pullback to `Z` at the level of small étale realizations, when the pullback
of the original bundle has the same small étale realization as a constant-rank-`r` bundle `G`
on `Z` and `Z` has a geometric point. -/
theorem qrrCharacterDimension_existsConstRank (F : SmoothProjectiveComplexVariety)
    {Z : StackOver (Spec (CommRingCat.of ℂ))} (hZ : IsSeparatedDMFiniteType Z)
    (f : Z.X.toSchPseudofunctor ⟶ (schemeStack F.scheme).toSchPseudofunctor)
    (E : StackFiniteLocallyFreeModule (schemeStack F.scheme))
    (G : StackFiniteLocallyFreeModule Z.X) (r : ℕ) (hG : ∀ x t, (G.pullback x).rank t = r)
    (e : Nonempty (stackFiniteLocallyFree_toEtale G ≅
      stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback f E)))
    (gp : GeometricPoint Z.X) :
    ∃ (E' : StackFiniteLocallyFreeModule (schemeStack F.scheme))
      (hE' : ∀ x t, (E'.pullback x).rank t = r),
      Nonempty (stackFiniteLocallyFree_toEtale G ≅
        stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback f E')) := by
  classical
  have hFDM : IsDeligneMumford (schemeStack F.scheme) := schemeStack_isDeligneMumford F.scheme
  haveI : ConnectedSpace (StackPoints (schemeStack F.scheme)) := by
    have hsurj : Function.Surjective
        (StackPoints.ofScheme (𝟙 (schemeStack F.scheme))) :=
      stackPoints_ofScheme_surjective_of_isFiberwiseEquiv _
        (StackInGroupoids.Hom.isFiberwiseEquiv_id _)
    have hcont : Continuous (StackPoints.ofScheme (𝟙 (schemeStack F.scheme))) := by
      rw [continuous_def]
      intro s hs
      exact (StackPoints.isOpen_iff_ofScheme.mp hs) F.scheme _
    exact hsurj.connectedSpace hcont
  obtain ⟨q, hqfree, hqfin⟩ := stackFiniteLocallyFree_toEtale_finiteLocalFrames hFDM E
  haveI := hqfree
  haveI := hqfin
  have hfin1 : SheafOfModules.isFiniteLocallyFree
      (structureSheaf (schemeStack F.scheme).toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale E) :=
    ⟨q.isLocallyFree, q.isFinitePresentation⟩
  haveI : HasPullbacks (AlgebraicSpaceEtaleObject
      (schemeStack F.scheme).toSchPseudofunctor) := etaleSite_hasPullbacks _
  have hM := restrictScalarsIso_isFiniteLocallyFree
    (structureSheafComparison (schemeStack F.scheme)) (stackFiniteLocallyFree_toEtale E) hfin1
  obtain ⟨E', ρ, hE'ρ, ⟨e1⟩⟩ :=
    exists_stackFiniteLocallyFreeModule_etaleIso_and_rank hFDM
      ((SheafOfModules.restrictScalars (structureSheafComparison
        (schemeStack F.scheme)).hom).obj (stackFiniteLocallyFree_toEtale E)) hM
  have δ : stackFiniteLocallyFree_toEtale E' ≅ stackFiniteLocallyFree_toEtale E :=
    (sheafRestrictEquiv (structureSheafComparison (schemeStack F.scheme))).functor.preimageIso e1
  obtain ⟨iE'⟩ := stackFiniteLocallyFree_toEtale_pullback_iso f hFDM hZ.1 E'
  obtain ⟨iE⟩ := stackFiniteLocallyFree_toEtale_pullback_iso f hFDM hZ.1 E
  obtain ⟨isoG0⟩ := e
  have isoG : stackFiniteLocallyFree_toEtale G ≅
      stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback f E') :=
    isoG0 ≪≫ iE.symm ≪≫ (rationalSectionPullbackTarget_mapIso f hZ.1 hFDM δ).symm ≪≫ iE'
  have hcar : G.carrier ≅ (stackFiniteLocallyFree_pullback f E').carrier :=
    etaleIso_carrierIsoVar Z hZ.1 G (stackFiniteLocallyFree_pullback f E') hG
      (stackFiniteLocallyFree_pullback_rank f E' ρ hE'ρ) isoG
  have hrρ : r = ρ :=
    rank_eq_of_carrierIso_of_geometricPoint hZ.1 G _ hcar hG
      (stackFiniteLocallyFree_pullback_rank f E' ρ hE'ρ) gp
  exact ⟨E', fun x t => (hE'ρ x t).trans hrρ.symm, ⟨isoG⟩⟩

end HodgeAtoms
