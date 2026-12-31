module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_bundle_resolution.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.faithfulness.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2.sheaf_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.grr_etale_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.represent
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso

import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- An isomorphism between the small étale modules of two bundles on a stack of finite type over a
quasi-compact scheme comes from an isomorphism of the bundles. The ranks play no role. -/
theorem exists_carrierIso_of_etaleIso {S : Scheme.{u}} [CompactSpace S] (Y : StackOver S)
    (hY : IsDeligneMumford Y.X) (hft : dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (A B : StackFiniteLocallyFreeModule Y.X)
    (e : (SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom).obj
        (stackFiniteLocallyFree_toEtale A) ≅
      (SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom).obj
        (stackFiniteLocallyFree_toEtale B)) :
    ∃ c : A.carrier ≅ B.carrier,
      (SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom).map
        (stackFiniteLocallyFree_toEtaleMap c.hom) = e.hom := by
  let R := (sheafRestrictEquiv.{u+1} (structureSheafComparison Y.X)).functor
  let ε : stackFiniteLocallyFree_toEtale A ≅ stackFiniteLocallyFree_toEtale B := R.preimageIso e
  obtain ⟨f, hf⟩ := stackFiniteLocallyFree_toEtaleMap_surjective Y hY hft A B ε.hom
  obtain ⟨g, hg⟩ := stackFiniteLocallyFree_toEtaleMap_surjective Y hY hft B A ε.inv
  refine ⟨⟨f, g, stackFiniteLocallyFree_toEtaleMap_injective hY A A ?_,
    stackFiniteLocallyFree_toEtaleMap_injective hY B B ?_⟩, ?_⟩
  · rw [stackFiniteLocallyFree_toEtaleMap_comp, hf, hg, ε.hom_inv_id,
      stackFiniteLocallyFree_toEtaleMap_id]
  · rw [stackFiniteLocallyFree_toEtaleMap_comp, hf, hg, ε.inv_hom_id,
      stackFiniteLocallyFree_toEtaleMap_id]
  · change R.map (stackFiniteLocallyFree_toEtaleMap f) = e.hom
    rw [hf]
    exact R.map_preimage e.hom

/-- Realize a finite locally free module and an isomorphism between its two pullbacks to a stack of
finite type simultaneously on the big flat site, in the direction of the carrier map of a quotient
cell. Neither connectedness nor a constant rank is needed. -/
theorem exists_cartesianLift_of_finiteType {S : Scheme.{u}} [CompactSpace S]
    {F : StackInGroupoids.{u}} (P : StackOver S)
    (p a : StackInGroupoids.Hom P.X F) (hF : IsDeligneMumford F)
    (hP : IsDeligneMumford P.X) (hft : dmFiniteTypeProperStacks.IsFiniteTypeStack P)
    (M : DifferentialStackModules F)
    (hM : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing F.toSchPseudofunctor)) M)
    (lin : (dmModulePullback p hF hP).obj M ≅ (dmModulePullback a hF hP).obj M) :
    ∃ (E : StackFiniteLocallyFreeModule F)
      (ε : (SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
        (stackFiniteLocallyFree_toEtale E) ≅ M)
      (c : (stackFiniteLocallyFree_pullback a E).carrier ≅
        (stackFiniteLocallyFree_pullback p E).carrier),
      (dmModulePullback p hF hP).map ε.hom ≫ lin.hom ≫ (dmModulePullback a hF hP).map ε.inv ≫
        (show (dmModulePullback a hF hP).obj
          ((SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
            (stackFiniteLocallyFree_toEtale E)) ⟶
          (SheafOfModules.restrictScalars (structureSheafComparison P.X).hom).obj
            (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback a E)) from by
          unfold dmModulePullback
          exact stackFiniteLocallyFree_etalePullbackComparison a hF hP E) ≫
        (SheafOfModules.restrictScalars (structureSheafComparison P.X).hom).map
          (stackFiniteLocallyFree_toEtaleMap c.hom) =
        (show (dmModulePullback p hF hP).obj
          ((SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
            (stackFiniteLocallyFree_toEtale E)) ⟶
          (SheafOfModules.restrictScalars (structureSheafComparison P.X).hom).obj
            (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p E)) from by
          unfold dmModulePullback
          exact stackFiniteLocallyFree_etalePullbackComparison p hF hP E) := by
  obtain ⟨E, ⟨ε⟩⟩ := exists_represents_of_isFiniteLocallyFree hF M hM
  have isoCmp (g : StackInGroupoids.Hom P.X F)
      (G : DifferentialStackModules F ⥤ DifferentialStackModules P.X)
      (h : G = Sheaf.modulePullback (structureSheafCommRing F.toSchPseudofunctor)
        (structureSheafCommRing P.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism g hF hP)) :
      IsIso (Eq.mpr (congrArg (fun H : DifferentialStackModules F ⥤ DifferentialStackModules P.X =>
          H.obj ((SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
            (stackFiniteLocallyFree_toEtale E)) ⟶
          (SheafOfModules.restrictScalars (structureSheafComparison P.X).hom).obj
            (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g E))) h)
        (stackFiniteLocallyFree_etalePullbackComparison g hF hP E)) := by
    subst h
    exact stackFiniteLocallyFree_etalePullbackComparison_iso g hF hP E
  have : IsIso (show (dmModulePullback a hF hP).obj
          ((SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
            (stackFiniteLocallyFree_toEtale E)) ⟶
          (SheafOfModules.restrictScalars (structureSheafComparison P.X).hom).obj
            (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback a E)) from by
          unfold dmModulePullback
          exact stackFiniteLocallyFree_etalePullbackComparison a hF hP E) :=
    isoCmp a _ (dmModulePullback_def a hF hP)
  have : IsIso (show (dmModulePullback p hF hP).obj
          ((SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
            (stackFiniteLocallyFree_toEtale E)) ⟶
          (SheafOfModules.restrictScalars (structureSheafComparison P.X).hom).obj
            (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p E)) from by
          unfold dmModulePullback
          exact stackFiniteLocallyFree_etalePullbackComparison p hF hP E) :=
    isoCmp p _ (dmModulePullback_def p hF hP)
  let α := (dmModulePullback p hF hP).mapIso ε ≪≫ lin ≪≫
    ((dmModulePullback a hF hP).mapIso ε).symm ≪≫
    asIso ((show (dmModulePullback a hF hP).obj
          ((SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
            (stackFiniteLocallyFree_toEtale E)) ⟶
          (SheafOfModules.restrictScalars (structureSheafComparison P.X).hom).obj
            (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback a E)) from by
          unfold dmModulePullback
          exact stackFiniteLocallyFree_etalePullbackComparison a hF hP E))
  let β := asIso ((show (dmModulePullback p hF hP).obj
          ((SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
            (stackFiniteLocallyFree_toEtale E)) ⟶
          (SheafOfModules.restrictScalars (structureSheafComparison P.X).hom).obj
            (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p E)) from by
          unfold dmModulePullback
          exact stackFiniteLocallyFree_etalePullbackComparison p hF hP E))
  obtain ⟨c, hc⟩ := exists_carrierIso_of_etaleIso P hP hft
    (stackFiniteLocallyFree_pullback a E) (stackFiniteLocallyFree_pullback p E) (α.symm ≪≫ β)
  refine ⟨E, ε, c, ?_⟩
  rw [hc]
  simpa only [α, β, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_inv,
    asIso_hom, Category.assoc] using α.hom_inv_id_assoc β.hom

end HodgeAtoms
