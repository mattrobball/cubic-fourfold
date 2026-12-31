module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_bundle_resolution.api
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.cell_map_and_bidual
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rankwise_top_chern_cap.carrier_iso.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePullbackComparison.api

import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.naturality_of_eq
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- To verify the specified étale linearization, it suffices that the atlas
identification of carriers intertwines the lift with the canonical cell map. -/
theorem quotientLinearization_of_carrierDescent {F Q P : StackInGroupoids.{u}}
    (t : StackInGroupoids.Hom F Q) (p a : StackInGroupoids.Hom P F)
    (hF : IsDeligneMumford F) (hP : IsDeligneMumford P)
    (D : StackFiniteLocallyFreeModule Q) (E : StackFiniteLocallyFreeModule F)
    (M : DifferentialStackModules F)
    (ε : (SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
      (stackFiniteLocallyFree_toEtale E) ≅ M)
    (lin : (dmModulePullback p hF hP).obj M ≅ (dmModulePullback a hF hP).obj M)
    (c : (stackFiniteLocallyFree_pullback a E).carrier ≅
      (stackFiniteLocallyFree_pullback p E).carrier)
    (hc : (dmModulePullback p hF hP).map ε.hom ≫ lin.hom ≫ (dmModulePullback a hF hP).map ε.inv ≫
        (show (dmModulePullback a hF hP).obj
          ((SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
            (stackFiniteLocallyFree_toEtale E)) ⟶
          (SheafOfModules.restrictScalars (structureSheafComparison P).hom).obj
            (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback a E)) from by
          unfold dmModulePullback
          exact stackFiniteLocallyFree_etalePullbackComparison a hF hP E) ≫
        (SheafOfModules.restrictScalars (structureSheafComparison P).hom).map
          (stackFiniteLocallyFree_toEtaleMap c.hom) =
        (show (dmModulePullback p hF hP).obj
          ((SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
            (stackFiniteLocallyFree_toEtale E)) ⟶
          (SheafOfModules.restrictScalars (structureSheafComparison P).hom).obj
            (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p E)) from by
          unfold dmModulePullback
          exact stackFiniteLocallyFree_etalePullbackComparison p hF hP E))
    (cell : (p ≫ t : P.toSchPseudofunctor ⟶ Q.toSchPseudofunctor) ≅ a ≫ t)
    (cart : IsTwoCartesianWithCell t t p a cell)
    (e : E.carrier ≅ (stackFiniteLocallyFree_pullback t D).carrier)
    (he : stackFiniteLocallyFree_pullbackMap a e.hom ≫
        stackModuleCellMap (W := P) (F := F) (Z := F) (X := Q) p t a t cell D =
      c.hom ≫ stackFiniteLocallyFree_pullbackMap p e.hom) :
    ∃ εD, IsQuotientModuleLinearization t p a hF hP D M εD cell lin := by
  let R := SheafOfModules.restrictScalars (structureSheafComparison P).hom
  let A := stackFiniteLocallyFree_pullback t D
  let b := stackModuleCellMap (W := P) (F := F) (Z := F) (X := Q) p t a t cell D
  let i := (SheafOfModules.restrictScalars (structureSheafComparison F).hom).mapIso
    (stackFiniteLocallyFree_toEtaleIso_of_carrierIso e)
  have nat (g : StackInGroupoids.Hom P F) :
      (dmModulePullback g hF hP).map i.hom ≫
        (show (dmModulePullback g hF hP).obj
          ((SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
            (stackFiniteLocallyFree_toEtale A)) ⟶
          (SheafOfModules.restrictScalars (structureSheafComparison P).hom).obj
            (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g A)) from by
          unfold dmModulePullback
          exact stackFiniteLocallyFree_etalePullbackComparison g hF hP A) =
      (show (dmModulePullback g hF hP).obj
          ((SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
            (stackFiniteLocallyFree_toEtale E)) ⟶
          (SheafOfModules.restrictScalars (structureSheafComparison P).hom).obj
            (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g E)) from by
          unfold dmModulePullback
          exact stackFiniteLocallyFree_etalePullbackComparison g hF hP E) ≫
        R.map (stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_pullbackMap g e.hom)) := by
    dsimp only [i, Functor.mapIso_hom]
    rw [stackFiniteLocallyFree_toEtaleIso_of_carrierIso_hom]
    exact stackFiniteLocallyFree_etalePullbackComparison_naturality_of_eq g hF hP
      (dmModulePullback g hF hP) (dmModulePullback_def g hF hP) e.hom
  have square :
      R.map (stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_pullbackMap a e.hom)) ≫
        R.map (stackFiniteLocallyFree_toEtaleMap b) =
      R.map (stackFiniteLocallyFree_toEtaleMap c.hom) ≫
        R.map (stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_pullbackMap p e.hom)) := by
    rw [← Functor.map_comp, ← Functor.map_comp,
      ← stackFiniteLocallyFree_toEtaleMap_comp (M₁ := stackFiniteLocallyFree_pullback a A),
      ← stackFiniteLocallyFree_toEtaleMap_comp (M₁ := stackFiniteLocallyFree_pullback p E)]
    exact congrArg (fun f => R.map (stackFiniteLocallyFree_toEtaleMap
      (M₀ := stackFiniteLocallyFree_pullback a E) (M₁ := stackFiniteLocallyFree_pullback p A) f)) he
  refine ⟨i.symm ≪≫ ε, ?_⟩
  rw [isQuotientModuleLinearization_iff]
  refine ⟨b, cart, isStackModuleCellMap_stackModuleCellMap
    (W := P) (F := F) (Z := F) (X := Q) p t a t cell D, ?_⟩
  apply (cancel_epi ((dmModulePullback p hF hP).mapIso i).hom).mp
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Functor.map_comp,
    Functor.mapIso_hom, Category.assoc]
  rw [← Category.assoc, ← Functor.map_comp, i.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp,
    ← Category.assoc ((dmModulePullback a hF hP).map i.hom), nat a, Category.assoc, square, nat p]
  simpa only [Category.assoc] using congrArg (fun f => f ≫
    R.map (stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_pullbackMap p e.hom))) hc

end HodgeAtoms
