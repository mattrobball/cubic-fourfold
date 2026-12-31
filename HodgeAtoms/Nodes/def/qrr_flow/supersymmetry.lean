module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation.api
public import HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.rational_section_pullback
public import HodgeAtoms.Nodes.def.qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.first_chern_chow_operation_iter_proper_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.first_chern_chow_operation_iter_iso_congr
public import HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks_public.isInvertible_rationalSectionPullbackTarget
import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.change.stack_section_cotangent_module
import HodgeAtoms.Nodes.change.stack_section_cotangent_module.api
import StacksFrontier.AlgebraicGeometry.Spaces.ModulePushforwardChartRestriction
import StacksFrontier.CategoryTheory.Sites.Modules.InternalHomAndFlatness.NaiveCotangentSquare

/-!
# Supersymmetry of the flow twisted correlators under marking permutations

Conjunct 4 of `qrr_correlator_flow`: the flow twisted correlators are invariant under
permuting the markings, up to the Koszul sign of the permutation on the degrees of the
inserted basis elements.

This file contains the projection-formula half of the marking-permutation argument for the
psi-powers. The two missing geometric inputs are the reindexed tautological-curve
endomorphism covering the marking relabeling equivalence (used to identify the two marked
cotangent lines after pullback) and its flatness/base-change counterpart for the index
Chern character; until those are constructed, the last step is proved only modulo the
marked-cotangent-module identification, packaged as an isomorphism hypothesis.
-/

public noncomputable section

open CategoryTheory Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Pulling the marked cotangent module of the chosen presentation of the tautological curve
over `M_{0,n}(Y, β)` back along a stack endomorphism `r` gives the cotangent module of the
`r`-shifted section `σ_i ∘ r`, up to the structure-sheaf comparison. This reduces the comparison
of the two marked cotangent modules along a marking relabeling to the comparison of the
`r`-shifted section with the relabeled marked section. -/
theorem rationalSectionPullbackTarget_stableMapPsiPowerCotangentModule_iso
    (F : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))
    (hM : IsDeligneMumford (stableMapDMRealization F n β).X)
    (r : StackOver.Hom (stableMapDMRealization F n β) (stableMapDMRealization F n β))
    (i : Fin n) :
    Nonempty (rationalSectionPullbackTarget r.left hM hM
        (stableMapPsiPowerCotangentModule F n β hM
          (chosenStableMapMarkedCotangentPresentation F n β hM) i) ≅
      (SheafOfModules.restrictScalars.{1}
        (structureSheafComparison (stableMapDMRealization F n β).X).inv).obj
        (stackSectionCotangentModule hM
          (chosenStableMapMarkedCotangentPresentation F n β hM).hU
          (chosenStableMapMarkedCotangentPresentation F n β hM).π
          (Pseudofunctor.StrongTrans.vcomp r.left
            ((chosenStableMapMarkedCotangentPresentation F n β hM).σ i)))) := by
  have hcomp : SheafOfModules.restrictScalars.{1}
        (structureSheafComparison (stableMapDMRealization F n β).X).inv ⋙
        SheafOfModules.restrictScalars.{1}
          (structureSheafComparison (stableMapDMRealization F n β).X).hom = 𝟭 _ := by
    rw [Stacks.SheafOfModules.restrictScalars_comp, Iso.hom_inv_id]
    rfl
  have h1 : (SheafOfModules.restrictScalars.{1}
        (structureSheafComparison (stableMapDMRealization F n β).X).hom).obj
      (stableMapPsiPowerCotangentModule F n β hM
        (chosenStableMapMarkedCotangentPresentation F n β hM) i) =
        stackSectionCotangentModule hM
          (chosenStableMapMarkedCotangentPresentation F n β hM).hU
          (chosenStableMapMarkedCotangentPresentation F n β hM).π
          ((chosenStableMapMarkedCotangentPresentation F n β hM).σ i) := by
    rw [stableMapPsiPowerCotangentModule_def]
    rw [← Functor.comp_obj, hcomp, Functor.id_obj]
  have h1T : (SheafOfModules.restrictScalars.{1}
        (structureSheafComparison (stableMapDMRealization F n β).toOver.left).hom).obj
      (stableMapPsiPowerCotangentModule F n β hM
        (chosenStableMapMarkedCotangentPresentation F n β hM) i) =
        stackSectionCotangentModule hM
          (chosenStableMapMarkedCotangentPresentation F n β hM).hU
          (chosenStableMapMarkedCotangentPresentation F n β hM).π
          ((chosenStableMapMarkedCotangentPresentation F n β hM).σ i) := h1
  unfold rationalSectionPullbackTarget
  rw [h1T,
    stackSectionCotangentModule_eq hM
      (chosenStableMapMarkedCotangentPresentation F n β hM).hU
      (chosenStableMapMarkedCotangentPresentation F n β hM).π
      ((chosenStableMapMarkedCotangentPresentation F n β hM).σ i),
    stackSectionCotangentModule_eq hM
      (chosenStableMapMarkedCotangentPresentation F n β hM).hU
      (chosenStableMapMarkedCotangentPresentation F n β hM).π
      (Pseudofunctor.StrongTrans.vcomp r.left
        ((chosenStableMapMarkedCotangentPresentation F n β hM).σ i)),
    ← dmModulePullback_def r.left hM hM]
  exact ⟨(SheafOfModules.restrictScalars.{1}
    (structureSheafComparison (stableMapDMRealization F n β).X).inv).mapIso
    ((dmModulePullbackComp r.left
      ((chosenStableMapMarkedCotangentPresentation F n β hM).σ i) hM hM
      (chosenStableMapMarkedCotangentPresentation F n β hM).hU).app _)⟩

/-- The marking-permutation push-pull identity for psi-powers, modulo the identification of
the pulled-back marked cotangent module with the relabeled one. If `r` is a proper stack
endomorphism of `M_{0,n}(Y, β)` and the pullback of the `i`-th marked cotangent line along `r`
is isomorphic to the `σ i`-th marked cotangent line, then pushing `ψ_{σ i}^e ∩ α` forward along
`r` gives `ψ_i^e ∩ (r_* α)`: the projection formula for psi-powers under a marking
relabeling. -/
theorem stableMapPsiPower_relabel_pushforward_of_iso
    (F : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))
    (σ : Equiv.Perm (Fin n)) (i : Fin n) (e : ℕ) (m : ℤ)
    (r : StackOver.Hom (stableMapDMRealization F n β) (stableMapDMRealization F n β))
    (hrProper : IsProperMorphismDMStacks (stableMapDMRealization_dm F n β)
      (stableMapDMRealization_dm F n β) r)
    (hIso : Nonempty (rationalSectionPullbackTarget r.left
        (stableMapDMRealization_dm F n β).1 (stableMapDMRealization_dm F n β).1
        (stableMapPsiPowerCotangentModule F n β (stableMapDMRealization_dm F n β).1
          (chosenStableMapMarkedCotangentPresentation F n β
            (stableMapDMRealization_dm F n β).1) i) ≅
      stableMapPsiPowerCotangentModule F n β (stableMapDMRealization_dm F n β).1
        (chosenStableMapMarkedCotangentPresentation F n β
          (stableMapDMRealization_dm F n β).1) (σ i)))
    (α : rationalChowGroup (stableMapDMRealization F n β).X m) :
    chowProperPushforward ℂ (m - (e : ℤ)) (stableMapDMRealization_dm F n β)
        (stableMapDMRealization_dm F n β) r hrProper
        (stableMapPsiPower F n β (σ i) e m α) =
      stableMapPsiPower F n β i e m
        (chowProperPushforward ℂ m (stableMapDMRealization_dm F n β)
          (stableMapDMRealization_dm F n β) r hrProper α) := by
  obtain ⟨hpsi⟩ := hIso
  let hPullInst : TauCeti.SheafOfModules.IsInvertible.{1, 1, 1}
      (rationalSectionPullbackTarget r.left (stableMapDMRealization_dm F n β).1
        (stableMapDMRealization_dm F n β).1
        (stableMapPsiPowerCotangentModule F n β (stableMapDMRealization_dm F n β).1
          (chosenStableMapMarkedCotangentPresentation F n β
            (stableMapDMRealization_dm F n β).1) i)) :=
    isInvertible_rationalSectionPullbackTarget r.left (stableMapDMRealization_dm F n β).1
      (stableMapDMRealization_dm F n β).1
      (stableMapPsiPowerCotangentModule F n β (stableMapDMRealization_dm F n β).1
        (chosenStableMapMarkedCotangentPresentation F n β
          (stableMapDMRealization_dm F n β).1) i)
      (stableMapPsiPowerCotangentModule_isInvertible F n β (stableMapDMRealization_dm F n β).1
        (chosenStableMapMarkedCotangentPresentation F n β
          (stableMapDMRealization_dm F n β).1) i)
  rw [stableMapPsiPower_eq.{0, 0} F n β (stableMapDMRealization_dm F n β).1 (σ i) e m,
    stableMapPsiPower_eq.{0, 0} F n β (stableMapDMRealization_dm F n β).1 i e m]
  have hCongr := @firstChernChowOperationIter_iso_congr ℂ _ (stableMapDMRealization F n β)
    (stableMapDMRealization_dm F n β)
    (rationalSectionPullbackTarget r.left (stableMapDMRealization_dm F n β).1
      (stableMapDMRealization_dm F n β).1
      (stableMapPsiPowerCotangentModule F n β (stableMapDMRealization_dm F n β).1
        (chosenStableMapMarkedCotangentPresentation F n β
          (stableMapDMRealization_dm F n β).1) i))
    (stableMapPsiPowerCotangentModule F n β (stableMapDMRealization_dm F n β).1
      (chosenStableMapMarkedCotangentPresentation F n β
        (stableMapDMRealization_dm F n β).1) (σ i))
    hPullInst
    (stableMapPsiPowerCotangentModule_isInvertible F n β (stableMapDMRealization_dm F n β).1
      (chosenStableMapMarkedCotangentPresentation F n β
        (stableMapDMRealization_dm F n β).1) (σ i))
    hpsi e m
  exact (congrArg
      (fun f : rationalChowGroup (stableMapDMRealization F n β).X m →ₗ[ℚ]
          rationalChowGroup (stableMapDMRealization F n β).X (m - (e : ℤ)) =>
        chowProperPushforward ℂ (m - (e : ℤ)) (stableMapDMRealization_dm F n β)
          (stableMapDMRealization_dm F n β) r hrProper (f α)) hCongr.symm).trans
    (firstChernChowOperationIter_properPushforward (stableMapDMRealization_dm F n β)
      (stableMapDMRealization_dm F n β) r hrProper _ e m α)

end HodgeAtoms.Stack
