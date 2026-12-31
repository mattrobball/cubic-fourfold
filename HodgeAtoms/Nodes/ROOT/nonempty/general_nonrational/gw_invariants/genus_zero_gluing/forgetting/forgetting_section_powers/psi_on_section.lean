module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power
public import HodgeAtoms.Nodes.def.chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.rational_section_pullback
public import HodgeAtoms.Nodes.def.chow.stack_rational_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.c1_push
import HodgeAtoms.Nodes.def.chern_operations_dm_stacks.whitney_formula.segre_divisor.first_chern_twisting

public section
open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- A marked psi class annihilates proper pushforwards along a morphism
on which the marked line becomes trivial. -/
theorem stableMapPsiPower_push_of_trivial
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {S : StackOver (Spec (.of ℂ))} (hS : IsSeparatedDMFiniteType S)
    (hM : IsSeparatedDMFiniteType (stableMapDMRealization Y n β))
    (s : StackOver.Hom S (stableMapDMRealization Y n β))
    (hs : IsProperMorphismDMStacks hS hM s) (i : Fin n)
    (triv : Nonempty (rationalSectionPullbackTarget s.left hS.1 hM.1
        (stableMapPsiPowerCotangentModule Y n β hM.1
          (chosenStableMapMarkedCotangentPresentation Y n β hM.1) i) ≅
      SheafOfModules.unit (structureSheaf S.X.toSchPseudofunctor)))
    (k : ℤ) (α : rationalChowGroup S.X k) :
    stableMapPsiPower Y n β i 1 k (chowProperPushforward ℂ k hS hM s hs α) = 0 := by
  let p := chosenStableMapMarkedCotangentPresentation Y n β hM.1
  let L := stableMapPsiPowerCotangentModule Y n β hM.1 p i
  have hL := stableMapPsiPowerCotangentModule_isInvertible Y n β hM.1 p i
  rw [stableMapPsiPower_eq.{0,0} Y n β hM.1, firstChernChowOperationIter_one_lof]
  exact firstChern_push_eq_zero hS hM s hs L hL triv k α

/-- When a marked line pulls back to a marked line, the corresponding
psi operations intertwine the proper pushforward in every degree. -/
theorem stableMapPsiPower_push_of_line_iso
    (Y : SmoothProjectiveComplexVariety) (m n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hS : IsSeparatedDMFiniteType (stableMapDMRealization Y m β))
    (hM : IsSeparatedDMFiniteType (stableMapDMRealization Y n β))
    (s : StackOver.Hom (stableMapDMRealization Y m β) (stableMapDMRealization Y n β))
    (hs : IsProperMorphismDMStacks hS hM s) (i : Fin m) (j : Fin n)
    (iso : Nonempty (rationalSectionPullbackTarget s.left hS.1 hM.1
        (stableMapPsiPowerCotangentModule Y n β hM.1
          (chosenStableMapMarkedCotangentPresentation Y n β hM.1) j) ≅
      stableMapPsiPowerCotangentModule Y m β hS.1
        (chosenStableMapMarkedCotangentPresentation Y m β hS.1) i))
    (k : ℤ) (α : rationalChowGroup (stableMapDMRealization Y m β).X k) :
    stableMapPsiPower Y n β j 1 k (chowProperPushforward ℂ k hS hM s hs α) =
      chowProperPushforward ℂ (k - ((1 : ℕ) : ℤ)) hS hM s hs
        (stableMapPsiPower Y m β i 1 k α) := by
  let p := chosenStableMapMarkedCotangentPresentation Y n β hM.1
  let q := chosenStableMapMarkedCotangentPresentation Y m β hS.1
  let L := stableMapPsiPowerCotangentModule Y n β hM.1 p j
  let N := stableMapPsiPowerCotangentModule Y m β hS.1 q i
  have hL := stableMapPsiPowerCotangentModule_isInvertible Y n β hM.1 p j
  have hN := stableMapPsiPowerCotangentModule_isInvertible Y m β hS.1 q i
  rw [stableMapPsiPower_eq.{0,0} Y n β hM.1, stableMapPsiPower_eq.{0,0} Y m β hS.1,
    firstChernChowOperationIter_one_lof, firstChernChowOperationIter_one_lof]
  exact firstChern_push_of_iso hS hM s hs L hL N hN iso k α

end HodgeAtoms.Stack
