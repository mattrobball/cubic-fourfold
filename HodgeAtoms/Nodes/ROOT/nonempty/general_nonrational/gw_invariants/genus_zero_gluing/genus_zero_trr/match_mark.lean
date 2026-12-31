module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.matched_step
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.label_fold
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_dilaton.step_comm
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_ofTrans.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso.two_iso
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.first_chern_on_integral
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack
open scoped Classical

/-- A single marked operation on the proper image of a matched cycle,
when its marked line is compared through an abstract line on the
matching stack to a line on the test stack. -/
@[blueprint "HodgeAtoms.trrMatch_step"]
theorem trrMatch_step (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {W T P : StackOver (Spec (.of ℂ))}
    (hW : IsSeparatedDMFiniteType W) (hT : IsSeparatedDMFiniteType T)
    (hP : IsSeparatedDMFiniteType P) (i : StackOver.Hom W T) (g : StackOver.Hom P T)
    (d : ℕ) (hi : IsStackRegularClosedImmersionOfCodimension d i.left)
    (hQ : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g i))
    (hM : IsSeparatedDMFiniteType (stableMapDMRealization Y n β))
    (p : StackOver.Hom (StackOver.twoFibreProduct g i) (stableMapDMRealization Y n β))
    (hp : IsProperMorphismDMStacks hQ hM p) (j : Fin n)
    (N : SheafOfModules.{1} (structureSheaf P.X.toSchPseudofunctor))
    [hN : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P.X.toSchPseudofunctor) N]
    (B : SheafOfModules.{1} (structureSheaf (StackOver.twoFibreProduct g i).X.toSchPseudofunctor))
    (v : Nonempty (B ≅ rationalSectionPullbackTarget
      (StackOver.twoFibreProductFst g i).left hQ.1 hP.1 N))
    (eB : Nonempty (B ≅ rationalSectionPullbackTarget p.left hQ.1 hM.1
      (stableMapPsiPowerCotangentModule Y n β hM.1
        (chosenStableMapMarkedCotangentPresentation Y n β hM.1) j)))
    {a b : ℤ} (ha : a - 1 = b) (z : rationalChowGroup P.X a) :
    stableMapPsiPowerStep Y n β j
      (Pi.single (a - (d : ℤ)) (chowProperPushforward ℂ _ hQ hM p hp
        (refinedGysin hW hT hP i g d hi a z))) =
    Pi.single (b - (d : ℤ)) (chowProperPushforward ℂ _ hQ hM p hp
      (refinedGysin hW hT hP i g d hi b
        (rationalChowReindex ha (firstChernChowOperation P hP N a z)))) := by
  have paste {C D : SheafOfModules.{1}
      (structureSheaf (StackOver.twoFibreProduct g i).X.toSchPseudofunctor)}
      (u : Nonempty (C ≅ B)) (w : Nonempty (D ≅ B)) : Nonempty (C ≅ D) :=
    ⟨Classical.choice u ≪≫ (Classical.choice w).symm⟩
  exact @trrMatched_step Y n β W T P hW hT hP i g d hi hQ hM p hp j N hN
    (@paste _ _ ⟨(Classical.choice eB).symm⟩ ⟨(Classical.choice v).symm⟩) a b ha z

/-- A comparison of two lines on a correspondence lifts to the intermediate
pullback line along a commuting triangle. -/
@[blueprint "HodgeAtoms.trrPullback_line"]
theorem trrPullback_line
    {Q P X : StackOver (Spec (CommRingCat.of ℂ))}
    (hQ : IsSeparatedDMFiniteType Q) (hP : IsSeparatedDMFiniteType P)
    (hX : IsSeparatedDMFiniteType X)
    (r : StackInGroupoids.Hom Q.X P.X) (x : StackInGroupoids.Hom P.X X.X)
    (f : StackInGroupoids.Hom Q.X X.X)
    (cell : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory (r.vcomp x) f))
    (A : SheafOfModules.{1} (structureSheaf X.X.toSchPseudofunctor))
    [hA : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor) A]
    (B : SheafOfModules.{1} (structureSheaf Q.X.toSchPseudofunctor))
    (e : Nonempty (B ≅ rationalSectionPullbackTarget f hQ.1 hX.1 A)) :
    ∃ N : SheafOfModules.{1} (structureSheaf P.X.toSchPseudofunctor),
      TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P.X.toSchPseudofunctor) N ∧
      Nonempty (N ≅ rationalSectionPullbackTarget x hP.1 hX.1 A) ∧
      Nonempty (B ≅ rationalSectionPullbackTarget r hQ.1 hP.1 N) := by
  obtain ⟨M, _, ⟨eM⟩⟩ := stackFiniteLocallyFree_ofEtale_rank_one hX.1 A
  let B' := stackFiniteLocallyFree_pullback x M
  obtain ⟨eY⟩ := stackFiniteLocallyFree_toEtale_pullback_iso x hX.1 hP.1 M
  let ePull := rationalSectionPullbackTarget_mapIso r hQ.1 hP.1 eY
  obtain ⟨eJX⟩ := stackFiniteLocallyFree_toEtale_pullback_iso r hP.1 hQ.1 B'
  obtain ⟨σIso⟩ := cell
  obtain ⟨ecar⟩ := stackFiniteLocallyFree_pullback_pullback_iso_of_twoIso r x f σIso M
  obtain ⟨eTo⟩ := stackFiniteLocallyFree_toEtale_nonempty_iso ecar
  obtain ⟨eZ⟩ := stackFiniteLocallyFree_toEtale_pullback_iso f hX.1 hQ.1 M
  have u : Nonempty (rationalSectionPullbackTarget r hQ.1 hP.1
        (rationalSectionPullbackTarget x hP.1 hX.1 (stackFiniteLocallyFree_toEtale M)) ≅
      rationalSectionPullbackTarget f hQ.1 hX.1 (stackFiniteLocallyFree_toEtale M)) :=
    ⟨ePull ≪≫ eJX ≪≫ eTo ≪≫ eZ.symm⟩
  refine ⟨rationalSectionPullbackTarget x hP.1 hX.1 A,
    isInvertible_rationalSectionPullbackTarget x hP.1 hX.1 A hA, ⟨Iso.refl _⟩, ?_⟩
  have paste {C D : SheafOfModules.{1} (structureSheaf Q.X.toSchPseudofunctor)}
      (a : Nonempty (B ≅ C)) (b : Nonempty (D ≅ C)) : Nonempty (B ≅ D) :=
    ⟨Classical.choice a ≪≫ (Classical.choice b).symm⟩
  exact @paste (rationalSectionPullbackTarget f hQ.1 hX.1 A)
    (rationalSectionPullbackTarget r hQ.1 hP.1 (rationalSectionPullbackTarget x hP.1 hX.1 A)) e
    ⟨rationalSectionPullbackTarget_mapIso r hQ.1 hP.1
      (rationalSectionPullbackTarget_mapIso x hP.1 hX.1 eM.symm) ≪≫
      Classical.choice u ≪≫ rationalSectionPullbackTarget_mapIso f hQ.1 hX.1 eM⟩

/-- A cap on a factor of the test stack descends to a marked operation
on the glued stable maps, given the line comparison on the matching stack. -/
@[blueprint "HodgeAtoms.trrMatch_mark"]
theorem trrMatch_mark (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {W T P : StackOver (Spec (.of ℂ))}
    (hW : IsSeparatedDMFiniteType W) (hT : IsSeparatedDMFiniteType T)
    (hP : IsSeparatedDMFiniteType P) (i : StackOver.Hom W T) (g : StackOver.Hom P T)
    (d : ℕ) (hi : IsStackRegularClosedImmersionOfCodimension d i.left)
    (hQ : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g i))
    (hM : IsSeparatedDMFiniteType (stableMapDMRealization Y n β))
    (p : StackOver.Hom (StackOver.twoFibreProduct g i) (stableMapDMRealization Y n β))
    (hp : IsProperMorphismDMStacks hQ hM p) (j : Fin n)
    {X : StackOver (Spec (.of ℂ))} (hX : IsSeparatedDMFiniteType X)
    (x : StackInGroupoids.Hom P.X X.X)
    (f : StackInGroupoids.Hom (StackOver.twoFibreProduct g i).X X.X)
    (cell : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      ((StackOver.twoFibreProductFst g i).left.vcomp x) f))
    (A : SheafOfModules.{1} (structureSheaf X.X.toSchPseudofunctor))
    [hA : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor) A]
    (e : Nonempty (rationalSectionPullbackTarget p.left hQ.1 hM.1
      (stableMapPsiPowerCotangentModule Y n β hM.1
        (chosenStableMapMarkedCotangentPresentation Y n β hM.1) j) ≅
      rationalSectionPullbackTarget f hQ.1 hX.1 A))
    {a b : ℤ} (ha : a - 1 = b) (z : rationalChowGroup P.X a) (z' : rationalChowGroup P.X b)
    (cap : ∀ (N : SheafOfModules.{1} (structureSheaf P.X.toSchPseudofunctor))
      [hN : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P.X.toSchPseudofunctor) N],
      (N ≅ rationalSectionPullbackTarget x hP.1 hX.1 A) →
      rationalChowReindex ha (@firstChernChowOperation ℂ _ P hP N hN a z) = z') :
    stableMapPsiPowerStep Y n β j
      (Pi.single (a - (d : ℤ)) (chowProperPushforward ℂ _ hQ hM p hp
        (refinedGysin hW hT hP i g d hi a z))) =
    Pi.single (b - (d : ℤ)) (chowProperPushforward ℂ _ hQ hM p hp
      (refinedGysin hW hT hP i g d hi b z')) := by
  obtain ⟨N, hN, ⟨u⟩, v⟩ := @trrPullback_line (StackOver.twoFibreProduct g i) P X hQ hP hX
    (StackOver.twoFibreProductFst g i).left x f cell A hA
    (rationalSectionPullbackTarget p.left hQ.1 hM.1
      (stableMapPsiPowerCotangentModule Y n β hM.1
        (chosenStableMapMarkedCotangentPresentation Y n β hM.1) j)) e
  have hs := @trrMatch_step Y n β W T P hW hT hP i g d hi hQ hM p hp j N hN _ v ⟨Iso.refl _⟩ a b ha z
  exact hs.trans (congrArg (fun r : rationalChowGroup P.X b =>
    (Pi.single (b - (d : ℤ)) (chowProperPushforward ℂ _ hQ hM p hp
      (refinedGysin hW hT hP i g d hi b r)) :
        ∀ t, rationalChowGroup (stableMapDMRealization Y n β).X t)) (@cap N hN u))

end HodgeAtoms
