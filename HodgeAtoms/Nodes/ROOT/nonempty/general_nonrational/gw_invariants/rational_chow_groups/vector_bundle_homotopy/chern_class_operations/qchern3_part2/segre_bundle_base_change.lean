module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.two_fibre_product_is_separated_dm_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.two_fibre_product_snd_is_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.two_fibre_product_fst_flat_pure_dim
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.segre_bundle_base_change_compare

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Compute the Segre operation on the fibre product of the projective bundles of
lines. The rank witness for `G` supplies finite locally free frames on the small
étale site. The first Chern operation uses the pullback of the dual tautological
subline, the same `twisting` bundle used in `segreOperationsDMStacks`. -/
@[blueprint "segre_bundle_base_change"]
theorem segreBundleBaseChange
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F : StackFiniteLocallyFreeModule Y.X)
    (r' : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r' + 1) :
    ∀ {ρ : ℕ} (hρ : 1 ≤ ρ)
      (G : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
      (hGFiniteLocallyFree : EtaleModuleHasRank G ρ),
      let P := stackProjectiveBundleStack Y hY.1 G hGFiniteLocallyFree
      let p := stackProjectiveBundleProj Y hY.1 G hGFiniteLocallyFree
      let hP : IsDeligneMumford P.X ∧
          dmFiniteTypeProperStacks.IsSeparatedStack P ∧
          dmFiniteTypeProperStacks.IsFiniteTypeStack P :=
        ⟨stackProjectiveBundle_isDeligneMumford hY.1 G hGFiniteLocallyFree,
          HodgeAtoms.stackProjectiveBundle_isSeparated hY.1 hY.2.1 G hGFiniteLocallyFree,
          stackProjectiveBundle_isFiniteType hY.1 hY.2.2 G hGFiniteLocallyFree⟩
      let hpFlat : IsFlatMorphismDMStacks p.left :=
        stackProjectiveBundle_isFlat hY.1 G hGFiniteLocallyFree
      let hpDim : IsPureRelativeDimensionDMStacks p.left (ρ - 1) :=
        stackProjectiveBundle_isPureRelativeDimension hY.1 G (Nat.pos_of_ne_zero (by omega)) hGFiniteLocallyFree
      let pF := stackFiniteLocallyFree_pullback p.left F
      have hpF : ∀ (x : P.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
          (pF.pullback x).rank t = r' + 1 :=
        fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t
      let F_et := stackFiniteLocallyFree_toEtale F
      let hF_et := stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF
      let QY := stackProjectiveBundleStack Y hY.1 F_et hF_et
      let q := stackProjectiveBundleProj Y hY.1 F_et hF_et
      let hQY : IsDeligneMumford QY.X ∧
          dmFiniteTypeProperStacks.IsSeparatedStack QY ∧
          dmFiniteTypeProperStacks.IsFiniteTypeStack QY :=
        ⟨stackProjectiveBundle_isDeligneMumford hY.1 F_et hF_et,
          HodgeAtoms.stackProjectiveBundle_isSeparated hY.1 hY.2.1 F_et hF_et,
          stackProjectiveBundle_isFiniteType hY.1 hY.2.2 F_et hF_et⟩
      let hqFlat : IsFlatMorphismDMStacks q.left :=
        stackProjectiveBundle_isFlat hY.1 F_et hF_et
      let hqDim : IsPureRelativeDimensionDMStacks q.left r' :=
        stackProjectiveBundle_isPureRelativeDimension hY.1 F_et (Nat.succ_pos r') hF_et
      let tautY := stackTautologicalLineSubbundle Y hY.1 F hF
      let twistY := stackFiniteLocallyFree_toEtale tautY.twisting
      let hO1_rankY := stackFiniteLocallyFree_toEtale_hasRank hQY.1 tautY.twisting 1
        tautY.twisting_rank_eq
      haveI : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf QY.X.toSchPseudofunctor)
          twistY := etaleModuleHasRank_one_isInvertible twistY hO1_rankY
      let X := StackOver.twoFibreProduct q p
      let g' : StackOver.Hom X QY := StackOver.twoFibreProductFst q p
      let p' : StackOver.Hom X P := StackOver.twoFibreProductSnd q p
      ∃ (hX' : IsDeligneMumford X.X ∧
            dmFiniteTypeProperStacks.IsSeparatedStack X ∧
            dmFiniteTypeProperStacks.IsFiniteTypeStack X)
        (hp' : IsProperMorphismDMStacks hX' hP p')
        (hg'Flat : IsFlatMorphismDMStacks g'.left)
        (hg'Dim : IsPureRelativeDimensionDMStacks g'.left (ρ - 1)),
        let twistX := rationalSectionPullbackTarget g'.left hX'.1 hQY.1 twistY
        haveI : TauCeti.SheafOfModules.IsInvertible
            (R := structureSheaf X.X.toSchPseudofunctor) twistX :=
          isInvertible_rationalSectionPullbackTarget g'.left hX'.1 hQY.1 twistY
            (inferInstanceAs (TauCeti.SheafOfModules.IsInvertible
              (R := structureSheaf QY.X.toSchPseudofunctor) twistY))
        ∀ (m : ℤ) (e : ℕ) (γ : rationalChowGroup Y.X m),
          cast (congrArg (rationalChowGroup P.X)
              (by omega : m + ((ρ - 1 : ℕ) : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ) =
                m + (r' : ℤ) + ((ρ - 1 : ℕ) : ℤ) - (e : ℤ)))
            ((segreOperationsDMStacks P hP pF (r' + 1) hpF).1 e (m + ((ρ - 1 : ℕ) : ℤ))
              (rationalChowFlatPullback hP hY p hpFlat (ρ - 1) hpDim m γ)) =
          chowProperPushforward K (m + (r' : ℤ) + ((ρ - 1 : ℕ) : ℤ) - (e : ℤ)) hX' hP p' hp'
            (firstChernChowOperationIter X hX' twistX e (m + (r' : ℤ) + ((ρ - 1 : ℕ) : ℤ))
              (rationalChowFlatPullback hX' hQY g' hg'Flat (ρ - 1) hg'Dim (m + (r' : ℤ))
                (rationalChowFlatPullback hQY hY q hqFlat r' hqDim m γ))) := by
  intro ρ hρ G hGFiniteLocallyFree
  exact segreAlongProperFlat Y hY F r' hF
    (stackProjectiveBundleStack Y hY.1 G hGFiniteLocallyFree)
    ⟨stackProjectiveBundle_isDeligneMumford hY.1 G hGFiniteLocallyFree,
      HodgeAtoms.stackProjectiveBundle_isSeparated hY.1 hY.2.1 G hGFiniteLocallyFree,
      stackProjectiveBundle_isFiniteType hY.1 hY.2.2 G hGFiniteLocallyFree⟩
    (stackProjectiveBundleProj Y hY.1 G hGFiniteLocallyFree)
    (stackProjectiveBundle_isProper hY G hGFiniteLocallyFree)
    (ρ - 1)
    (stackProjectiveBundle_isFlat hY.1 G hGFiniteLocallyFree)
    (stackProjectiveBundle_isPureRelativeDimension hY.1 G
      (Nat.pos_of_ne_zero (by omega)) hGFiniteLocallyFree)

end HodgeAtoms.Stack
