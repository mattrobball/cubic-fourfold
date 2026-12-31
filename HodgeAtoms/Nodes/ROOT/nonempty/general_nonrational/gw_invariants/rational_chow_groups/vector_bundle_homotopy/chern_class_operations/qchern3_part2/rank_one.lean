module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.segre_rank_one_cast
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_iter_o1_push_core
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_iter_iso_pullback_chow
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.taut_twisting_is_pullback_dual
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_rank_one_isIso
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Along a flat proper isomorphism, signed iterates of a pullback line descend
to the corresponding signed iterates on the base. -/
private theorem firstChernIter_push_of_signed_pullback
    {K : Type u} [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y)
    (hfFlat : IsFlatMorphismDMStacks f.left)
    (hfDim : IsPureRelativeDimensionDMStacks f.left 0)
    (hfProper : IsProperMorphismDMStacks hX hY f)
    (hfIso : IsIso f.left)
    {O1 : SheafOfModules.{u + 1} (structureSheaf X.X.toSchPseudofunctor)}
    [instO1 : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor) O1]
    (L : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    [instL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L]
    (hTwist :
      let Lp := rationalSectionPullbackTarget f.left hX.1 hY.1 L
      ∃ (L' : SheafOfModules.{u + 1} (structureSheaf X.X.toSchPseudofunctor))
        (h' : TauCeti.SheafOfModules.IsInvertible
          (R := structureSheaf X.X.toSchPseudofunctor) L'),
        Nonempty (O1 ≅ L') ∧
        ∀ (e : ℕ) (k : ℤ) (δ : rationalChowGroup X.X k),
          @firstChernChowOperationIter K _ X hX L' h' e k δ =
            ((-1 : ℚ) ^ e) • @firstChernChowOperationIter K _ X hX Lp
              (isInvertible_rationalSectionPullbackTarget f.left hX.1 hY.1 L instL) e k δ)
    (m : ℤ) (e : ℕ) (γ : rationalChowGroup Y.X m) :
    cast (congrArg (rationalChowGroup Y.X)
        (show m + ((0 : ℕ) : ℤ) - (e : ℤ) = m - (e : ℤ) by omega))
      (chowProperPushforward K (m + ((0 : ℕ) : ℤ) - (e : ℤ)) hX hY f hfProper
        (firstChernChowOperationIter X hX O1 e (m + ((0 : ℕ) : ℤ))
          ((rationalChowFlatPullback hX hY f hfFlat 0 hfDim m) γ))) =
    ((-1 : ℚ) ^ e) • firstChernChowOperationIter Y hY L e m γ := by
  let Lp := rationalSectionPullbackTarget f.left hX.1 hY.1 L
  let invLp := isInvertible_rationalSectionPullbackTarget f.left hX.1 hY.1 L instL
  have hPull := @firstChernIter_iso_pullback_chow K _ X Y hX hY f hfFlat hfDim hfProper hfIso
    L instL Lp invLp rfl m e γ
  refine hTwist.elim fun L' h => ?_
  refine h.elim fun invL' hSign => ?_
  exact hSign.1.elim fun iso =>
    @firstChernIterO1_push_core K _ X Y hX hY f hfFlat hfDim hfProper hfIso
      O1 instO1 L' invL' Lp invLp L instL iso e (hSign.2 e) m γ hPull

/-- On the projective bundle of a rank-one étale module, push down the iterates
of any invertible sheaf satisfying the signed pullback identity. -/
private theorem rankOneProjectiveBundle_signed_push
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    (hL : EtaleModuleHasRank L 1)
    (m : ℤ) (e : ℕ) (γ : rationalChowGroup Y.X m) :
    let P := stackProjectiveBundleStack Y hY.1 L hL
    let p := stackProjectiveBundleProj Y hY.1 L hL
    let hP : IsDeligneMumford P.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack P ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack P :=
      ⟨stackProjectiveBundle_isDeligneMumford hY.1 L hL,
        stackProjectiveBundle_isSeparated hY.1 hY.2.1 L hL,
        stackProjectiveBundle_isFiniteType hY.1 hY.2.2 L hL⟩
    ∀ (O1 : SheafOfModules.{u + 1} (structureSheaf P.X.toSchPseudofunctor))
      [invO1 : TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf P.X.toSchPseudofunctor) O1],
    (let Lp := rationalSectionPullbackTarget p.left hP.1 hY.1 L
      ∃ (L' : SheafOfModules.{u + 1} (structureSheaf P.X.toSchPseudofunctor))
        (h' : TauCeti.SheafOfModules.IsInvertible
          (R := structureSheaf P.X.toSchPseudofunctor) L'),
        Nonempty (O1 ≅ L') ∧
        ∀ (e : ℕ) (m : ℤ) (γ : rationalChowGroup P.X m),
          @firstChernChowOperationIter K _ P hP L' h' e m γ =
            ((-1 : ℚ) ^ e) • @firstChernChowOperationIter K _ P hP Lp
              (isInvertible_rationalSectionPullbackTarget p.left hP.1 hY.1 L
                (etaleModuleHasRank_one_isInvertible L hL)) e m γ) →
    let hpProper : IsProperMorphismDMStacks hP hY p :=
      stackProjectiveBundle_isProper hY L hL
    let hpFlat : IsFlatMorphismDMStacks p.left :=
      stackProjectiveBundle_isFlat hY.1 L hL
    let hpDim : IsPureRelativeDimensionDMStacks p.left 0 :=
      stackProjectiveBundle_isPureRelativeDimension hY.1 L (Nat.succ_pos 0) hL
    let pull := rationalChowFlatPullback hP hY p hpFlat 0 hpDim m
    cast (congrArg (rationalChowGroup Y.X)
        (show m + ((0 : ℕ) : ℤ) - (e : ℤ) = m - (e : ℤ) by omega))
      (chowProperPushforward K (m + ((0 : ℕ) : ℤ) - (e : ℤ)) hP hY p hpProper
        (firstChernChowOperationIter P hP O1 e (m + ((0 : ℕ) : ℤ)) (pull γ))) =
    ((-1 : ℚ) ^ e) • @firstChernChowOperationIter K _ Y hY L
      (etaleModuleHasRank_one_isInvertible L hL) e m γ := by
  intro P p hP O1 invO1 hTwist
  exact @firstChernIter_push_of_signed_pullback K _ (stackProjectiveBundleStack Y hY.1 L hL)
    Y hP hY (stackProjectiveBundleProj Y hY.1 L hL)
    (stackProjectiveBundle_isFlat hY.1 L hL)
    (stackProjectiveBundle_isPureRelativeDimension hY.1 L (Nat.succ_pos 0) hL)
    (stackProjectiveBundle_isProper hY L hL)
    (stackProjectiveBundle_rank_one_isIso (Y := Y) hY.1 L hL)
    O1 invO1 L (etaleModuleHasRank_one_isInvertible L hL) hTwist m e γ

/-- For a rank-one module, Segre operations are signed powers of the first Chern operation. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.rank_one"]
theorem segreOperations_rankOne
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F : StackFiniteLocallyFreeModule Y.X)
    (r : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r)
    (m : ℤ) (e : ℕ) :
    let S := (segreOperationsDMStacks Y hY F r hF).1
    ∀ (hr : r = 1) (γ : rationalChowGroup Y.X m),
      let hF1 : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
          (F.pullback x).rank t = 1 :=
        fun x t => (hF x t).trans hr
      let F_et := stackFiniteLocallyFree_toEtale F
      let hF_rank := stackFiniteLocallyFree_toEtale_hasRank hY.1 F 1 hF1
      letI : TauCeti.SheafOfModules.IsInvertible
          (R := structureSheaf Y.X.toSchPseudofunctor) F_et :=
        etaleModuleHasRank_one_isInvertible F_et hF_rank
      cast (congrArg (rationalChowGroup Y.X)
          (by omega : m + (r : ℤ) - 1 - (e : ℤ) = m - (e : ℤ)))
        (S e m γ) =
      ((-1 : ℚ) ^ e) • firstChernChowOperationIter Y hY F_et e m γ := by
  intro S hr γ
  subst hr
  dsimp only
  refine (segreRankOne_cast Y hY F hF m e γ).trans ?_
  as_aux_lemma =>
    exact (@rankOneProjectiveBundle_signed_push K _ Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY.1 F 1 hF) m e γ
      (stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle Y hY.1 F hF).twisting)
      (etaleModuleHasRank_one_isInvertible _
        (stackFiniteLocallyFree_toEtale_hasRank
          (stackProjectiveBundle_isDeligneMumford hY.1 (stackFiniteLocallyFree_toEtale F)
            (stackFiniteLocallyFree_toEtale_hasRank hY.1 F 1 hF))
          (stackTautologicalLineSubbundle Y hY.1 F hF).twisting 1
          (stackTautologicalLineSubbundle Y hY.1 F hF).twisting_rank_eq))
      (tautTwisting_is_pullback_dual Y hY F hF))

end HodgeAtoms.Stack
