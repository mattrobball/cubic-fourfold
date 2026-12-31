module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.first_chern_iter_flat_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.segre_bundle_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.projective_bundle_pullback_sy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.open_immersion_pushforward_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.two_fibre_product_fst_flat_pure_dim
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.two_fibre_product_snd_is_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.two_fibre_product_is_separated_dm_finite_type
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Segre operations commute with flat pullback along projective bundle projections,
positive rank case. -/
@[blueprint "projective_bundle_pullback_succ"]
theorem segreOperations_projectiveBundlePullback_succ
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F : StackFiniteLocallyFreeModule Y.X)
    (r' : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r' + 1)
    (m : ℤ) (e : ℕ) :
    let S := (segreOperationsDMStacks Y hY F (r' + 1) hF).1
    ∀ {ρ : ℕ} (hρ : 1 ≤ ρ)
      (G : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
      (hG : EtaleModuleHasRank G ρ),
      let P := (stackProjectiveBundleStack Y hY.1 G hG)
      let p := (stackProjectiveBundleProj Y hY.1 G hG)
      let hP : IsDeligneMumford P.X ∧
          dmFiniteTypeProperStacks.IsSeparatedStack P ∧
          dmFiniteTypeProperStacks.IsFiniteTypeStack P :=
        ⟨stackProjectiveBundle_isDeligneMumford hY.1 G hG,
          HodgeAtoms.stackProjectiveBundle_isSeparated hY.1 hY.2.1 G hG,
          stackProjectiveBundle_isFiniteType hY.1 hY.2.2 G hG⟩
      let hpFlat : IsFlatMorphismDMStacks p.left :=
        stackProjectiveBundle_isFlat hY.1 G hG
      let hpDim : IsPureRelativeDimensionDMStacks p.left (ρ - 1) :=
        stackProjectiveBundle_isPureRelativeDimension hY.1 G (Nat.pos_of_ne_zero (by omega)) hG
      let pF := stackFiniteLocallyFree_pullback p.left F
      have hpF : ∀ (x : P.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
          (pF.pullback x).rank t = r' + 1 :=
        fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t
      ∀ γ : rationalChowGroup Y.X m,
        cast (congrArg (rationalChowGroup P.X)
            (by omega : m + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ) + ((ρ - 1 : ℕ) : ℤ) =
              m + ((ρ - 1 : ℕ) : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ)))
          (rationalChowFlatPullback hP hY p hpFlat (ρ - 1) hpDim
            (m + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ)) (S e m γ)) =
        (segreOperationsDMStacks P hP pF (r' + 1) hpF).1 e (m + ((ρ - 1 : ℕ) : ℤ))
          (rationalChowFlatPullback hP hY p hpFlat (ρ - 1) hpDim m γ) := by
  dsimp only
  intro ρ hρ G hG γ
  have hP : IsDeligneMumford (stackProjectiveBundleStack Y hY.1 G hG).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (stackProjectiveBundleStack Y hY.1 G hG) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (stackProjectiveBundleStack Y hY.1 G hG) :=
    ⟨stackProjectiveBundle_isDeligneMumford hY.1 G hG,
      HodgeAtoms.stackProjectiveBundle_isSeparated hY.1 hY.2.1 G hG,
      stackProjectiveBundle_isFiniteType hY.1 hY.2.2 G hG⟩
  have hpFlat : IsFlatMorphismDMStacks (stackProjectiveBundleProj Y hY.1 G hG).left :=
    stackProjectiveBundle_isFlat hY.1 G hG
  have hpDim : IsPureRelativeDimensionDMStacks (stackProjectiveBundleProj Y hY.1 G hG).left (ρ - 1) :=
    stackProjectiveBundle_isPureRelativeDimension hY.1 G (Nat.pos_of_ne_zero (by omega)) hG
  have hpF : ∀ (x : (stackProjectiveBundleStack Y hY.1 G hG).X.toSchPseudofunctor.CoGrothendieck)
      (t : x.base),
      ((stackFiniteLocallyFree_pullback (stackProjectiveBundleProj Y hY.1 G hG).left F).pullback x).rank t =
        r' + 1 :=
    fun x t => hF ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY.1 G hG).left).obj x) t
  have hQY : IsDeligneMumford
        (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale F)
          (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF)).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack
        (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale F)
          (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF)) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack
        (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale F)
          (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF)) :=
    ⟨stackProjectiveBundle_isDeligneMumford hY.1 (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF),
      HodgeAtoms.stackProjectiveBundle_isSeparated hY.1 hY.2.1 (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF),
      stackProjectiveBundle_isFiniteType hY.1 hY.2.2 (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF)⟩
  have hqProper : IsProperMorphismDMStacks hQY hY
      (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF)) :=
    stackProjectiveBundle_isProper hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF)
  have hqFlat : IsFlatMorphismDMStacks
      (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF)).left :=
    stackProjectiveBundle_isFlat hY.1 (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF)
  have hqDim : IsPureRelativeDimensionDMStacks
      (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF)).left r' :=
    stackProjectiveBundle_isPureRelativeDimension hY.1 (stackFiniteLocallyFree_toEtale F)
      (Nat.succ_pos r') (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF)
  haveI hO1 : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF)).X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle Y hY.1 F hF).twisting) :=
    etaleModuleHasRank_one_isInvertible _
      (stackFiniteLocallyFree_toEtale_hasRank hQY.1 (stackTautologicalLineSubbundle Y hY.1 F hF).twisting 1
        (stackTautologicalLineSubbundle Y hY.1 F hF).twisting_rank_eq)
  have hSY := projectiveBundlePullbackSY Y hY F r' hF m e γ
  have hX' : IsDeligneMumford
        (StackOver.twoFibreProduct
          (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale F)
            (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF))
          (stackProjectiveBundleProj Y hY.1 G hG)).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack
        (StackOver.twoFibreProduct
          (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale F)
            (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF))
          (stackProjectiveBundleProj Y hY.1 G hG)) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack
        (StackOver.twoFibreProduct
          (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale F)
            (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF))
          (stackProjectiveBundleProj Y hY.1 G hG)) :=
    twoFibreProduct_isSeparatedDMFiniteType_of_isTwoCartesian hY hP hQY
      (stackProjectiveBundleProj Y hY.1 G hG)
      (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF))
  have hp' : IsProperMorphismDMStacks hX' hP
      (StackOver.twoFibreProductSnd
        (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale F)
          (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF))
        (stackProjectiveBundleProj Y hY.1 G hG)) :=
    twoFibreProductSnd_isProper_of_isTwoCartesian hY hP hQY
      (stackProjectiveBundleProj Y hY.1 G hG)
      (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF)) hX' hqProper
  obtain ⟨hg'Flat, hg'Dim⟩ :=
    twoFibreProductFst_flat_pureDimension_of_isTwoCartesian hY hP hQY
      (stackProjectiveBundleProj Y hY.1 G hG)
      (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF)) hpFlat (ρ - 1) hpDim
  have hsq : IsTwoCartesian
      (StackOver.twoFibreProductFst
        (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale F)
          (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF))
        (stackProjectiveBundleProj Y hY.1 G hG)).left
      (StackOver.twoFibreProductSnd
        (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale F)
          (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF))
        (stackProjectiveBundleProj Y hY.1 G hG)).left
      (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF)).left
      (stackProjectiveBundleProj Y hY.1 G hG).left :=
    stackTwoFibreProductCartesianCell_isTwoCartesian
      (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF)).left
      (stackProjectiveBundleProj Y hY.1 G hG).left
  have hbase_apply : ∀ z : rationalChowGroup
        (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale F)
          (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF)).X
        (m + (r' : ℤ) - (e : ℤ)),
      rationalChowFlatPullback hP hY (stackProjectiveBundleProj Y hY.1 G hG) hpFlat (ρ - 1) hpDim
          (m + (r' : ℤ) - (e : ℤ))
          (chowProperPushforward K (m + (r' : ℤ) - (e : ℤ)) hQY hY
            (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale F)
              (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF)) hqProper z) =
        chowProperPushforward K (m + (r' : ℤ) - (e : ℤ) + ((ρ - 1 : ℕ) : ℤ)) hX' hP
          (StackOver.twoFibreProductSnd
            (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale F)
              (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF))
            (stackProjectiveBundleProj Y hY.1 G hG)) hp'
          (rationalChowFlatPullback hX' hQY
            (StackOver.twoFibreProductFst
              (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale F)
                (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF))
              (stackProjectiveBundleProj Y hY.1 G hG)) hg'Flat (ρ - 1) hg'Dim
            (m + (r' : ℤ) - (e : ℤ)) z) := by
    intro z
    exact openImmersionPushforward_baseChange Y (stackProjectiveBundleStack Y hY.1 G hG)
      (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF))
      (StackOver.twoFibreProduct
        (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale F)
          (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF))
        (stackProjectiveBundleProj Y hY.1 G hG))
      hY hP hQY hX' (stackProjectiveBundleProj Y hY.1 G hG)
      (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF))
      (StackOver.twoFibreProductSnd
        (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale F)
          (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF))
        (stackProjectiveBundleProj Y hY.1 G hG))
      (StackOver.twoFibreProductFst
        (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale F)
          (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF))
        (stackProjectiveBundleProj Y hY.1 G hG))
      (ρ - 1) hpFlat hpDim hqProper hp' hg'Flat hg'Dim hsq (m + (r' : ℤ) - (e : ℤ))
      (m + (r' : ℤ) - (e : ℤ) + ((ρ - 1 : ℕ) : ℤ)) rfl z
  have hchern := firstChernIterFlatPullback
    (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF)) hQY
    (StackOver.twoFibreProduct
      (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF))
      (stackProjectiveBundleProj Y hY.1 G hG)) hX'
    (StackOver.twoFibreProductFst
      (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF))
      (stackProjectiveBundleProj Y hY.1 G hG)) hg'Flat (ρ - 1) hg'Dim
    (stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle Y hY.1 F hF).twisting) e
    (m + (r' : ℤ))
    (rationalChowFlatPullback hQY hY
      (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF)) hqFlat r' hqDim m γ)
  obtain ⟨hX2, hp2, hg2Flat, hg2Dim, hA_eq⟩ :=
    segreBundleBaseChange Y hY F r' hF (ρ := ρ) hρ G hG
  have cast_flatPullback_comm : ∀ (A B : StackOver (Spec (CommRingCat.of K)))
      (hA : IsDeligneMumford A.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack A ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack A)
      (hB : IsDeligneMumford B.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack B ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack B)
      (g : StackOver.Hom A B) (hgFlat : IsFlatMorphismDMStacks g.left) (n : ℕ)
      (hgn : IsPureRelativeDimensionDMStacks g.left n) {a b : ℤ} (h : a = b)
      (x : rationalChowGroup B.X a),
      rationalChowFlatPullback hA hB g hgFlat n hgn b
          (cast (congrArg (rationalChowGroup B.X) h) x) =
        cast (congrArg (rationalChowGroup A.X) (by omega : a + (n : ℤ) = b + (n : ℤ)))
          (rationalChowFlatPullback hA hB g hgFlat n hgn a x) := by
    intro A B hA hB g hgFlat n hgn a b h x
    cases h
    rfl
  have cast_push_comm : ∀ (A B : StackOver (Spec (CommRingCat.of K)))
      (hA : IsDeligneMumford A.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack A ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack A)
      (hB : IsDeligneMumford B.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack B ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack B)
      (p : StackOver.Hom A B) (hp : IsProperMorphismDMStacks hA hB p)
      {a b : ℤ} (h : a = b) (x : rationalChowGroup A.X a),
      chowProperPushforward K b hA hB p hp (cast (congrArg (rationalChowGroup A.X) h) x) =
        cast (congrArg (rationalChowGroup B.X) h)
          (chowProperPushforward K a hA hB p hp x) := by
    intro A B hA hB p hp a b h x
    cases h
    rfl
  have hThelper : ∀ (Z : StackOver (Spec (CommRingCat.of K))) {a b c : ℤ}
      (h1 : a = b) (h2 : b = c) (h3 : a = c) (x : rationalChowGroup Z.X a),
      cast (congrArg (rationalChowGroup Z.X) h3) x =
        cast (congrArg (rationalChowGroup Z.X) h2)
          (cast (congrArg (rationalChowGroup Z.X) h1) x) := by
    intro Z a b c h1 h2 h3 x
    cases h1
    cases h2
    cases h3
    rfl
  have cast_self : ∀ (Z : StackOver (Spec (CommRingCat.of K))) {a : ℤ} (h : a = a)
      (x : rationalChowGroup Z.X a),
      cast (congrArg (rationalChowGroup Z.X) h) x = x := by
    intro Z a h x
    cases h
    rfl
  rw [hSY]
  rw [cast_flatPullback_comm (stackProjectiveBundleStack Y hY.1 G hG) Y hP hY
    (stackProjectiveBundleProj Y hY.1 G hG) hpFlat (ρ - 1) hpDim
    (by push_cast; omega : m + (r' : ℤ) - (e : ℤ) =
      m + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ))]
  rw [hbase_apply]
  rw [← cast_push_comm
    (StackOver.twoFibreProduct
      (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF))
      (stackProjectiveBundleProj Y hY.1 G hG))
    (stackProjectiveBundleStack Y hY.1 G hG) hX' hP
    (StackOver.twoFibreProductSnd
      (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF))
      (stackProjectiveBundleProj Y hY.1 G hG)) hp'
    (by omega : m + (r' : ℤ) - (e : ℤ) + ((ρ - 1 : ℕ) : ℤ) =
      m + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ) + ((ρ - 1 : ℕ) : ℤ))]
  rw [hThelper
    (StackOver.twoFibreProduct
      (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF))
      (stackProjectiveBundleProj Y hY.1 G hG))
    (by omega : m + (r' : ℤ) - (e : ℤ) + ((ρ - 1 : ℕ) : ℤ) =
      m + (r' : ℤ) + ((ρ - 1 : ℕ) : ℤ) - (e : ℤ))
    (by omega : m + (r' : ℤ) + ((ρ - 1 : ℕ) : ℤ) - (e : ℤ) =
      m + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ) + ((ρ - 1 : ℕ) : ℤ))
    (by omega : m + (r' : ℤ) - (e : ℤ) + ((ρ - 1 : ℕ) : ℤ) =
      m + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ) + ((ρ - 1 : ℕ) : ℤ))]
  rw [hchern]
  rw [cast_push_comm
    (StackOver.twoFibreProduct
      (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF))
      (stackProjectiveBundleProj Y hY.1 G hG))
    (stackProjectiveBundleStack Y hY.1 G hG) hX' hP
    (StackOver.twoFibreProductSnd
      (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF))
      (stackProjectiveBundleProj Y hY.1 G hG)) hp'
    (by omega : m + (r' : ℤ) + ((ρ - 1 : ℕ) : ℤ) - (e : ℤ) =
      m + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ) + ((ρ - 1 : ℕ) : ℤ))]
  rw [← hThelper (stackProjectiveBundleStack Y hY.1 G hG)
    (by omega : m + (r' : ℤ) + ((ρ - 1 : ℕ) : ℤ) - (e : ℤ) =
      m + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ) + ((ρ - 1 : ℕ) : ℤ))
    (by omega : m + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ) + ((ρ - 1 : ℕ) : ℤ) =
      m + ((ρ - 1 : ℕ) : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ))
    (by omega : m + (r' : ℤ) + ((ρ - 1 : ℕ) : ℤ) - (e : ℤ) =
      m + ((ρ - 1 : ℕ) : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ))]
  rw [← hA_eq m e γ]
  rw [← hThelper (stackProjectiveBundleStack Y hY.1 G hG)
    (by omega : m + ((ρ - 1 : ℕ) : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ) =
      m + (r' : ℤ) + ((ρ - 1 : ℕ) : ℤ) - (e : ℤ))
    (by omega : m + (r' : ℤ) + ((ρ - 1 : ℕ) : ℤ) - (e : ℤ) =
      m + ((ρ - 1 : ℕ) : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ))
    (by omega : m + ((ρ - 1 : ℕ) : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ) =
      m + ((ρ - 1 : ℕ) : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ))]
  rw [cast_self (stackProjectiveBundleStack Y hY.1 G hG)
    (by omega : m + ((ρ - 1 : ℕ) : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ) =
      m + ((ρ - 1 : ℕ) : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ))]

end HodgeAtoms.Stack
