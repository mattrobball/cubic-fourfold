module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.proper_pushforward_succ
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.first_chern_chow_operation_iter_proper_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.first_chern_chow_operation_iter_iso_congr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.chow_proper_pushforward_iso_congr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.chow_pushforward_comp_iso
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- First Chern cap transfer across a proper pushforward when the line `M` on the source
stack is isomorphic to the module pullback along `p` of the line `L` on the target stack
(the hypothesis `eiso` is that pullback, isomorphic to `M`): combine the projection
formula with iso-congruence. -/
private theorem chernIterProperPushforwardPullbackIso
    {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L]
    (M : SheafOfModules.{u + 1} (structureSheaf X.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor) M]
    (eiso : Nonempty (rationalSectionPullbackTarget p.left hX.1 hY.1 L ≅ M))
    (e : ℕ) (n : ℤ) (δ : rationalChowGroup X.X n) :
    chowProperPushforward K (n - (e : ℤ)) hX hY p hp
        (firstChernChowOperationIter X hX M e n δ) =
      firstChernChowOperationIter Y hY L e n (chowProperPushforward K n hX hY p hp δ) := by
  obtain ⟨ei⟩ := eiso
  haveI : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf X.X.toSchPseudofunctor)
      (rationalSectionPullbackTarget p.left hX.1 hY.1 L) :=
    isInvertible_rationalSectionPullbackTarget p.left hX.1 hY.1 L
      ‹TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L›
  have hgen := firstChernChowOperationIter_properPushforward hX hY p hp L e n δ
  have hiso := firstChernChowOperationIter_iso_congr X hX
    (rationalSectionPullbackTarget p.left hX.1 hY.1 L) M ei e n
  rw [← hiso]
  exact hgen

/-- Proper pushforward through a 2-commutative square is functorial: pushing along the two
right sides agrees. -/
private theorem properPushforwardThroughCommSquare
    {K : Type u} [Field K]
    {X Y Z W : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hZ : IsDeligneMumford Z.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Z ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Z)
    (hW : IsDeligneMumford W.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack W ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack W)
    (f : StackOver.Hom X Y) (g : StackOver.Hom Y Z)
    (f' : StackOver.Hom X W) (g' : StackOver.Hom W Z)
    (hf : IsProperMorphismDMStacks hX hY f) (hg : IsProperMorphismDMStacks hY hZ g)
    (hf' : IsProperMorphismDMStacks hX hW f') (hg' : IsProperMorphismDMStacks hW hZ g')
    (hcomm : Nonempty
      ((show X.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from f.left ≫ g.left) ≅
        (show X.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from f'.left ≫ g'.left)))
    (k : ℤ) (δ : rationalChowGroup X.X k) :
    chowProperPushforward K k hW hZ g' hg' (chowProperPushforward K k hX hW f' hf' δ) =
      chowProperPushforward K k hY hZ g hg (chowProperPushforward K k hX hY f hf δ) := by
  have hcomp := (chowProperPushforward_comp K k hX hY hZ f g hf hg).2
  have hcomp' := (chowProperPushforward_comp K k hX hW hZ f' g' hf' hg').2
  have hiso := chowProperPushforward_iso_congr hX hZ k _ _
    (dmStackProperComposition hX hY hZ f g hf hg)
    (dmStackProperComposition hX hW hZ f' g' hf' hg') hcomm
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← hcomp', ← hiso, hcomp]

/-- Positive-rank transfer identity across the pullback projective-bundle square, assembled
from the base-change step `properPushforward_succ`, Chern transfer across `uP`, and
pushforward functoriality. -/
private theorem properPushforwardSuccCase
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F : StackFiniteLocallyFreeModule Y.X) (r' : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r' + 1)
    (m : ℤ) (e : ℕ)
    (W : StackOver (Spec (CommRingCat.of K)))
    (hW : IsDeligneMumford W.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack W ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack W)
    (u : StackOver.Hom W Y) (hu : IsProperMorphismDMStacks hW hY u)
    (γ : rationalChowGroup W.X m)
    (huF' : ∀ (x : W.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((stackFiniteLocallyFree_pullback u.left F).pullback x).rank t = r' + 1) :
    let F_et := stackFiniteLocallyFree_toEtale F
    let hF_et := stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF
    let P := (stackProjectiveBundleStack Y hY.1 F_et hF_et)
    let p := (stackProjectiveBundleProj Y hY.1 F_et hF_et)
    let hP : IsDeligneMumford P.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack P ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack P :=
      ⟨stackProjectiveBundle_isDeligneMumford hY.1 F_et hF_et,
        HodgeAtoms.stackProjectiveBundle_isSeparated hY.1 hY.2.1 F_et hF_et,
        stackProjectiveBundle_isFiniteType hY.1 hY.2.2 F_et hF_et⟩
    let hpProper : IsProperMorphismDMStacks hP hY p :=
      stackProjectiveBundle_isProper hY F_et hF_et
    let hpFlat : IsFlatMorphismDMStacks p.left :=
      stackProjectiveBundle_isFlat hY.1 F_et hF_et
    let hpRelDim : IsPureRelativeDimensionDMStacks p.left r' :=
      stackProjectiveBundle_isPureRelativeDimension hY.1 F_et (Nat.succ_pos r') hF_et
    let taut := stackTautologicalLineSubbundle Y hY.1 F hF
    let O1_et := stackFiniteLocallyFree_toEtale taut.twisting
    let hO1_rank := stackFiniteLocallyFree_toEtale_hasRank hP.1 taut.twisting 1
      taut.twisting_rank_eq
    letI : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P.X.toSchPseudofunctor)
        O1_et := etaleModuleHasRank_one_isInvertible O1_et hO1_rank
    let uF_et := stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback u.left F)
    let huF_et := stackFiniteLocallyFree_toEtale_hasRank hW.1 _ (r' + 1) huF'
    let P' := (stackProjectiveBundleStack W hW.1 uF_et huF_et)
    let p' := (stackProjectiveBundleProj W hW.1 uF_et huF_et)
    let hP' : IsDeligneMumford P'.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack P' ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack P' :=
      ⟨stackProjectiveBundle_isDeligneMumford hW.1 uF_et huF_et,
        HodgeAtoms.stackProjectiveBundle_isSeparated hW.1 hW.2.1 uF_et huF_et,
        stackProjectiveBundle_isFiniteType hW.1 hW.2.2 uF_et huF_et⟩
    let hpProper' : IsProperMorphismDMStacks hP' hW p' :=
      stackProjectiveBundle_isProper hW uF_et huF_et
    let hpFlat' : IsFlatMorphismDMStacks p'.left :=
      stackProjectiveBundle_isFlat hW.1 uF_et huF_et
    let hpRelDim' : IsPureRelativeDimensionDMStacks p'.left r' :=
      stackProjectiveBundle_isPureRelativeDimension hW.1 uF_et (Nat.succ_pos r') huF_et
    let taut' := stackTautologicalLineSubbundle W hW.1 (stackFiniteLocallyFree_pullback u.left F) huF'
    let O1'_et := stackFiniteLocallyFree_toEtale taut'.twisting
    let hO1'_rank := stackFiniteLocallyFree_toEtale_hasRank hP'.1 taut'.twisting 1
      taut'.twisting_rank_eq
    letI : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P'.X.toSchPseudofunctor)
        O1'_et := etaleModuleHasRank_one_isInvertible O1'_et hO1'_rank
    chowProperPushforward K (m + (r' : ℤ) - (e : ℤ)) hW hY u hu
        (chowProperPushforward K (m + (r' : ℤ) - (e : ℤ)) hP' hW p' hpProper'
          (firstChernChowOperationIter P' hP' O1'_et e (m + (r' : ℤ))
            (rationalChowFlatPullback hP' hW p' hpFlat' r' hpRelDim' m γ))) =
      chowProperPushforward K (m + (r' : ℤ) - (e : ℤ)) hP hY p hpProper
        (firstChernChowOperationIter P hP O1_et e (m + (r' : ℤ))
          (rationalChowFlatPullback hP hY p hpFlat r' hpRelDim m
            (chowProperPushforward K m hW hY u hu γ))) := by
  intro F_et hF_et P p hP hpProper hpFlat hpRelDim taut O1_et hO1_rank
  intro uF_et huF_et P' p' hP' hpProper' hpFlat' hpRelDim' taut' O1'_et hO1'_rank
  haveI : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P.X.toSchPseudofunctor)
      O1_et := etaleModuleHasRank_one_isInvertible O1_et hO1_rank
  haveI : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P'.X.toSchPseudofunctor)
      O1'_et := etaleModuleHasRank_one_isInvertible O1'_et hO1'_rank
  simp only [F_et, hF_et, P, p, hP, hpProper, hpFlat, hpRelDim, taut, O1_et, hO1_rank,
    uF_et, huF_et, P', p', hP', hpProper', hpFlat', hpRelDim', taut', O1'_et, hO1'_rank]
  obtain ⟨uP, huP, hcomm, hO1, hbc⟩ :=
    properPushforward_succ Y hY F r' hF m W hW u hu γ huF'
  rw [← hbc,
    properPushforwardThroughCommSquare hP' hP hY hW uP p p' u huP hpProper hpProper' hu
      hcomm _ _,
    chernIterProperPushforwardPullbackIso _ _ uP huP _ _ hO1 e _ _]

/-- Segre operations satisfy the projection formula for proper pushforward. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.proper_pushforward"]
theorem segreOperations_properPushforward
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
    ∀ (Y' : StackOver (Spec (CommRingCat.of K)))
      (hY' : IsDeligneMumford Y'.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack Y' ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
      (u : StackOver.Hom Y' Y) (hu : IsProperMorphismDMStacks hY' hY u)
      (γ : rationalChowGroup Y'.X m),
      let uF := stackFiniteLocallyFree_pullback u.left F
      have huF : ∀ (x : Y'.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
          (uF.pullback x).rank t = r :=
        fun x t => hF ((Pseudofunctor.CoGrothendieck.map u.left).obj x) t
      chowProperPushforward K (m + (r : ℤ) - 1 - (e : ℤ)) hY' hY u hu
          ((segreOperationsDMStacks Y' hY' uF r huF).1 e m γ) =
        S e m (chowProperPushforward K m hY' hY u hu γ) := by
  classical
  intro S W hW u hu γ
  -- W : the base-changed stack, hW : its DM+separated+finite-type proof,
  -- u : the morphism W ⟶ Y, hu : properness of u, γ : the cycle class.
  cases r with
  | zero =>
    intro uF' huF'
    have hS : S = fun _ _ => 0 := rfl
    have hL : (segreOperationsDMStacks W hW uF' 0 huF').1 = fun _ _ => 0 := rfl
    rw [hS, hL]
    simp
  | succ r' =>
    intro uF' huF'
    -- the degree transport used inside the Segre definitions
    have hSY0 : m + (r' : ℤ) - (e : ℤ) = m + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ) := by
      push_cast; omega
    -- projective-bundle data, exactly as in the definitions
    let F_et := stackFiniteLocallyFree_toEtale F
    let hF_et := stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF
    let P := (stackProjectiveBundleStack Y hY.1 F_et hF_et)
    let p := (stackProjectiveBundleProj Y hY.1 F_et hF_et)
    let hP : IsDeligneMumford P.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack P ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack P :=
      ⟨stackProjectiveBundle_isDeligneMumford hY.1 F_et hF_et,
        HodgeAtoms.stackProjectiveBundle_isSeparated hY.1 hY.2.1 F_et hF_et,
        stackProjectiveBundle_isFiniteType hY.1 hY.2.2 F_et hF_et⟩
    let hpProper : IsProperMorphismDMStacks hP hY p :=
      stackProjectiveBundle_isProper hY F_et hF_et
    let hpFlat : IsFlatMorphismDMStacks p.left :=
      stackProjectiveBundle_isFlat hY.1 F_et hF_et
    let hpRelDim : IsPureRelativeDimensionDMStacks p.left r' :=
      stackProjectiveBundle_isPureRelativeDimension hY.1 F_et (Nat.succ_pos r') hF_et
    let taut := stackTautologicalLineSubbundle Y hY.1 F hF
    let O1_et := stackFiniteLocallyFree_toEtale taut.twisting
    let hO1_rank := stackFiniteLocallyFree_toEtale_hasRank hP.1 taut.twisting 1
      taut.twisting_rank_eq
    letI : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P.X.toSchPseudofunctor)
        O1_et := etaleModuleHasRank_one_isInvertible O1_et hO1_rank
    let uF_et := stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback u.left F)
    let huF_et := stackFiniteLocallyFree_toEtale_hasRank hW.1 _ (r' + 1) huF'
    let P' := (stackProjectiveBundleStack W hW.1 uF_et huF_et)
    let p' := (stackProjectiveBundleProj W hW.1 uF_et huF_et)
    let hP' : IsDeligneMumford P'.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack P' ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack P' :=
      ⟨stackProjectiveBundle_isDeligneMumford hW.1 uF_et huF_et,
        HodgeAtoms.stackProjectiveBundle_isSeparated hW.1 hW.2.1 uF_et huF_et,
        stackProjectiveBundle_isFiniteType hW.1 hW.2.2 uF_et huF_et⟩
    let hpProper' : IsProperMorphismDMStacks hP' hW p' :=
      stackProjectiveBundle_isProper hW uF_et huF_et
    let hpFlat' : IsFlatMorphismDMStacks p'.left :=
      stackProjectiveBundle_isFlat hW.1 uF_et huF_et
    let hpRelDim' : IsPureRelativeDimensionDMStacks p'.left r' :=
      stackProjectiveBundle_isPureRelativeDimension hW.1 uF_et (Nat.succ_pos r') huF_et
    let taut' := stackTautologicalLineSubbundle W hW.1 (stackFiniteLocallyFree_pullback u.left F) huF'
    let O1'_et := stackFiniteLocallyFree_toEtale taut'.twisting
    let hO1'_rank := stackFiniteLocallyFree_toEtale_hasRank hP'.1 taut'.twisting 1
      taut'.twisting_rank_eq
    letI : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P'.X.toSchPseudofunctor)
        O1'_et := etaleModuleHasRank_one_isInvertible O1'_et hO1'_rank
    -- both Segre evaluations, unfolded through the transport
    have hSY : S e m (chowProperPushforward K m hW hY u hu γ) =
        (((hSY0 ▸
            (LinearMap.id : rationalChowGroup Y.X (m + (r' : ℤ) - (e : ℤ)) →ₗ[ℚ]
              rationalChowGroup Y.X (m + (r' : ℤ) - (e : ℤ))) :
            rationalChowGroup Y.X (m + (r' : ℤ) - (e : ℤ)) →ₗ[ℚ]
              rationalChowGroup Y.X (m + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ)))
          (chowProperPushforward K (m + (r' : ℤ) - (e : ℤ)) hP hY p hpProper
            (firstChernChowOperationIter P hP O1_et e (m + (r' : ℤ))
              (rationalChowFlatPullback hP hY p hpFlat r' hpRelDim m
                (chowProperPushforward K m hW hY u hu γ)))))) := rfl
    have hSW : (segreOperationsDMStacks W hW uF' (r' + 1) huF').1 e m γ =
        (((hSY0 ▸
            (LinearMap.id : rationalChowGroup W.X (m + (r' : ℤ) - (e : ℤ)) →ₗ[ℚ]
              rationalChowGroup W.X (m + (r' : ℤ) - (e : ℤ))) :
            rationalChowGroup W.X (m + (r' : ℤ) - (e : ℤ)) →ₗ[ℚ]
              rationalChowGroup W.X (m + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ)))
          (chowProperPushforward K (m + (r' : ℤ) - (e : ℤ)) hP' hW p' hpProper'
            (firstChernChowOperationIter P' hP' O1'_et e (m + (r' : ℤ))
              (rationalChowFlatPullback hP' hW p' hpFlat' r' hpRelDim' m γ))))) := rfl
    -- the transport of the identity is a cast; pushforward commutes with casts
    have hcastY : ∀ {a b : ℤ} (h : a = b) (x : rationalChowGroup Y.X a),
        (((h ▸ (LinearMap.id : rationalChowGroup Y.X a →ₗ[ℚ] rationalChowGroup Y.X a) :
          rationalChowGroup Y.X a →ₗ[ℚ] rationalChowGroup Y.X b)) x) =
          cast (congrArg (rationalChowGroup Y.X) h) x := by
      intro a b h x
      cases h
      rfl
    have hcastW : ∀ {a b : ℤ} (h : a = b) (x : rationalChowGroup W.X a),
        (((h ▸ (LinearMap.id : rationalChowGroup W.X a →ₗ[ℚ] rationalChowGroup W.X a) :
          rationalChowGroup W.X a →ₗ[ℚ] rationalChowGroup W.X b)) x) =
          cast (congrArg (rationalChowGroup W.X) h) x := by
      intro a b h x
      cases h
      rfl
    have uCast : ∀ {a b : ℤ} (h : a = b) (x : rationalChowGroup W.X a),
        chowProperPushforward K b hW hY u hu (cast (congrArg (rationalChowGroup W.X) h) x) =
          cast (congrArg (rationalChowGroup Y.X) h)
            (chowProperPushforward K a hW hY u hu x) := by
      intro a b h x
      subst h
      rfl
    have hSYc : S e m (chowProperPushforward K m hW hY u hu γ) =
        cast (congrArg (rationalChowGroup Y.X) hSY0)
          (chowProperPushforward K (m + (r' : ℤ) - (e : ℤ)) hP hY p hpProper
            (firstChernChowOperationIter P hP O1_et e (m + (r' : ℤ))
              (rationalChowFlatPullback hP hY p hpFlat r' hpRelDim m
                (chowProperPushforward K m hW hY u hu γ)))) := by
      rw [hSY]
      exact hcastY hSY0 _
    have hSWc : (segreOperationsDMStacks W hW uF' (r' + 1) huF').1 e m γ =
        cast (congrArg (rationalChowGroup W.X) hSY0)
          (chowProperPushforward K (m + (r' : ℤ) - (e : ℤ)) hP' hW p' hpProper'
            (firstChernChowOperationIter P' hP' O1'_et e (m + (r' : ℤ))
              (rationalChowFlatPullback hP' hW p' hpFlat' r' hpRelDim' m γ))) := by
      rw [hSW]
      exact hcastW hSY0 _
    rw [hSWc, uCast hSY0 _, hSYc,
      properPushforwardSuccCase Y hY F r' hF m e W hW u hu γ huF']

end HodgeAtoms.Stack
