module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.api
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.recurrence_algebra
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.total_chow_group
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.first_chern_sub_multiple
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.first_chern_twisting
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.bundle_generator
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.quotient_line_geometry
import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_dm
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_finite_type
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_separated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.chow_pushforward_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.segre_low_rank_vanishing_succ

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- If `T z = -l z` and `L z - l z = q • π z'`, then `L w + T w = q • π w'` for `w = z` and
`w' = z'`. -/
private theorem add_eq_smul_of_sub_eq_smul {V V' G : Type*} [AddCommGroup G] [Module ℚ G]
    (L T l : V → G) (π : V' → G) (q : ℚ) {w z : V} {w' z' : V'} (hz : w = z) (hz' : w' = z')
    (hT : T z = -l z) (hq : L z - l z = q • π z') : L w + T w = q • π w' := by
  subst hz hz'
  rw [hT, ← sub_eq_add_neg, hq]

/-- Let `ι : P' ⟶ P` be proper, `M` a rank-one module on `P` and `M'` one on `P'` isomorphic to the
pullback of `M`. If `c` and `c'` are the negatives of the first Chern operations of `M` and `M'`,
then `ι` pushes `c'` forward to `c`. -/
private theorem neg_firstChern_pushforward {K : Type u} [Field K]
    {P' P : StackOver (Spec (CommRingCat.of K))}
    (hP' : IsDeligneMumford P'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack P' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack P')
    (hP : IsDeligneMumford P.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack P ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack P)
    (ι : StackOver.Hom P' P) (hι : IsProperMorphismDMStacks hP' hP ι)
    (M : StackFiniteLocallyFreeModule P.X) (M' : StackFiniteLocallyFreeModule P'.X)
    (hM : ∀ (x : P.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (M.pullback x).rank t = 1)
    [iM : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale M)]
    [iM' : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P'.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale M')]
    (e : Nonempty ((stackFiniteLocallyFree_pullback ι.left M).carrier ≅ M'.carrier)) (m : ℤ)
    (a : rationalChowGroup P'.X m)
    (c : rationalChowGroup P.X (m - 1)) (c' : rationalChowGroup P'.X (m - 1))
    (hc : c = -firstChernChowOperation P hP (stackFiniteLocallyFree_toEtale M) m
      (chowProperPushforward K m hP' hP ι hι a))
    (hc' : c' = -firstChernChowOperation P' hP' (stackFiniteLocallyFree_toEtale M') m a) :
    chowProperPushforward K (m - 1) hP' hP ι hι c' = c := by
  have l3 := etaleModuleHasRank_one_isInvertible _
    (stackFiniteLocallyFree_toEtale_hasRank hP'.1 (stackFiniteLocallyFree_pullback ι.left M)
      1 (fun x t => hM ((Pseudofunctor.CoGrothendieck.map ι.left).obj x) t))
  obtain ⟨e⟩ := e
  obtain ⟨e'⟩ := stackFiniteLocallyFree_toEtale_nonempty_iso e
  have h3 := @firstChernChowOperation_pushforward_toEtale K _ P' P hP' hP ι hι M iM l3 m a
  have h4 := LinearMap.congr_fun (@firstChernChowOperation_iso K _ P' hP' _ _ l3 iM' e' m) a
  have h5 := h3.trans (congrArg (chowProperPushforward K (m - 1) hP' hP ι hι) h4)
  rw [hc, hc', map_neg, h5]

/-- The hyperplane operators of `P(E')` and `P(E)` match under a proper map that pulls the
tautological line back to the tautological line. -/
theorem firstChernChowOperation_twisting_pushforward {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K))) (hY : IsDeligneMumford Y.X)
    (E E' : StackFiniteLocallyFreeModule Y.X) {ρ ρ' : ℕ}
    (hE : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E.pullback x).rank t = ρ)
    (hE' : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E'.pullback x).rank t = ρ')
    (taut : StackTautologicalLineSubbundle Y hY E hE)
    (taut' : StackTautologicalLineSubbundle Y hY E' hE') :
    let P := stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale E)
      (stackFiniteLocallyFree_toEtale_hasRank hY E ρ hE)
    let P' := stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale E')
      (stackFiniteLocallyFree_toEtale_hasRank hY E' ρ' hE')
    ∀ (hP : IsDeligneMumford P.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack P ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack P)
      (hP' : IsDeligneMumford P'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack P' ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack P')
      (ι : StackOver.Hom P' P) (hι : IsProperMorphismDMStacks hP' hP ι)
      (_ : Nonempty ((stackFiniteLocallyFree_pullback ι.left taut.line).carrier ≅
        taut'.line.carrier))
      (_ : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P.X.toSchPseudofunctor)
        (stackFiniteLocallyFree_toEtale taut.twisting))
      (_ : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P'.X.toSchPseudofunctor)
        (stackFiniteLocallyFree_toEtale taut'.twisting)) (m : ℤ) (a : rationalChowGroup P'.X m),
      chowProperPushforward K (m - 1) hP' hP ι hι
          (firstChernChowOperation P' hP' (stackFiniteLocallyFree_toEtale taut'.twisting) m a) =
        firstChernChowOperation P hP (stackFiniteLocallyFree_toEtale taut.twisting) m
          (chowProperPushforward K m hP' hP ι hι a) := by
  intro P P' hP hP' ι hι hline i1 i2 m a
  have l1 := etaleModuleHasRank_one_isInvertible _
    (stackFiniteLocallyFree_toEtale_hasRank hP.1 taut.line 1 taut.line_rank_eq)
  have l2 := etaleModuleHasRank_one_isInvertible _
    (stackFiniteLocallyFree_toEtale_hasRank hP'.1 taut'.line 1 taut'.line_rank_eq)
  exact @neg_firstChern_pushforward K _ P' P hP' hP ι hι taut.line taut'.line taut.line_rank_eq
    l1 l2 hline m a _ _
    (firstChernChowOperation_twisting Y hY E hE taut hP l1 i1 m
      (chowProperPushforward K m hP' hP ι hι a))
    (firstChernChowOperation_twisting Y hY E' hE' taut' hP' l2 i2 m a)

/-- The Segre operations of a sub-bundle `E'` of rank `r + 1` with quotient line `L` satisfy
`s_{k+1}(E') = s_{k+1}(E) + s_k(E) ∘ c₁(L)`, written in the total Chow group. -/
theorem segreOperations_quotientLine_recurrence_lof {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (E' E L : StackFiniteLocallyFreeModule Y.X) (r : ℕ)
    (hE' : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E'.pullback x).rank t = r + 1)
    (hE : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E.pullback x).rank t = r + 1 + 1)
    (hL : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (L.pullback x).rank t = 1)
    [iL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale L)]
    (iE : E'.carrier ⟶ E.carrier) (qL : E.carrier ⟶ L.carrier)
    (hcomp : stackFiniteLocallyFree_toEtaleMap iE ≫ stackFiniteLocallyFree_toEtaleMap qL = 0)
    (hseq : (ShortComplex.mk (stackFiniteLocallyFree_toEtaleMap iE)
      (stackFiniteLocallyFree_toEtaleMap qL) hcomp).ShortExact)
    (k : ℕ) (m : ℤ) (γ : rationalChowGroup Y.X m) :
    DirectSum.lof ℚ ℤ (rationalChowGroup Y.X) (m - ((k + 1 : ℕ) : ℤ))
        ((segreOperationsDMStacks Y hY E' (r + 1) hE').2 (k + 1) m γ) =
      DirectSum.lof ℚ ℤ (rationalChowGroup Y.X) (m - ((k + 1 : ℕ) : ℤ))
          ((segreOperationsDMStacks Y hY E (r + 1 + 1) hE).2 (k + 1) m γ) +
        DirectSum.lof ℚ ℤ (rationalChowGroup Y.X) (m - 1 - (k : ℤ))
          ((segreOperationsDMStacks Y hY E (r + 1 + 1) hE).2 k (m - 1)
            (firstChernChowOperation Y hY (stackFiniteLocallyFree_toEtale L) m γ)) := by
  let E_et := stackFiniteLocallyFree_toEtale E
  let hE_et := stackFiniteLocallyFree_toEtale_hasRank hY.1 E (r + 1 + 1) hE
  let E'_et := stackFiniteLocallyFree_toEtale E'
  let hE'_et := stackFiniteLocallyFree_toEtale_hasRank hY.1 E' (r + 1) hE'
  let P := stackProjectiveBundleStack Y hY.1 E_et hE_et
  let p := stackProjectiveBundleProj Y hY.1 E_et hE_et
  let P' := stackProjectiveBundleStack Y hY.1 E'_et hE'_et
  let p' := stackProjectiveBundleProj Y hY.1 E'_et hE'_et
  let taut := stackTautologicalLineSubbundle Y hY.1 E hE
  let taut' := stackTautologicalLineSubbundle Y hY.1 E' hE'
  have hP : IsDeligneMumford P.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack P ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack P :=
    ⟨stackProjectiveBundle_isDeligneMumford hY.1 E_et hE_et,
      HodgeAtoms.stackProjectiveBundle_isSeparated hY.1 hY.2.1 E_et hE_et,
      stackProjectiveBundle_isFiniteType hY.1 hY.2.2 E_et hE_et⟩
  have hP' : IsDeligneMumford P'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack P' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack P' :=
    ⟨stackProjectiveBundle_isDeligneMumford hY.1 E'_et hE'_et,
      HodgeAtoms.stackProjectiveBundle_isSeparated hY.1 hY.2.1 E'_et hE'_et,
      stackProjectiveBundle_isFiniteType hY.1 hY.2.2 E'_et hE'_et⟩
  have hp : IsProperMorphismDMStacks hP hY p := stackProjectiveBundle_isProper hY E_et hE_et
  have hp' : IsProperMorphismDMStacks hP' hY p' := stackProjectiveBundle_isProper hY E'_et hE'_et
  have hf : IsFlatMorphismDMStacks p.left := stackProjectiveBundle_isFlat hY.1 E_et hE_et
  have hf' : IsFlatMorphismDMStacks p'.left := stackProjectiveBundle_isFlat hY.1 E'_et hE'_et
  have hd : IsPureRelativeDimensionDMStacks p.left (r + 1) :=
    stackProjectiveBundle_isPureRelativeDimension hY.1 E_et (Nat.succ_pos (r + 1)) hE_et
  have hd' : IsPureRelativeDimensionDMStacks p'.left r :=
    stackProjectiveBundle_isPureRelativeDimension hY.1 E'_et (Nat.succ_pos r) hE'_et
  have hpL : ∀ (x : P.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((stackFiniteLocallyFree_pullback p.left L).pullback x).rank t = 1 := fun x t =>
    hL ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t
  haveI t1 : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale taut.twisting) := etaleModuleHasRank_one_isInvertible _
    (stackFiniteLocallyFree_toEtale_hasRank hP.1 taut.twisting 1 taut.twisting_rank_eq)
  haveI t2 : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P'.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale taut'.twisting) := etaleModuleHasRank_one_isInvertible _
    (stackFiniteLocallyFree_toEtale_hasRank hP'.1 taut'.twisting 1 taut'.twisting_rank_eq)
  haveI t3 : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale taut.line) := etaleModuleHasRank_one_isInvertible _
    (stackFiniteLocallyFree_toEtale_hasRank hP.1 taut.line 1 taut.line_rank_eq)
  haveI t4 : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left L)) :=
    etaleModuleHasRank_one_isInvertible _ (stackFiniteLocallyFree_toEtale_hasRank hP.1 _ 1 hpL)
  obtain ⟨ι, hι, T, e, hιp, he, heι, hline, hT⟩ := projectiveBundle_quotientLine_geometry Y hY
    (Nat.succ_pos (r + 1)) rfl E E' L hE hE' hL iE qL hcomp hseq hP hP'
  obtain ⟨push, hpush⟩ := directSum_exists_shift (fun d => d)
    (fun d => chowProperPushforward K d hP hY p hp)
  obtain ⟨push', hpush'⟩ := directSum_exists_shift (fun d => d)
    (fun d => chowProperPushforward K d hP' hY p' hp')
  obtain ⟨i, hi⟩ := directSum_exists_shift (fun d => d)
    (fun d => chowProperPushforward K d hP' hP ι hι)
  obtain ⟨pull, hpull⟩ := directSum_exists_shift (fun d => d + ((r + 1 : ℕ) : ℤ))
    (fun d => rationalChowFlatPullback hP hY p hf (r + 1) hd d)
  obtain ⟨pull', hpull'⟩ := directSum_exists_shift (fun d => d + (r : ℤ))
    (fun d => rationalChowFlatPullback hP' hY p' hf' r hd' d)
  obtain ⟨x, hx⟩ := directSum_exists_shift (fun d => d - 1)
    (fun d => firstChernChowOperation P hP (stackFiniteLocallyFree_toEtale taut.twisting) d)
  obtain ⟨x', hx'⟩ := directSum_exists_shift (fun d => d - 1)
    (fun d => firstChernChowOperation P' hP' (stackFiniteLocallyFree_toEtale taut'.twisting) d)
  obtain ⟨l, hl⟩ := directSum_exists_shift (fun d => d - 1) (fun d => firstChernChowOperation P hP
    (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left L)) d)
  obtain ⟨c, hc⟩ := directSum_exists_shift (fun d => d - 1)
    (fun d => firstChernChowOperation Y hY (stackFiniteLocallyFree_toEtale L) d)
  beta_reduce at hpush hpush' hi hpull hpull' hx hx' hl hc
  obtain ⟨hS, hs⟩ := segreOperationsDMStacks_lof Y hY E (r + 1) hE hP hp hf hd t1 push pull x
    hpush hpull hx
  obtain ⟨-, hs'⟩ := segreOperationsDMStacks_lof Y hY E' r hE' hP' hp' hf' hd' t2 push' pull' x'
    hpush' hpull' hx'
  have key := segre_recurrence_of_multiple push push' pull pull' i x l x' c r
    (directSum_eq_of_lof (push.comp i) push' fun d a => by
      rw [LinearMap.comp_apply, hi, hpush, hpush']
      exact congrArg _ (LinearMap.congr_fun (chowProperPushforward_comp_eq_of_iso hP' hP hY ι p p'
        hι hp hp' ⟨eqToIso hιp⟩ d) a).symm)
    (directSum_eq_of_lof (i.comp x') (x.comp i) fun d a => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hx', hi, hi, hx]
      exact congrArg _ (firstChernChowOperation_twisting_pushforward Y hY.1 E E' hE hE' taut taut'
        hP hP' ι hι hline t1 t2 d a))
    (directSum_eq_of_lof (l.comp pull) (pull.comp c) fun d a => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hpull, hl, hc, hpull]
      exact firstChernChowOperation_flatPullback_toEtale_lof hP hY p hf (r + 1) hd L d a)
    (directSum_eq_of_lof ((push.comp (x ^ r)).comp pull) 0 fun d a => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hS,
        segreLowRankVanishing_succ Y hY E (r + 1) hE d r a le_rfl, map_zero, LinearMap.zero_apply])
    (directSum_eq_of_lof ((push.comp (x ^ (r + 1))).comp pull) LinearMap.id fun d a => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply]
      refine (hs 0 d a).symm.trans ?_
      rw [segreOperationsDMStacks_zero_eq_id]
      exact directSum_lof_cast_id _ a)
    (directSum_eq_of_lof ((push'.comp (x' ^ r)).comp pull') LinearMap.id fun d a => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply]
      refine (hs' 0 d a).symm.trans ?_
      rw [segreOperationsDMStacks_zero_eq_id]
      exact directSum_lof_cast_id _ a)
    _ (totalChow_span_generators Y hY) (by
      rintro _ ⟨d, W, rfl⟩
      obtain ⟨Z, hZ, hZc⟩ := projectiveBundle_flatPullback_generator Y hY (Nat.succ_pos (r + 1))
        E hE d W
      obtain ⟨Z', hZ', hZc'⟩ := projectiveBundle_flatPullback_generator Y hY (Nat.succ_pos r)
        E' hE' d W
      obtain ⟨q, hq⟩ := firstChernChowOperation_sub_lof (iA := t3) (iB := t4) hP' hP ι hι
        taut.line_rank_eq hpL
        (taut.inclusion ≫ stackFiniteLocallyFree_pullbackMap p.left qL) T hT e he heι
        (d + ((r + 1 : ℕ) : ℤ)) (d + (r : ℤ)) (by push_cast; ring) Z Z' (fun S y hy => by
          have h1 := (hZ S _).1 hy
          refine (hZ' S y).2 ?_
          have h2 : ∀ g : StackInGroupoids.Hom P'.X Y.X, g = p'.left →
              W.1.W.objects.prop S ((g.app S).toFunctor.obj y) →
              W.1.W.objects.prop S ((p'.left.app S).toFunctor.obj y) := fun g hg h => hg ▸ h
          exact h2 _ hιp h1)
      refine ⟨q, ?_⟩
      rw [hpull, hpull', hl, hx, hi]
      exact add_eq_smul_of_sub_eq_smul
        (fun v => DirectSum.lof ℚ ℤ (rationalChowGroup P.X) (d + ((r + 1 : ℕ) : ℤ) - 1)
          (firstChernChowOperation P hP
            (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left L)) _ v))
        (fun v => DirectSum.lof ℚ ℤ (rationalChowGroup P.X) (d + ((r + 1 : ℕ) : ℤ) - 1)
          (firstChernChowOperation P hP (stackFiniteLocallyFree_toEtale taut.twisting) _ v))
        (fun v => DirectSum.lof ℚ ℤ (rationalChowGroup P.X) (d + ((r + 1 : ℕ) : ℤ) - 1)
          (firstChernChowOperation P hP (stackFiniteLocallyFree_toEtale taut.line) _ v))
        (fun v => DirectSum.lof ℚ ℤ (rationalChowGroup P.X) (d + (r : ℤ))
          (chowProperPushforward K (d + (r : ℤ)) hP' hP ι hι v)) q hZc hZc'
        ((congrArg (DirectSum.lof ℚ ℤ (rationalChowGroup P.X) (d + ((r + 1 : ℕ) : ℤ) - 1))
          (firstChernChowOperation_twisting Y hY.1 E hE taut hP t3 t1 _ _)).trans (map_neg _ _)) hq)
    k (DirectSum.lof ℚ ℤ (rationalChowGroup Y.X) m γ)
  rw [hs', hs, hs, ← hc]
  exact key

end HodgeAtoms.Stack
