module

public import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks
import all HodgeAtoms.Nodes.«def».segre_operations_dm_stacks
import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks.segre_zero_eq_id_dm_stacks

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.c1_commutation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.proper_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.projective_bundle_pullback

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack
universe u

/-- The zeroth Segre operation is the identity in every rank. -/
theorem segreOperationsDMStacks_zero_eq_id
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F : StackFiniteLocallyFreeModule Y.X) (r : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r) (m : ℤ) :
    (segreOperationsDMStacks Y hY F r hF).2 0 m =
      (by simp : m = m - ((0 : ℕ) : ℤ)) ▸
        (LinearMap.id : rationalChowGroup Y.X m →ₗ[ℚ] rationalChowGroup Y.X m) := by
  cases r with
  | zero => simp only [segreOperationsDMStacks]
  | succ r => exact segreZero_eq_id_dm_stacks Y hY F (r + 1) (Nat.succ_pos r) hF m

/-- The positive indexed Segre operations vanish in rank zero. -/
theorem segreOperationsDMStacks_zero_succ_eq_zero
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F : StackFiniteLocallyFreeModule Y.X)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = 0) (i : ℕ) (m : ℤ) :
    (segreOperationsDMStacks Y hY F 0 hF).2 (i + 1) m = 0 := by
  simp only [segreOperationsDMStacks]

/-- The indexed Segre coefficients commute with first Chern operations, including rank zero. -/
theorem segreOperationsDMStacks_coeff_c1_commutes
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F : StackFiniteLocallyFreeModule Y.X) (r : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L]
    (m : ℤ) (i : ℕ) (γ : rationalChowGroup Y.X m) :
    cast (congrArg (rationalChowGroup Y.X)
      (by omega : m - (i : ℤ) - 1 = m - 1 - (i : ℤ)))
      (firstChernChowOperation Y hY L (m - (i : ℤ))
        ((segreOperationsDMStacks Y hY F r hF).2 i m γ)) =
      (segreOperationsDMStacks Y hY F r hF).2 i (m - 1)
        (firstChernChowOperation Y hY L m γ) := by
  have hCcast : ∀ {a b : ℤ} (h : a = b) (x : rationalChowGroup Y.X a),
      firstChernChowOperation Y hY L b
          (cast (congrArg (rationalChowGroup Y.X) h) x) =
        cast (congrArg (rationalChowGroup Y.X) (congrArg (fun z => z - 1) h))
          (firstChernChowOperation Y hY L a x) := by
    intro a b h x
    cases h
    rfl
  have hcastLinear : ∀ {a b : ℤ} (h : a = b) (x : rationalChowGroup Y.X a),
      ((h ▸ (LinearMap.id : rationalChowGroup Y.X a →ₗ[ℚ]
        rationalChowGroup Y.X a)) : rationalChowGroup Y.X a →ₗ[ℚ]
          rationalChowGroup Y.X b) x = cast (congrArg (rationalChowGroup Y.X) h) x := by
    intro a b h x
    cases h
    rfl
  cases r with
  | zero =>
    cases i with
    | zero =>
      simp only [segreOperationsDMStacks, hcastLinear]
      rw [hCcast (by simp : m = m - ((0 : ℕ) : ℤ)), cast_cast]
    | succ i =>
      simp only [segreOperationsDMStacks, LinearMap.zero_apply, map_zero]
      have hcastZero {a b : ℤ} (h : a = b) :
          cast (congrArg (rationalChowGroup Y.X) h) (0 : rationalChowGroup Y.X a) = 0 := by
        cases h
        rfl
      exact hcastZero (by omega)
  | succ r =>
    have hcoeff (a : ℤ) (j : ℕ) (x : rationalChowGroup Y.X a) :
        (segreOperationsDMStacks Y hY F (r + 1) hF).2 j a x =
          cast (congrArg (rationalChowGroup Y.X)
            (by push_cast; omega :
              a + ((r + 1 : ℕ) : ℤ) - 1 - ((r + j : ℕ) : ℤ) = a - (j : ℤ)))
            ((segreOperationsDMStacks Y hY F (r + 1) hF).1 (r + j) a x) := by
      dsimp only [segreOperationsDMStacks]
      simp only [LinearMap.comp_apply, hcastLinear]
    rw [hcoeff, hcoeff, hCcast (by push_cast; omega :
      m + ((r + 1 : ℕ) : ℤ) - 1 - ((r + i : ℕ) : ℤ) = m - (i : ℤ))]
    have h := segreOperations_c1Commutation Y hY F (r + 1) hF L m (r + i) γ
    have hOut : m - 1 + ((r + 1 : ℕ) : ℤ) - 1 - ((r + i : ℕ) : ℤ) =
        m - 1 - (i : ℤ) := by push_cast; omega
    simpa only [cast_cast] using
      congrArg (cast (congrArg (rationalChowGroup Y.X) hOut)) h

/-- The indexed Segre operations of two finite locally free modules commute. -/
theorem segreOperationsDMStacks_commute
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F : StackFiniteLocallyFreeModule Y.X) (r : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r)
    (G : StackFiniteLocallyFreeModule Y.X) (s : ℕ)
    (hG : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (G.pullback x).rank t = s)
    (a b : ℕ) (m : ℤ) (γ : rationalChowGroup Y.X m) :
    cast (congrArg (rationalChowGroup Y.X)
      (by omega : m - (b : ℤ) - (a : ℤ) = m - (a : ℤ) - (b : ℤ)))
      ((segreOperationsDMStacks Y hY F r hF).2 a (m - (b : ℤ))
        ((segreOperationsDMStacks Y hY G s hG).2 b m γ)) =
    (segreOperationsDMStacks Y hY G s hG).2 b (m - (a : ℤ))
      ((segreOperationsDMStacks Y hY F r hF).2 a m γ) := by
  have hidY : ∀ {p q : ℤ} (h : p = q) (x : rationalChowGroup Y.X p),
      (((h ▸ (LinearMap.id : rationalChowGroup Y.X p →ₗ[ℚ]
          rationalChowGroup Y.X p)) :
        rationalChowGroup Y.X p →ₗ[ℚ] rationalChowGroup Y.X q) x) =
        cast (congrArg (rationalChowGroup Y.X) h) x := by
    intro p q h x
    cases h
    rfl
  have hmergeY : ∀ {p q r' : ℤ} (h1 : p = q) (h2 : q = r')
      (x : rationalChowGroup Y.X p),
      cast (congrArg (rationalChowGroup Y.X) h2)
          (cast (congrArg (rationalChowGroup Y.X) h1) x) =
        cast (congrArg (rationalChowGroup Y.X) (h1.trans h2)) x := by
    intro p q r' h1 h2 x
    cases h1
    cases h2
    rfl
  have hcastZeroY : ∀ {p q : ℤ} (h : p = q),
      cast (congrArg (rationalChowGroup Y.X) h) (0 : rationalChowGroup Y.X p) = 0 := by
    intro p q h
    cases h
    rfl
  cases r with
  | zero =>
    have hcastS2F : ∀ (a : ℕ) {p q : ℤ} (h : p = q) (x : rationalChowGroup Y.X p),
        (segreOperationsDMStacks Y hY F 0 hF).2 a q
            (cast (congrArg (rationalChowGroup Y.X) h) x) =
          cast (congrArg (rationalChowGroup Y.X) (congrArg (fun z => z - (a : ℤ)) h))
            ((segreOperationsDMStacks Y hY F 0 hF).2 a p x) := by
      intro a p q h x
      cases h
      rfl
    have hcastS2G : ∀ (b : ℕ) {p q : ℤ} (h : p = q) (x : rationalChowGroup Y.X p),
        (segreOperationsDMStacks Y hY G s hG).2 b q
            (cast (congrArg (rationalChowGroup Y.X) h) x) =
          cast (congrArg (rationalChowGroup Y.X) (congrArg (fun z => z - (b : ℤ)) h))
            ((segreOperationsDMStacks Y hY G s hG).2 b p x) := by
      intro b p q h x
      cases h
      rfl
    cases a with
    | zero =>
      rw [segreOperationsDMStacks_zero_eq_id Y hY F 0 hF (m - (b : ℤ)),
        segreOperationsDMStacks_zero_eq_id Y hY F 0 hF m]
      simp only [hidY]
      exact (hmergeY (show m - (b : ℤ) = m - (b : ℤ) - ((0 : ℕ) : ℤ) by omega)
        (show m - (b : ℤ) - ((0 : ℕ) : ℤ) = m - ((0 : ℕ) : ℤ) - (b : ℤ) by omega) _).trans
        (hcastS2G b (show m = m - ((0 : ℕ) : ℤ) by simp) γ).symm
    | succ a' =>
      have hzF : ∀ (d : ℤ) (δ : rationalChowGroup Y.X d),
          (segreOperationsDMStacks Y hY F 0 hF).2 (a' + 1) d δ = 0 := by
        intro d δ
        simp only [segreOperationsDMStacks, LinearMap.zero_apply]
      rw [hzF (m - (b : ℤ)) ((segreOperationsDMStacks Y hY G s hG).2 b m γ), hzF m γ,
        map_zero]
      exact hcastZeroY (show m - (b : ℤ) - ((a' + 1 : ℕ) : ℤ) =
        m - ((a' + 1 : ℕ) : ℤ) - (b : ℤ) by push_cast; omega)
  | succ r' =>
    cases s with
    | zero =>
      have hcastS2F : ∀ (a : ℕ) {p q : ℤ} (h : p = q) (x : rationalChowGroup Y.X p),
          (segreOperationsDMStacks Y hY F (r' + 1) hF).2 a q
              (cast (congrArg (rationalChowGroup Y.X) h) x) =
            cast (congrArg (rationalChowGroup Y.X) (congrArg (fun z => z - (a : ℤ)) h))
              ((segreOperationsDMStacks Y hY F (r' + 1) hF).2 a p x) := by
        intro a p q h x
        cases h
        rfl
      cases b with
      | zero =>
        rw [segreOperationsDMStacks_zero_eq_id Y hY G 0 hG m,
          segreOperationsDMStacks_zero_eq_id Y hY G 0 hG (m - (a : ℤ))]
        simp only [hidY]
        exact (congrArg (cast (congrArg (rationalChowGroup Y.X)
          (show m - ((0 : ℕ) : ℤ) - (a : ℤ) = m - (a : ℤ) - ((0 : ℕ) : ℤ) by omega)))
          (hcastS2F a (show m = m - ((0 : ℕ) : ℤ) by simp) γ)).trans
          (hmergeY (congrArg (fun z => z - (a : ℤ))
            (show m = m - ((0 : ℕ) : ℤ) by simp))
            (show m - ((0 : ℕ) : ℤ) - (a : ℤ) = m - (a : ℤ) - ((0 : ℕ) : ℤ) by omega) _)
      | succ b' =>
        have hzG : ∀ (d : ℤ) (δ : rationalChowGroup Y.X d),
            (segreOperationsDMStacks Y hY G 0 hG).2 (b' + 1) d δ = 0 := by
          intro d δ
          simp only [segreOperationsDMStacks, LinearMap.zero_apply]
        rw [hzG m γ, map_zero, hzG (m - (a : ℤ))
          ((segreOperationsDMStacks Y hY F (r' + 1) hF).2 a m γ)]
        exact hcastZeroY (show m - ((b' + 1 : ℕ) : ℤ) - (a : ℤ) =
          m - (a : ℤ) - ((b' + 1 : ℕ) : ℤ) by push_cast; omega)
    | succ s' =>
      let G_et := stackFiniteLocallyFree_toEtale G
      let hG_et := stackFiniteLocallyFree_toEtale_hasRank hY.1 G (s' + 1) hG
      let Q := (stackProjectiveBundleStack Y hY.1 G_et hG_et)
      let q := (stackProjectiveBundleProj Y hY.1 G_et hG_et)
      let hQ : IsDeligneMumford Q.X ∧
          dmFiniteTypeProperStacks.IsSeparatedStack Q ∧
          dmFiniteTypeProperStacks.IsFiniteTypeStack Q :=
        ⟨stackProjectiveBundle_isDeligneMumford hY.1 G_et hG_et,
          HodgeAtoms.stackProjectiveBundle_isSeparated hY.1 hY.2.1 G_et hG_et,
          stackProjectiveBundle_isFiniteType hY.1 hY.2.2 G_et hG_et⟩
      let hqProper : IsProperMorphismDMStacks hQ hY q :=
        stackProjectiveBundle_isProper hY G_et hG_et
      let hqFlat : IsFlatMorphismDMStacks q.left :=
        stackProjectiveBundle_isFlat hY.1 G_et hG_et
      let hqDim : IsPureRelativeDimensionDMStacks q.left s' :=
        stackProjectiveBundle_isPureRelativeDimension hY.1 G_et (by omega) hG_et
      let tautG := stackTautologicalLineSubbundle Y hY.1 G hG
      let O1 := stackFiniteLocallyFree_toEtale tautG.twisting
      let hO1_rank := stackFiniteLocallyFree_toEtale_hasRank hQ.1 tautG.twisting 1
        tautG.twisting_rank_eq
      letI : TauCeti.SheafOfModules.IsInvertible
          (R := structureSheaf Q.X.toSchPseudofunctor) O1 :=
        etaleModuleHasRank_one_isInvertible O1 hO1_rank
      let qF := stackFiniteLocallyFree_pullback q.left F
      have hqF : ∀ (x : Q.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
          (qF.pullback x).rank t = r' + 1 :=
        fun x t => hF ((Pseudofunctor.CoGrothendieck.map q.left).obj x) t
      have hidQ : ∀ {p q' : ℤ} (h : p = q') (x : rationalChowGroup Q.X p),
          (((h ▸ (LinearMap.id : rationalChowGroup Q.X p →ₗ[ℚ]
              rationalChowGroup Q.X p)) :
            rationalChowGroup Q.X p →ₗ[ℚ] rationalChowGroup Q.X q') x) =
            cast (congrArg (rationalChowGroup Q.X) h) x := by
        intro p q' h x
        cases h
        rfl
      have hmergeQ : ∀ {p q' r'' : ℤ} (h1 : p = q') (h2 : q' = r'')
          (x : rationalChowGroup Q.X p),
          cast (congrArg (rationalChowGroup Q.X) h2)
              (cast (congrArg (rationalChowGroup Q.X) h1) x) =
            cast (congrArg (rationalChowGroup Q.X) (h1.trans h2)) x := by
        intro p q' r'' h1 h2 x
        cases h1
        cases h2
        rfl
      have hcast_cancelY : ∀ {p q' : ℤ} (h : p = q') (z : rationalChowGroup Y.X p),
          cast (congrArg (rationalChowGroup Y.X) h.symm)
            (cast (congrArg (rationalChowGroup Y.X) h) z) = z := by
        intro p q' h z
        cases h
        rfl
      have hcast_selfY : ∀ {p : ℤ} (h : p = p) (z : rationalChowGroup Y.X p),
          cast (congrArg (rationalChowGroup Y.X) h) z = z := by
        intro p h z
        cases h
        rfl
      have hcast_symmQ : ∀ {p q' : ℤ} (h : p = q') (x : rationalChowGroup Q.X p)
          (y : rationalChowGroup Q.X q'),
          cast (congrArg (rationalChowGroup Q.X) h) x = y →
          cast (congrArg (rationalChowGroup Q.X) h.symm) y = x := by
        intro p q' h x y hh
        cases h
        exact hh.symm
      have hcastSQ : ∀ {p q' : ℤ} (h : p = q') (x : rationalChowGroup Q.X p),
          (segreOperationsDMStacks Q hQ qF (r' + 1) hqF).1 (r' + a) q'
              (cast (congrArg (rationalChowGroup Q.X) h) x) =
            cast (congrArg (rationalChowGroup Q.X)
              (congrArg (fun z => z + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ)) h))
              ((segreOperationsDMStacks Q hQ qF (r' + 1) hqF).1 (r' + a) p x) := by
        intro p q' h x
        cases h
        rfl
      have hcastC1Q : ∀ {p q' : ℤ} (h : p = q') (x : rationalChowGroup Q.X p),
          firstChernChowOperation Q hQ O1 q'
              (cast (congrArg (rationalChowGroup Q.X) h) x) =
            cast (congrArg (rationalChowGroup Q.X) (congrArg (fun z => z - 1) h))
              (firstChernChowOperation Q hQ O1 p x) := by
        intro p q' h x
        cases h
        rfl
      have hcastIterQ : ∀ (t : ℕ) {p q' : ℤ} (h : p = q')
          (x : rationalChowGroup Q.X p),
          firstChernChowOperationIter Q hQ O1 t q'
              (cast (congrArg (rationalChowGroup Q.X) h) x) =
            cast (congrArg (rationalChowGroup Q.X) (congrArg (fun z => z - (t : ℤ)) h))
              (firstChernChowOperationIter Q hQ O1 t p x) := by
        intro t p q' h x
        cases h
        rfl
      have hcastPushQ : ∀ {p q' : ℤ} (h : p = q') (z : rationalChowGroup Q.X p),
          chowProperPushforward K q' hQ hY q hqProper
              (cast (congrArg (rationalChowGroup Q.X) h) z) =
            cast (congrArg (rationalChowGroup Y.X) h)
              (chowProperPushforward K p hQ hY q hqProper z) := by
        intro p q' h z
        cases h
        rfl
      have hcastSF1 : ∀ {p q' : ℤ} (h : p = q') (x : rationalChowGroup Y.X p),
          (segreOperationsDMStacks Y hY F (r' + 1) hF).1 (r' + a) q'
              (cast (congrArg (rationalChowGroup Y.X) h) x) =
            cast (congrArg (rationalChowGroup Y.X)
              (congrArg (fun z => z + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ)) h))
              ((segreOperationsDMStacks Y hY F (r' + 1) hF).1 (r' + a) p x) := by
        intro p q' h x
        cases h
        rfl
      have hcastSG1 : ∀ {p q' : ℤ} (h : p = q') (x : rationalChowGroup Y.X p),
          (segreOperationsDMStacks Y hY G (s' + 1) hG).1 (s' + b) q'
              (cast (congrArg (rationalChowGroup Y.X) h) x) =
            cast (congrArg (rationalChowGroup Y.X)
              (congrArg (fun z => z + ((s' + 1 : ℕ) : ℤ) - 1 - ((s' + b : ℕ) : ℤ)) h))
              ((segreOperationsDMStacks Y hY G (s' + 1) hG).1 (s' + b) p x) := by
        intro p q' h x
        cases h
        rfl
      have hcoeffF : ∀ (a' : ℕ) (d : ℤ) (x : rationalChowGroup Y.X d),
          (segreOperationsDMStacks Y hY F (r' + 1) hF).2 a' d x =
            cast (congrArg (rationalChowGroup Y.X)
              (by push_cast; omega :
                d + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a' : ℕ) : ℤ) = d - (a' : ℤ)))
              ((segreOperationsDMStacks Y hY F (r' + 1) hF).1 (r' + a') d x) := by
        intro a' d x
        dsimp only [segreOperationsDMStacks]
        simp only [LinearMap.comp_apply, hidY]
      have hcoeffG : ∀ (b' : ℕ) (d : ℤ) (x : rationalChowGroup Y.X d),
          (segreOperationsDMStacks Y hY G (s' + 1) hG).2 b' d x =
            cast (congrArg (rationalChowGroup Y.X)
              (by push_cast; omega :
                d + ((s' + 1 : ℕ) : ℤ) - 1 - ((s' + b' : ℕ) : ℤ) = d - (b' : ℤ)))
              ((segreOperationsDMStacks Y hY G (s' + 1) hG).1 (s' + b') d x) := by
        intro b' d x
        dsimp only [segreOperationsDMStacks]
        simp only [LinearMap.comp_apply, hidY]
      have hPush : ∀ (d : ℤ) (β : rationalChowGroup Q.X d),
          chowProperPushforward K (d + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ))
              hQ hY q hqProper
              ((segreOperationsDMStacks Q hQ qF (r' + 1) hqF).1 (r' + a) d β) =
            (segreOperationsDMStacks Y hY F (r' + 1) hF).1 (r' + a) d
              (chowProperPushforward K d hQ hY q hqProper β) :=
        fun d β => segreOperations_properPushforward Y hY F (r' + 1) hF d (r' + a)
          Q hQ q hqProper β
      have hPull : ∀ (d : ℤ) (δ : rationalChowGroup Y.X d),
          cast (congrArg (rationalChowGroup Q.X)
            (by omega : d + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ) + (s' : ℤ) =
              d + (s' : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ)))
            (rationalChowFlatPullback hQ hY q hqFlat s' hqDim
              (d + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ))
              ((segreOperationsDMStacks Y hY F (r' + 1) hF).1 (r' + a) d δ)) =
          (segreOperationsDMStacks Q hQ qF (r' + 1) hqF).1 (r' + a) (d + (s' : ℤ))
            (rationalChowFlatPullback hQ hY q hqFlat s' hqDim d δ) :=
        fun d δ => segreOperations_projectiveBundlePullback Y hY F (r' + 1) hF d
          (r' + a) (show 1 ≤ s' + 1 by omega) G_et hG_et δ
      have hIterComm : ∀ (t : ℕ) (d : ℤ) (δ : rationalChowGroup Q.X d),
          cast (congrArg (rationalChowGroup Q.X)
            (by omega : (d - (t : ℤ)) + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ) =
              d + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ) - (t : ℤ)))
            ((segreOperationsDMStacks Q hQ qF (r' + 1) hqF).1 (r' + a) (d - (t : ℤ))
              (firstChernChowOperationIter Q hQ O1 t d δ)) =
          firstChernChowOperationIter Q hQ O1 t
            (d + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ))
            ((segreOperationsDMStacks Q hQ qF (r' + 1) hqF).1 (r' + a) d δ) := by
        intro t
        induction t with
        | zero =>
          intro d δ
          have hiter0 : ∀ (u : ℤ) (h : u = u - ((0 : ℕ) : ℤ))
              (z : rationalChowGroup Q.X u),
              firstChernChowOperationIter Q hQ O1 0 u z =
                cast (congrArg (rationalChowGroup Q.X) h) z := by
            intro u h z
            simp only [firstChernChowOperationIter]
            exact hidQ h z
          calc cast (congrArg (rationalChowGroup Q.X)
                (by omega : (d - ((0 : ℕ) : ℤ)) + ((r' + 1 : ℕ) : ℤ) - 1 -
                  ((r' + a : ℕ) : ℤ) =
                  d + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ) - ((0 : ℕ) : ℤ)))
                ((segreOperationsDMStacks Q hQ qF (r' + 1) hqF).1 (r' + a)
                  (d - ((0 : ℕ) : ℤ)) (firstChernChowOperationIter Q hQ O1 0 d δ))
              = cast (congrArg (rationalChowGroup Q.X)
                  (by omega : (d - ((0 : ℕ) : ℤ)) + ((r' + 1 : ℕ) : ℤ) - 1 -
                    ((r' + a : ℕ) : ℤ) =
                    d + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ) - ((0 : ℕ) : ℤ)))
                  (cast (congrArg (rationalChowGroup Q.X)
                    (congrArg (fun z => z + ((r' + 1 : ℕ) : ℤ) - 1 -
                      ((r' + a : ℕ) : ℤ)) (show d = d - ((0 : ℕ) : ℤ) by simp)))
                    ((segreOperationsDMStacks Q hQ qF (r' + 1) hqF).1 (r' + a) d δ)) := by
                rw [hiter0 d (by simp) δ,
                  hcastSQ (show d = d - ((0 : ℕ) : ℤ) by simp) δ]
            _ = cast (congrArg (rationalChowGroup Q.X)
                  (by omega : d + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ) =
                    d + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ) - ((0 : ℕ) : ℤ)))
                  ((segreOperationsDMStacks Q hQ qF (r' + 1) hqF).1 (r' + a) d δ) :=
                hmergeQ (congrArg (fun z => z + ((r' + 1 : ℕ) : ℤ) - 1 -
                    ((r' + a : ℕ) : ℤ)) (show d = d - ((0 : ℕ) : ℤ) by simp))
                  (show (d - ((0 : ℕ) : ℤ)) + ((r' + 1 : ℕ) : ℤ) - 1 -
                    ((r' + a : ℕ) : ℤ) =
                    d + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ) -
                      ((0 : ℕ) : ℤ) by omega) _
            _ = firstChernChowOperationIter Q hQ O1 0
                  (d + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ))
                  ((segreOperationsDMStacks Q hQ qF (r' + 1) hqF).1 (r' + a) d δ) :=
                (hiter0 _ (by simp) _).symm
        | succ t ih =>
          intro d δ
          have hiterSucc : ∀ (u : ℤ) (h : u - (t : ℤ) - 1 = u - ((t + 1 : ℕ) : ℤ))
              (z : rationalChowGroup Q.X u),
              firstChernChowOperationIter Q hQ O1 (t + 1) u z =
                cast (congrArg (rationalChowGroup Q.X) h)
                  (firstChernChowOperation Q hQ O1 (u - (t : ℤ))
                    (firstChernChowOperationIter Q hQ O1 t u z)) := by
            intro u h z
            simp only [firstChernChowOperationIter, LinearMap.comp_apply]
            exact hidQ _ _
          have hc1 : cast (congrArg (rationalChowGroup Q.X)
                (by omega : ((d - (t : ℤ)) + ((r' + 1 : ℕ) : ℤ) - 1 -
                  ((r' + a : ℕ) : ℤ)) - 1 =
                  ((d - (t : ℤ)) - 1) + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ)))
                (firstChernChowOperation Q hQ O1
                  ((d - (t : ℤ)) + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ))
                  ((segreOperationsDMStacks Q hQ qF (r' + 1) hqF).1 (r' + a)
                    (d - (t : ℤ)) (firstChernChowOperationIter Q hQ O1 t d δ))) =
              (segreOperationsDMStacks Q hQ qF (r' + 1) hqF).1 (r' + a)
                ((d - (t : ℤ)) - 1)
                (firstChernChowOperation Q hQ O1 (d - (t : ℤ))
                  (firstChernChowOperationIter Q hQ O1 t d δ)) :=
            segreOperations_c1Commutation Q hQ qF (r' + 1) hqF O1
              (d - (t : ℤ)) (r' + a) (firstChernChowOperationIter Q hQ O1 t d δ)
          have hstep3 : cast (congrArg (rationalChowGroup Q.X)
                (by omega : ((d - (t : ℤ)) + ((r' + 1 : ℕ) : ℤ) - 1 -
                  ((r' + a : ℕ) : ℤ)) - 1 =
                  ((d - (t : ℤ)) - 1) + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ)))
                (firstChernChowOperation Q hQ O1
                  ((d - (t : ℤ)) + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ))
                  ((segreOperationsDMStacks Q hQ qF (r' + 1) hqF).1 (r' + a)
                    (d - (t : ℤ)) (firstChernChowOperationIter Q hQ O1 t d δ))) =
              cast (congrArg (rationalChowGroup Q.X)
                (by omega : (d + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ) -
                  (t : ℤ)) - 1 =
                  ((d - (t : ℤ)) - 1) + ((r' + 1 : ℕ) : ℤ) - 1 -
                    ((r' + a : ℕ) : ℤ)))
                (firstChernChowOperation Q hQ O1
                  (d + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ) - (t : ℤ))
                  (cast (congrArg (rationalChowGroup Q.X)
                    (by omega : (d - (t : ℤ)) + ((r' + 1 : ℕ) : ℤ) - 1 -
                      ((r' + a : ℕ) : ℤ) =
                      d + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ) - (t : ℤ)))
                    ((segreOperationsDMStacks Q hQ qF (r' + 1) hqF).1 (r' + a)
                      (d - (t : ℤ)) (firstChernChowOperationIter Q hQ O1 t d δ)))) := by
            rw [hcastC1Q (show (d - (t : ℤ)) + ((r' + 1 : ℕ) : ℤ) - 1 -
              ((r' + a : ℕ) : ℤ) =
              d + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ) - (t : ℤ) by omega),
              hmergeQ]
            all_goals omega
          rw [hiterSucc d (by push_cast; omega) δ, hcastSQ, ← hc1, hstep3, ih,
            hiterSucc (d + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ))
              (by push_cast; omega)
              ((segreOperationsDMStacks Q hQ qF (r' + 1) hqF).1 (r' + a) d δ)]
          rw [hmergeQ, hmergeQ]
          all_goals omega
      have hS1 : (segreOperationsDMStacks Y hY G (s' + 1) hG).1 (s' + b) m γ =
          cast (congrArg (rationalChowGroup Y.X)
            (by push_cast; omega : m + (s' : ℤ) - ((s' + b : ℕ) : ℤ) =
              m + ((s' + 1 : ℕ) : ℤ) - 1 - ((s' + b : ℕ) : ℤ)))
            (chowProperPushforward K (m + (s' : ℤ) - ((s' + b : ℕ) : ℤ)) hQ hY q
              hqProper
              (firstChernChowOperationIter Q hQ O1 (s' + b) (m + (s' : ℤ))
                (rationalChowFlatPullback hQ hY q hqFlat s' hqDim m γ))) := by
        have hrfl : (segreOperationsDMStacks Y hY G (s' + 1) hG).1 (s' + b) m γ =
            (((by push_cast; omega : m + (s' : ℤ) - ((s' + b : ℕ) : ℤ) =
                m + ((s' + 1 : ℕ) : ℤ) - 1 - ((s' + b : ℕ) : ℤ)) ▸
              (LinearMap.id : rationalChowGroup Y.X (m + (s' : ℤ) - ((s' + b : ℕ) : ℤ)) →ₗ[ℚ]
                rationalChowGroup Y.X (m + (s' : ℤ) - ((s' + b : ℕ) : ℤ))) :
              rationalChowGroup Y.X (m + (s' : ℤ) - ((s' + b : ℕ) : ℤ)) →ₗ[ℚ]
                rationalChowGroup Y.X (m + ((s' + 1 : ℕ) : ℤ) - 1 - ((s' + b : ℕ) : ℤ))).comp
              ((chowProperPushforward K (m + (s' : ℤ) - ((s' + b : ℕ) : ℤ)) hQ hY q
                hqProper).comp
                ((firstChernChowOperationIter Q hQ O1 (s' + b) (m + (s' : ℤ))).comp
                  (rationalChowFlatPullback hQ hY q hqFlat s' hqDim m)))) γ := rfl
        simpa only [LinearMap.comp_apply, hidY] using hrfl
      have hS2 : (segreOperationsDMStacks Y hY G (s' + 1) hG).1 (s' + b)
            (m + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ))
            ((segreOperationsDMStacks Y hY F (r' + 1) hF).1 (r' + a) m γ) =
          cast (congrArg (rationalChowGroup Y.X)
            (by push_cast; omega :
              (m + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ)) + (s' : ℤ) -
                ((s' + b : ℕ) : ℤ) =
              (m + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ)) +
                ((s' + 1 : ℕ) : ℤ) - 1 - ((s' + b : ℕ) : ℤ)))
            (chowProperPushforward K
              ((m + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ)) + (s' : ℤ) -
                ((s' + b : ℕ) : ℤ)) hQ hY q hqProper
              (firstChernChowOperationIter Q hQ O1 (s' + b)
                ((m + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ)) + (s' : ℤ))
                (rationalChowFlatPullback hQ hY q hqFlat s' hqDim
                  (m + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ))
                  ((segreOperationsDMStacks Y hY F (r' + 1) hF).1 (r' + a) m γ)))) := by
        have hrfl : (segreOperationsDMStacks Y hY G (s' + 1) hG).1 (s' + b)
              (m + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ))
              ((segreOperationsDMStacks Y hY F (r' + 1) hF).1 (r' + a) m γ) =
            (((by push_cast; omega :
                (m + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ)) + (s' : ℤ) -
                  ((s' + b : ℕ) : ℤ) =
                (m + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ)) +
                  ((s' + 1 : ℕ) : ℤ) - 1 - ((s' + b : ℕ) : ℤ)) ▸
              (LinearMap.id :
                rationalChowGroup Y.X
                  ((m + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ)) + (s' : ℤ) -
                    ((s' + b : ℕ) : ℤ)) →ₗ[ℚ]
                rationalChowGroup Y.X
                  ((m + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ)) + (s' : ℤ) -
                    ((s' + b : ℕ) : ℤ))) :
              rationalChowGroup Y.X
                  ((m + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ)) + (s' : ℤ) -
                    ((s' + b : ℕ) : ℤ)) →ₗ[ℚ]
                rationalChowGroup Y.X
                  ((m + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ)) +
                    ((s' + 1 : ℕ) : ℤ) - 1 - ((s' + b : ℕ) : ℤ))).comp
              ((chowProperPushforward K
                ((m + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ)) + (s' : ℤ) -
                  ((s' + b : ℕ) : ℤ)) hQ hY q hqProper).comp
                ((firstChernChowOperationIter Q hQ O1 (s' + b)
                  ((m + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ)) + (s' : ℤ))).comp
                  (rationalChowFlatPullback hQ hY q hqFlat s' hqDim
                    (m + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ))))))
              ((segreOperationsDMStacks Y hY F (r' + 1) hF).1 (r' + a) m γ) := rfl
        simpa only [LinearMap.comp_apply, hidY] using hrfl
      have h111 : cast (congrArg (rationalChowGroup Y.X)
            (by push_cast; omega :
              (m + ((s' + 1 : ℕ) : ℤ) - 1 - ((s' + b : ℕ) : ℤ)) +
                ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ) =
              (m + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ)) +
                ((s' + 1 : ℕ) : ℤ) - 1 - ((s' + b : ℕ) : ℤ)))
            ((segreOperationsDMStacks Y hY F (r' + 1) hF).1 (r' + a)
              (m + ((s' + 1 : ℕ) : ℤ) - 1 - ((s' + b : ℕ) : ℤ))
              ((segreOperationsDMStacks Y hY G (s' + 1) hG).1 (s' + b) m γ)) =
          (segreOperationsDMStacks Y hY G (s' + 1) hG).1 (s' + b)
            (m + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ))
            ((segreOperationsDMStacks Y hY F (r' + 1) hF).1 (r' + a) m γ) := by
        calc cast (congrArg (rationalChowGroup Y.X)
              (by push_cast; omega :
                (m + ((s' + 1 : ℕ) : ℤ) - 1 - ((s' + b : ℕ) : ℤ)) +
                  ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ) =
                (m + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ)) +
                  ((s' + 1 : ℕ) : ℤ) - 1 - ((s' + b : ℕ) : ℤ)))
              ((segreOperationsDMStacks Y hY F (r' + 1) hF).1 (r' + a)
                (m + ((s' + 1 : ℕ) : ℤ) - 1 - ((s' + b : ℕ) : ℤ))
                ((segreOperationsDMStacks Y hY G (s' + 1) hG).1 (s' + b) m γ))
            = cast (congrArg (rationalChowGroup Y.X)
                (by push_cast; omega :
                  (m + ((s' + 1 : ℕ) : ℤ) - 1 - ((s' + b : ℕ) : ℤ)) +
                    ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ) =
                  (m + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ)) +
                    ((s' + 1 : ℕ) : ℤ) - 1 - ((s' + b : ℕ) : ℤ)))
                (cast (congrArg (rationalChowGroup Y.X)
                  (by push_cast; omega :
                    m + (s' : ℤ) - ((s' + b : ℕ) : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 -
                      ((r' + a : ℕ) : ℤ) =
                    m + ((s' + 1 : ℕ) : ℤ) - 1 - ((s' + b : ℕ) : ℤ) +
                      ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ)))
                  ((segreOperationsDMStacks Y hY F (r' + 1) hF).1 (r' + a)
                    (m + (s' : ℤ) - ((s' + b : ℕ) : ℤ))
                    (chowProperPushforward K (m + (s' : ℤ) - ((s' + b : ℕ) : ℤ))
                      hQ hY q hqProper
                      (firstChernChowOperationIter Q hQ O1 (s' + b) (m + (s' : ℤ))
                        (rationalChowFlatPullback hQ hY q hqFlat s' hqDim m γ))))) := by
              rw [hS1, hcastSF1]
              all_goals omega
          _ = cast (congrArg (rationalChowGroup Y.X)
                (by push_cast; omega :
                  (m + ((s' + 1 : ℕ) : ℤ) - 1 - ((s' + b : ℕ) : ℤ)) +
                    ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ) =
                  (m + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ)) +
                    ((s' + 1 : ℕ) : ℤ) - 1 - ((s' + b : ℕ) : ℤ)))
                (cast (congrArg (rationalChowGroup Y.X)
                  (by push_cast; omega :
                    m + (s' : ℤ) - ((s' + b : ℕ) : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 -
                      ((r' + a : ℕ) : ℤ) =
                    m + ((s' + 1 : ℕ) : ℤ) - 1 - ((s' + b : ℕ) : ℤ) +
                      ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ)))
                  (chowProperPushforward K
                    (m + (s' : ℤ) - ((s' + b : ℕ) : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 -
                      ((r' + a : ℕ) : ℤ)) hQ hY q hqProper
                    ((segreOperationsDMStacks Q hQ qF (r' + 1) hqF).1 (r' + a)
                      (m + (s' : ℤ) - ((s' + b : ℕ) : ℤ))
                      (firstChernChowOperationIter Q hQ O1 (s' + b) (m + (s' : ℤ))
                        (rationalChowFlatPullback hQ hY q hqFlat s' hqDim m γ))))) := by
              rw [← hPush]
          _ = cast (congrArg (rationalChowGroup Y.X)
                (by push_cast; omega :
                  (m + ((s' + 1 : ℕ) : ℤ) - 1 - ((s' + b : ℕ) : ℤ)) +
                    ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ) =
                  (m + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ)) +
                    ((s' + 1 : ℕ) : ℤ) - 1 - ((s' + b : ℕ) : ℤ)))
                (cast (congrArg (rationalChowGroup Y.X)
                  (by push_cast; omega :
                    m + (s' : ℤ) - ((s' + b : ℕ) : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 -
                      ((r' + a : ℕ) : ℤ) =
                    m + ((s' + 1 : ℕ) : ℤ) - 1 - ((s' + b : ℕ) : ℤ) +
                      ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ)))
                  (chowProperPushforward K
                    (m + (s' : ℤ) - ((s' + b : ℕ) : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 -
                      ((r' + a : ℕ) : ℤ)) hQ hY q hqProper
                    (cast (congrArg (rationalChowGroup Q.X)
                      (by omega :
                        (m + (s' : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 -
                          ((r' + a : ℕ) : ℤ)) - ((s' + b : ℕ) : ℤ) =
                        (m + (s' : ℤ) - ((s' + b : ℕ) : ℤ)) + ((r' + 1 : ℕ) : ℤ) - 1 -
                          ((r' + a : ℕ) : ℤ)))
                      (firstChernChowOperationIter Q hQ O1 (s' + b)
                        (m + (s' : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ))
                        ((segreOperationsDMStacks Q hQ qF (r' + 1) hqF).1 (r' + a)
                          (m + (s' : ℤ))
                          (rationalChowFlatPullback hQ hY q hqFlat s' hqDim m γ)))))) := by
              rw [← hcast_symmQ (show (m + (s' : ℤ) - ((s' + b : ℕ) : ℤ)) +
                  ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ) =
                  (m + (s' : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ)) -
                    ((s' + b : ℕ) : ℤ) by omega) _ _
                (hIterComm (s' + b) (m + (s' : ℤ))
                  (rationalChowFlatPullback hQ hY q hqFlat s' hqDim m γ))]
          _ = cast (congrArg (rationalChowGroup Y.X)
                (by push_cast; omega :
                  (m + ((s' + 1 : ℕ) : ℤ) - 1 - ((s' + b : ℕ) : ℤ)) +
                    ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ) =
                  (m + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ)) +
                    ((s' + 1 : ℕ) : ℤ) - 1 - ((s' + b : ℕ) : ℤ)))
                (cast (congrArg (rationalChowGroup Y.X)
                  (by push_cast; omega :
                    m + (s' : ℤ) - ((s' + b : ℕ) : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 -
                      ((r' + a : ℕ) : ℤ) =
                    m + ((s' + 1 : ℕ) : ℤ) - 1 - ((s' + b : ℕ) : ℤ) +
                      ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ)))
                  (chowProperPushforward K
                    (m + (s' : ℤ) - ((s' + b : ℕ) : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 -
                      ((r' + a : ℕ) : ℤ)) hQ hY q hqProper
                    (cast (congrArg (rationalChowGroup Q.X)
                      (by omega :
                        (m + (s' : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 -
                          ((r' + a : ℕ) : ℤ)) - ((s' + b : ℕ) : ℤ) =
                        (m + (s' : ℤ) - ((s' + b : ℕ) : ℤ)) + ((r' + 1 : ℕ) : ℤ) - 1 -
                          ((r' + a : ℕ) : ℤ)))
                      (firstChernChowOperationIter Q hQ O1 (s' + b)
                        (m + (s' : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ))
                        (cast (congrArg (rationalChowGroup Q.X)
                          (by omega :
                            m + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ) + (s' : ℤ) =
                            m + (s' : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 -
                              ((r' + a : ℕ) : ℤ)))
                          (rationalChowFlatPullback hQ hY q hqFlat s' hqDim
                            (m + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ))
                            ((segreOperationsDMStacks Y hY F (r' + 1) hF).1
                              (r' + a) m γ))))))) := by
              rw [← hPull m γ]
          _ = cast (congrArg (rationalChowGroup Y.X)
                (by push_cast; omega :
                  (m + ((s' + 1 : ℕ) : ℤ) - 1 - ((s' + b : ℕ) : ℤ)) +
                    ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ) =
                  (m + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ)) +
                    ((s' + 1 : ℕ) : ℤ) - 1 - ((s' + b : ℕ) : ℤ)))
                (cast (congrArg (rationalChowGroup Y.X)
                  (by push_cast; omega :
                    m + (s' : ℤ) - ((s' + b : ℕ) : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 -
                      ((r' + a : ℕ) : ℤ) =
                    m + ((s' + 1 : ℕ) : ℤ) - 1 - ((s' + b : ℕ) : ℤ) +
                      ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ)))
                  (chowProperPushforward K
                    (m + (s' : ℤ) - ((s' + b : ℕ) : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 -
                      ((r' + a : ℕ) : ℤ)) hQ hY q hqProper
                    (cast (congrArg (rationalChowGroup Q.X)
                      (by omega :
                        (m + (s' : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 -
                          ((r' + a : ℕ) : ℤ)) - ((s' + b : ℕ) : ℤ) =
                        (m + (s' : ℤ) - ((s' + b : ℕ) : ℤ)) + ((r' + 1 : ℕ) : ℤ) - 1 -
                          ((r' + a : ℕ) : ℤ)))
                      (cast (congrArg (rationalChowGroup Q.X)
                        (by omega :
                          (m + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ)) + (s' : ℤ) -
                            ((s' + b : ℕ) : ℤ) =
                          (m + (s' : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 -
                            ((r' + a : ℕ) : ℤ)) - ((s' + b : ℕ) : ℤ)))
                        (firstChernChowOperationIter Q hQ O1 (s' + b)
                          ((m + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ)) + (s' : ℤ))
                          (rationalChowFlatPullback hQ hY q hqFlat s' hqDim
                            (m + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ))
                            ((segreOperationsDMStacks Y hY F (r' + 1) hF).1
                              (r' + a) m γ))))))) := by
              rw [hcastIterQ]
              all_goals omega
          _ = cast (congrArg (rationalChowGroup Y.X)
                (by push_cast; omega :
                  (m + ((s' + 1 : ℕ) : ℤ) - 1 - ((s' + b : ℕ) : ℤ)) +
                    ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ) =
                  (m + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ)) +
                    ((s' + 1 : ℕ) : ℤ) - 1 - ((s' + b : ℕ) : ℤ)))
                (cast (congrArg (rationalChowGroup Y.X)
                  (by push_cast; omega :
                    m + (s' : ℤ) - ((s' + b : ℕ) : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 -
                      ((r' + a : ℕ) : ℤ) =
                    m + ((s' + 1 : ℕ) : ℤ) - 1 - ((s' + b : ℕ) : ℤ) +
                      ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ)))
                  (cast (congrArg (rationalChowGroup Y.X)
                    (by omega :
                      ((m + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ)) + (s' : ℤ)) -
                        ((s' + b : ℕ) : ℤ) =
                      m + (s' : ℤ) - ((s' + b : ℕ) : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 -
                        ((r' + a : ℕ) : ℤ)))
                    (chowProperPushforward K
                      ((m + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ)) + (s' : ℤ) -
                        ((s' + b : ℕ) : ℤ)) hQ hY q hqProper
                      (firstChernChowOperationIter Q hQ O1 (s' + b)
                        ((m + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ)) + (s' : ℤ))
                        (rationalChowFlatPullback hQ hY q hqFlat s' hqDim
                          (m + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ))
                          ((segreOperationsDMStacks Y hY F (r' + 1) hF).1
                            (r' + a) m γ)))))) := by
              rw [hmergeQ, hcastPushQ]
              all_goals omega
          _ = cast (congrArg (rationalChowGroup Y.X)
                (by push_cast; omega :
                  (m + ((s' + 1 : ℕ) : ℤ) - 1 - ((s' + b : ℕ) : ℤ)) +
                    ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ) =
                  (m + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ)) +
                    ((s' + 1 : ℕ) : ℤ) - 1 - ((s' + b : ℕ) : ℤ)))
                (cast (congrArg (rationalChowGroup Y.X)
                  (by push_cast; omega :
                    m + (s' : ℤ) - ((s' + b : ℕ) : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 -
                      ((r' + a : ℕ) : ℤ) =
                    m + ((s' + 1 : ℕ) : ℤ) - 1 - ((s' + b : ℕ) : ℤ) +
                      ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ)))
                  (cast (congrArg (rationalChowGroup Y.X)
                    (by omega :
                      ((m + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ)) + (s' : ℤ)) -
                        ((s' + b : ℕ) : ℤ) =
                      m + (s' : ℤ) - ((s' + b : ℕ) : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 -
                        ((r' + a : ℕ) : ℤ)))
                    (cast (congrArg (rationalChowGroup Y.X)
                      (by push_cast; omega :
                        (m + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ)) +
                          ((s' + 1 : ℕ) : ℤ) - 1 - ((s' + b : ℕ) : ℤ) =
                        ((m + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ)) + (s' : ℤ)) -
                          ((s' + b : ℕ) : ℤ)))
                      ((segreOperationsDMStacks Y hY G (s' + 1) hG).1 (s' + b)
                        (m + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ))
                        ((segreOperationsDMStacks Y hY F (r' + 1) hF).1
                          (r' + a) m γ))))) := by
              congr 1
              congr 1
              congr 1
              rw [hS2]
              exact (hcast_cancelY (show (m + ((r' + 1 : ℕ) : ℤ) - 1 -
                ((r' + a : ℕ) : ℤ)) + (s' : ℤ) - ((s' + b : ℕ) : ℤ) =
                (m + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ)) +
                  ((s' + 1 : ℕ) : ℤ) - 1 - ((s' + b : ℕ) : ℤ) by
                push_cast; omega) _).symm
          _ = (segreOperationsDMStacks Y hY G (s' + 1) hG).1 (s' + b)
                (m + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ))
                ((segreOperationsDMStacks Y hY F (r' + 1) hF).1 (r' + a) m γ) := by
              rw [hmergeY, hmergeY, hmergeY]
              exact hcast_selfY (show (m + ((r' + 1 : ℕ) : ℤ) - 1 -
                ((r' + a : ℕ) : ℤ)) + ((s' + 1 : ℕ) : ℤ) - 1 - ((s' + b : ℕ) : ℤ) =
                (m + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ)) +
                  ((s' + 1 : ℕ) : ℤ) - 1 - ((s' + b : ℕ) : ℤ) by omega) _
              all_goals omega
      rw [hcoeffG, hcoeffF, hcastSF1, hcoeffF, hcoeffG, hcastSG1, hmergeY, hmergeY,
        hmergeY]
      exact (hmergeY (show (m + ((s' + 1 : ℕ) : ℤ) - 1 - ((s' + b : ℕ) : ℤ)) +
          ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ) =
          (m + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ)) +
            ((s' + 1 : ℕ) : ℤ) - 1 - ((s' + b : ℕ) : ℤ) by push_cast; omega)
        (show (m + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ)) +
          ((s' + 1 : ℕ) : ℤ) - 1 - ((s' + b : ℕ) : ℤ) =
          m - (a : ℤ) - (b : ℤ) by push_cast; omega) _).symm.trans
        (congrArg (cast (congrArg (rationalChowGroup Y.X)
          (show (m + ((r' + 1 : ℕ) : ℤ) - 1 - ((r' + a : ℕ) : ℤ)) +
            ((s' + 1 : ℕ) : ℤ) - 1 - ((s' + b : ℕ) : ℤ) =
            m - (a : ℤ) - (b : ℤ) by push_cast; omega))) h111)
      all_goals omega

end HodgeAtoms.Stack
