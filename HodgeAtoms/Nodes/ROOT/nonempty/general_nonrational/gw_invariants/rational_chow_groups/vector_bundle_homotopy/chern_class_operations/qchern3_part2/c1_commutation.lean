module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_proper_pushforward
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_flat_pullback
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_iter_commute
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- General transport lemma: cast commutes with a family of maps that
respects indices via `s`. The proof uses only equality elimination. -/
private theorem castSuccChain
  (A B : ℤ → Type u) (s : ℤ → ℤ) (C : ∀ i, A i → A (s i)) (P : ∀ i, A i → B i)
  {V Z a d : ℤ} (h3 : V = Z) (hI : s Z = a) (hO : a = d) (h5 : s V = d)
  (x : A V) :
  cast (congrArg B hO) (P a (cast (congrArg A hI) (C Z (cast (congrArg A h3) x)))) =
  cast (congrArg B h5) (P (s V) (C V x)) := by
  cases h3
  cases hI
  cases hO
  cases h5
  rfl

/-- The successor-rank case of the commutation of the first Chern operation
of an invertible sheaf with each Segre operation. -/
private theorem segreOperations_c1Commutation_succ
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F : StackFiniteLocallyFreeModule Y.X)
    (r' : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r' + 1)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L]
    (P : StackOver (Spec (CommRingCat.of K)))
    (hP : IsDeligneMumford P.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack P ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack P)
    (p : P.Hom Y)
    (hpProper : IsProperMorphismDMStacks hP hY p)
    (hpFlat : IsFlatMorphismDMStacks p.left)
    (hpRelDim : IsPureRelativeDimensionDMStacks p.left r')
    (O1_et : SheafOfModules.{u + 1} (structureSheaf P.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P.X.toSchPseudofunctor) O1_et]
    (m : ℤ) (e : ℕ) (γ : rationalChowGroup Y.X m)
    (hS : (segreOperationsDMStacks Y hY F (r' + 1) hF).1 e m γ =
      (((by push_cast; omega :
          m + (r' : ℤ) - (e : ℤ) = m + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ)) ▸
        (LinearMap.id : rationalChowGroup Y.X (m + (r' : ℤ) - (e : ℤ)) →ₗ[ℚ]
          rationalChowGroup Y.X (m + (r' : ℤ) - (e : ℤ))) :
        rationalChowGroup Y.X (m + (r' : ℤ) - (e : ℤ)) →ₗ[ℚ]
          rationalChowGroup Y.X (m + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ))).comp
        ((chowProperPushforward K (m + (r' : ℤ) - (e : ℤ)) hP hY p hpProper).comp
        ((firstChernChowOperationIter P hP O1_et e (m + (r' : ℤ))).comp
        (rationalChowFlatPullback hP hY p hpFlat r' hpRelDim m)))) γ)
    (hS' : (segreOperationsDMStacks Y hY F (r' + 1) hF).1 e (m - 1)
      (firstChernChowOperation Y hY L m γ) =
      (((by push_cast; omega :
          (m - 1) + (r' : ℤ) - (e : ℤ) = (m - 1) + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ)) ▸
        (LinearMap.id : rationalChowGroup Y.X ((m - 1) + (r' : ℤ) - (e : ℤ)) →ₗ[ℚ]
          rationalChowGroup Y.X ((m - 1) + (r' : ℤ) - (e : ℤ))) :
        rationalChowGroup Y.X ((m - 1) + (r' : ℤ) - (e : ℤ)) →ₗ[ℚ]
          rationalChowGroup Y.X ((m - 1) + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ))).comp
        ((chowProperPushforward K ((m - 1) + (r' : ℤ) - (e : ℤ)) hP hY p hpProper).comp
        ((firstChernChowOperationIter P hP O1_et e ((m - 1) + (r' : ℤ))).comp
        (rationalChowFlatPullback hP hY p hpFlat r' hpRelDim (m - 1)))))
        (firstChernChowOperation Y hY L m γ)) :
    cast (congrArg (rationalChowGroup Y.X)
        (by omega : m + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ) - 1 =
          m - 1 + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ)))
        (firstChernChowOperation Y hY L (m + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ))
          ((segreOperationsDMStacks Y hY F (r' + 1) hF).1 e m γ)) =
      (segreOperationsDMStacks Y hY F (r' + 1) hF).1 e (m - 1)
        (firstChernChowOperation Y hY L m γ) := by
  have hcastY : ∀ {a b : ℤ} (h : a = b) (x : rationalChowGroup Y.X a),
      (((h ▸ (LinearMap.id : rationalChowGroup Y.X a →ₗ[ℚ] rationalChowGroup Y.X a) :
        rationalChowGroup Y.X a →ₗ[ℚ] rationalChowGroup Y.X b)) x) =
        cast (congrArg (rationalChowGroup Y.X) h) x := by
    intro a b h x
    cases h
    rfl
  have hcastC1Y : ∀ {a b : ℤ} (h : a = b) (x : rationalChowGroup Y.X a),
      firstChernChowOperation Y hY L b
          (cast (congrArg (rationalChowGroup Y.X) h) x) =
        cast (congrArg (rationalChowGroup Y.X) (congrArg (fun z => z - 1) h))
          (firstChernChowOperation Y hY L a x) := by
    intro a b h x
    cases h
    rfl
  have mergeCast : ∀ {a b c : ℤ} (h1 : a = b) (h2 : b = c)
      (x : rationalChowGroup Y.X a),
      cast (congrArg (rationalChowGroup Y.X) h2)
        (cast (congrArg (rationalChowGroup Y.X) h1) x) =
      cast (congrArg (rationalChowGroup Y.X) (h1.trans h2)) x := by
    intro a b c h1 h2 x
    cases h1
    cases h2
    rfl
  letI : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf P.X.toSchPseudofunctor)
      (rationalSectionPullbackTarget p.left hP.1 hY.1 L) :=
    isInvertible_rationalSectionPullbackTarget p.left hP.1 hY.1 L ‹_›
  rw [hS, hS']
  simp only [LinearMap.comp_apply]
  rw [hcastY, hcastY]
  rw [hcastC1Y (by push_cast; omega : m + (r' : ℤ) - (e : ℤ) =
    m + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ))]
  rw [mergeCast]
  have hA := firstChow_properPushforward hP hY p hpProper L
    (m + (r' : ℤ) - (e : ℤ))
    ((firstChernChowOperationIter P hP O1_et e (m + (r' : ℤ)))
      ((rationalChowFlatPullback hP hY p hpFlat r' hpRelDim m) γ))
  rw [hA]
  have hB := firstChow_iterCommute P hP
    (rationalSectionPullbackTarget p.left hP.1 hY.1 L) O1_et
    (m + (r' : ℤ)) e (rationalChowFlatPullback hP hY p hpFlat r' hpRelDim m γ)
  rw [hB]
  have hC := firstChow_flatPullback hP hY p hpFlat r' hpRelDim L m γ
  rw [hC]
  have ho1 : (m - 1) + (r' : ℤ) = m + (r' : ℤ) - 1 := by omega
  have ho2 : (m + (r' : ℤ) - 1) - (e : ℤ) = (m + (r' : ℤ) - (e : ℤ)) - 1 := by omega
  have ho3 : (m + (r' : ℤ) - (e : ℤ)) - 1 =
      m - 1 + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ) := by push_cast; omega
  have ho4 : (m - 1) + (r' : ℤ) - (e : ℤ) =
      m - 1 + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ) := by push_cast; omega
  exact castSuccChain (fun i => rationalChowGroup P.X i) (fun i => rationalChowGroup Y.X i)
    (fun i => i - (e : ℤ))
    (fun i x => (firstChernChowOperationIter P hP O1_et e i) x)
    (fun i x => (chowProperPushforward K i hP hY p hpProper) x)
    ho1 ho2 ho3 ho4
    (((rationalChowFlatPullback hP hY p hpFlat r' hpRelDim (m - 1))
      ((firstChernChowOperation Y hY L m) γ)))
  all_goals omega

/-- The first Chern operation of a line bundle commutes with each Segre operation. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.c1_commutation"]
theorem segreOperations_c1Commutation
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F : StackFiniteLocallyFreeModule Y.X)
    (r : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L]
    (m : ℤ) (e : ℕ) :
    let S := (segreOperationsDMStacks Y hY F r hF).1
    ∀ γ : rationalChowGroup Y.X m,
      cast (congrArg (rationalChowGroup Y.X)
          (by omega : m + (r : ℤ) - 1 - (e : ℤ) - 1 =
            m - 1 + (r : ℤ) - 1 - (e : ℤ)))
        (firstChernChowOperation Y hY L (m + (r : ℤ) - 1 - (e : ℤ)) (S e m γ)) =
      S e (m - 1) (firstChernChowOperation Y hY L m γ) := by
  dsimp only
  intro γ
  cases r with
  | zero =>
    have h1 : (segreOperationsDMStacks Y hY F 0 hF).1 e m γ = 0 := by
      simp only [segreOperationsDMStacks, LinearMap.zero_apply]
    have h2 : (segreOperationsDMStacks Y hY F 0 hF).1 e (m - 1)
        (firstChernChowOperation Y hY L m γ) = 0 := by
      simp only [segreOperationsDMStacks, LinearMap.zero_apply]
    rw [h1, h2]
    simp only [map_zero]
    have castZero : ∀ {a b : ℤ} (e : a = b),
        cast (congrArg (rationalChowGroup Y.X) e) (0 : rationalChowGroup Y.X a) = 0 := by
      intro a b e
      subst e
      rfl
    exact castZero (by omega : m + ((0 : ℕ) : ℤ) - 1 - (e : ℤ) - 1 =
      m - 1 + ((0 : ℕ) : ℤ) - 1 - (e : ℤ))
  | succ r' =>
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
    have hS : (segreOperationsDMStacks Y hY F (r' + 1) hF).1 e m γ =
        (((by push_cast; omega :
            m + (r' : ℤ) - (e : ℤ) = m + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ)) ▸
          (LinearMap.id : rationalChowGroup Y.X (m + (r' : ℤ) - (e : ℤ)) →ₗ[ℚ]
            rationalChowGroup Y.X (m + (r' : ℤ) - (e : ℤ))) :
          rationalChowGroup Y.X (m + (r' : ℤ) - (e : ℤ)) →ₗ[ℚ]
            rationalChowGroup Y.X (m + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ))).comp
          ((chowProperPushforward K (m + (r' : ℤ) - (e : ℤ)) hP hY p hpProper).comp
          ((firstChernChowOperationIter P hP O1_et e (m + (r' : ℤ))).comp
          (rationalChowFlatPullback hP hY p hpFlat r' hpRelDim m)))) γ := rfl
    have hS' : (segreOperationsDMStacks Y hY F (r' + 1) hF).1 e (m - 1)
        (firstChernChowOperation Y hY L m γ) =
        (((by push_cast; omega :
            (m - 1) + (r' : ℤ) - (e : ℤ) = (m - 1) + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ)) ▸
          (LinearMap.id : rationalChowGroup Y.X ((m - 1) + (r' : ℤ) - (e : ℤ)) →ₗ[ℚ]
            rationalChowGroup Y.X ((m - 1) + (r' : ℤ) - (e : ℤ))) :
          rationalChowGroup Y.X ((m - 1) + (r' : ℤ) - (e : ℤ)) →ₗ[ℚ]
            rationalChowGroup Y.X ((m - 1) + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ))).comp
          ((chowProperPushforward K ((m - 1) + (r' : ℤ) - (e : ℤ)) hP hY p hpProper).comp
          ((firstChernChowOperationIter P hP O1_et e ((m - 1) + (r' : ℤ))).comp
          (rationalChowFlatPullback hP hY p hpFlat r' hpRelDim (m - 1)))))
          (firstChernChowOperation Y hY L m γ) := rfl
    exact segreOperations_c1Commutation_succ Y hY F r' hF L P hP p hpProper hpFlat hpRelDim
      O1_et m e γ hS hS'

end HodgeAtoms.Stack
