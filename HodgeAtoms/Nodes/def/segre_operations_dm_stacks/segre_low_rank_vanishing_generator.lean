module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks
import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks.segre_zero_generator_pullback_cycle
import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks.segre_low_rank_cap_support
import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks.segre_low_rank_pushforward_support_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends_public.pushforward_descends
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback.api.rational_chow_flat_pullback_def
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.api
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The low-rank Segre operations annihilate the rational Chow class represented by each
integral cycle generator. -/
@[blueprint "segre_low_rank_vanishing_generator"]
theorem segreLowRankVanishing_generator
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F : StackFiniteLocallyFreeModule Y.X)
    (r : ℕ) (hr : 1 ≤ r)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r)
    (m : ℤ) (e : ℕ)
    (he : e + 2 ≤ r)
    (W : {W : IntegralClosedSubstack Y //
      W.dimension = WithBot.some (Int.toNat m : ℕ∞) ∧ 0 ≤ m}) :
    let ecmp := (rationalChowQuotientComparison Y hY m).exists.choose
    (segreOperationsDMStacks Y hY F r hF).1 e m
        (ecmp (Submodule.Quotient.mk (Finsupp.single W (1 : ℚ)))) = 0 := by
  classical
  cases r with
  | zero => omega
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
    let hpFlat : IsFlatMorphismDMStacks p.left := stackProjectiveBundle_isFlat hY.1 F_et hF_et
    let hpRelDim : IsPureRelativeDimensionDMStacks p.left r' :=
      stackProjectiveBundle_isPureRelativeDimension hY.1 F_et (Nat.succ_pos r') hF_et
    let taut := stackTautologicalLineSubbundle Y hY.1 F hF
    let O1 := stackFiniteLocallyFree_toEtale taut.twisting
    let hO1inv : TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf P.X.toSchPseudofunctor) O1 :=
      etaleModuleHasRank_one_isInvertible O1
        (stackFiniteLocallyFree_toEtale_hasRank hP.1 taut.twisting 1 taut.twisting_rank_eq)
    -- the pulled-back generator is the single inverse-image component `Z`
    obtain ⟨Z, hZ, hmr, hcomp, hlen, hpull, _huniq⟩ :=
      segreZero_generator_pullback_cycle Y hY (ρ := r' + 1) (by omega) F hF m W
    -- a representative of the iterated cap supported over `W`
    obtain ⟨γ, hγ, hsupp⟩ :=
      segreLowRankCapSupport Y hY (ρ := r' + 1) (by omega) F hF hO1inv m W Z hZ hmr hpull
        hcomp e
    -- the flat pullback of the generator class is the class of `Z`
    have hPull : rationalChowFlatPullback hP hY p hpFlat r' hpRelDim m
        ((rationalChowQuotientComparison Y hY m).exists.choose
          (Submodule.Quotient.mk (Finsupp.single W (1 : ℚ)))) =
      (rationalChowQuotientComparison P hP (m + ((r' : ℕ) : ℤ))).exists.choose
        (Submodule.Quotient.mk (Finsupp.single ⟨Z, hZ, hmr⟩ (1 : ℚ))) := by
      rw [rationalChowFlatPullback_def]
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
      have hs : (rationalChowQuotientComparison Y hY m).exists.choose.symm
          ((rationalChowQuotientComparison Y hY m).exists.choose
            (Submodule.Quotient.mk (Finsupp.single W (1 : ℚ)))) =
        Submodule.Quotient.mk (Finsupp.single W (1 : ℚ)) :=
        LinearEquiv.apply_symm_apply _ _
      rw [hs, FlatPullback_mkQ, Submodule.mapQ_apply]
      exact congrArg
        (fun c => (rationalChowQuotientComparison P hP (m + ((r' : ℕ) : ℤ))).exists.choose
          (Submodule.Quotient.mk c)) hpull
    -- the representative's components lie over `W` in a degree exceeding `dim W`, so it
    -- pushes forward to zero
    have hPush0 : cyclePushforward hP hY p hpProper (m + ((r' : ℕ) : ℤ) - (e : ℤ)) γ = 0 := by
      refine segreLowRankPushforwardSupportZero hP hY p hpProper _ m W.2.2 ?_ γ ?_
      · have he' : (e : ℤ) + 2 ≤ (r' : ℤ) + 1 := by exact_mod_cast he
        omega
      · intro V hV
        rw [← W.2.1]
        exact hsupp V hV
    have hγ' : (rationalChowQuotientComparison P hP
          (m + ((r' : ℕ) : ℤ) - (e : ℤ))).exists.choose (Submodule.Quotient.mk γ) =
        firstChernChowOperationIter P hP O1 e (m + ((r' : ℕ) : ℤ))
          ((rationalChowQuotientComparison P hP (m + ((r' : ℕ) : ℤ))).exists.choose
            (Submodule.Quotient.mk (Finsupp.single ⟨Z, hZ, hmr⟩ (1 : ℚ)))) := hγ
    -- the pushforward of the iterated cap lands on the pushed representative
    have hStep : chowProperPushforward K (m + ((r' : ℕ) : ℤ) - (e : ℤ)) hP hY p hpProper
        (firstChernChowOperationIter P hP O1 e (m + ((r' : ℕ) : ℤ))
          ((rationalChowQuotientComparison P hP (m + ((r' : ℕ) : ℤ))).exists.choose
            (Submodule.Quotient.mk (Finsupp.single ⟨Z, hZ, hmr⟩ (1 : ℚ))))) =
      (rationalChowQuotientComparison Y hY (m + ((r' : ℕ) : ℤ) - (e : ℤ))).exists.choose
        (Submodule.Quotient.mk
          (cyclePushforward hP hY p hpProper (m + ((r' : ℕ) : ℤ) - (e : ℤ)) γ)) := by
      rw [← hγ']
      exact (((pushforward_descends K _).2.1 hP hY p hpProper).2 γ).2
    simp only [segreOperationsDMStacks, LinearMap.coe_comp, Function.comp_apply]
    rw [hPull, hStep, hPush0]
    simp

end HodgeAtoms.Stack
