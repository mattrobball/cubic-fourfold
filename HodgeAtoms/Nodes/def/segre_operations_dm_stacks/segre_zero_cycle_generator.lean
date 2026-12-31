module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks
import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks.segre_zero_generator_pullback_cycle
import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks.segre_zero_generator_cap_pushforward_generator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends_public.pushforward_descends
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.api
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The zeroth Segre operation fixes the rational Chow class represented by each integral cycle
generator. -/
@[blueprint "segre_zero_cycle_generator"]
theorem segreZero_cycleGenerator
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F : StackFiniteLocallyFreeModule Y.X)
    (r : ℕ) (hr : 1 ≤ r)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r)
    (m : ℤ)
    (W : {W : IntegralSubstack.IntegralClosedSubstack Y //
      W.dimension = WithBot.some (Int.toNat m : ℕ∞) ∧ 0 ≤ m}) :
    let e := (rationalChowQuotientComparison Y hY m).exists.choose
    (segreOperationsDMStacks Y hY F r hF).2 0 m
        (e (Submodule.Quotient.mk (Finsupp.single W (1 : ℚ)))) =
      (((by simp : m = m - ((0 : ℕ) : ℤ)) ▸
        (LinearMap.id : rationalChowGroup Y.X m →ₗ[ℚ] rationalChowGroup Y.X m)) :
          rationalChowGroup Y.X m →ₗ[ℚ] rationalChowGroup Y.X (m - ((0 : ℕ) : ℤ)))
          (e (Submodule.Quotient.mk (Finsupp.single W (1 : ℚ)))) := by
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
    -- the unique inverse-image component of `W` and the pulled-back basis cycle
    obtain ⟨Z, hZ, hmr, hcomp, hlen, hpull, _huniq⟩ :=
      segreZero_generator_pullback_cycle Y hY (ρ := r' + 1) (by omega) F hF m W
    -- surjectivity of the cycle-class presentation on `P`
    have hsurjP : ∀ (δ : ℤ) (z : rationalChowGroup P.X δ),
        ∃ c : rationalCycleGroupDMStack P hP.1 hP.2.1 hP.2.2 δ,
          (rationalChowQuotientComparison P hP δ).exists.choose
            (Submodule.Quotient.mk c) = z := by
      intro δ z
      obtain ⟨q, hq⟩ :=
        (rationalEquivalenceSubspace K P hP δ).mkQ_surjective
          ((rationalChowQuotientComparison P hP δ).exists.choose.symm z)
      refine ⟨q, ?_⟩
      have hmk : Submodule.Quotient.mk q =
          (rationalEquivalenceSubspace K P hP δ).mkQ q := rfl
      rw [hmk, hq, LinearEquiv.apply_symm_apply]
    -- a cycle representative of the iterated cap class
    obtain ⟨γ, hγ⟩ :=
      hsurjP (m + ((r' : ℕ) : ℤ) - (((r' + 0 : ℕ) : ℤ)))
        (firstChernChowOperationIter P hP O1 ((r' + 0 : ℕ)) (m + ((r' : ℕ) : ℤ))
          ((rationalChowQuotientComparison P hP (m + ((r' : ℕ) : ℤ))).exists.choose
            (Submodule.Quotient.mk (Finsupp.single ⟨Z, hZ, hmr⟩ (1 : ℚ)))))
    -- the geometric core: the pushforward class is the class of `[W]`
    have hGeo := segreZero_generator_cap_pushforward_generator Y hY (ρ := r' + 1) (by omega)
      F hF m W Z hZ hmr hpull γ hγ.symm
    -- the flat pullback of the generator class is the class of the component
    have hPull : rationalChowFlatPullback hP hY p hpFlat r' hpRelDim m
        ((rationalChowQuotientComparison Y hY m).exists.choose
          (Submodule.Quotient.mk (Finsupp.single W (1 : ℚ)))) =
      (rationalChowQuotientComparison P hP (m + ((r' : ℕ) : ℤ))).exists.choose
        (Submodule.Quotient.mk (Finsupp.single ⟨Z, hZ, hmr⟩ (1 : ℚ))) := by
      unfold rationalChowFlatPullback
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
    -- the push of the iterated cap lands on the pushed cycle class
    have hStep : chowProperPushforward K
        (m + ((r' : ℕ) : ℤ) - (((r' + 0 : ℕ) : ℤ))) hP hY p hpProper
        (firstChernChowOperationIter P hP O1 ((r' + 0 : ℕ)) (m + ((r' : ℕ) : ℤ))
          ((rationalChowQuotientComparison P hP (m + ((r' : ℕ) : ℤ))).exists.choose
            (Submodule.Quotient.mk (Finsupp.single ⟨Z, hZ, hmr⟩ (1 : ℚ))))) =
      (rationalChowQuotientComparison Y hY
        (m + ((r' : ℕ) : ℤ) - (((r' + 0 : ℕ) : ℤ)))).exists.choose
        (Submodule.Quotient.mk
          (cyclePushforward hP hY p hpProper
            (m + ((r' : ℕ) : ℤ) - (((r' + 0 : ℕ) : ℤ))) γ)) := by
      rw [← hγ]
      exact (((pushforward_descends K _).2.1 hP hY p hpProper).2 γ).2
    -- the geometric core transported through the comparison at the push degree
    have hGeo' :
        (rationalEquivalenceSubspace K Y hY
            (m + ((r' : ℕ) : ℤ) - (((r' + 0 : ℕ) : ℤ)))).mkQ
          (cyclePushforward hP hY p hpProper
            (m + ((r' : ℕ) : ℤ) - (((r' + 0 : ℕ) : ℤ))) γ) =
      cast (congrArg
        (fun n : ℤ => rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2 n ⧸
          rationalEquivalenceSubspace K Y hY n)
        (by push_cast; omega : m = m + ((r' : ℕ) : ℤ) - (((r' + 0 : ℕ) : ℤ))))
        ((rationalEquivalenceSubspace K Y hY m).mkQ (Finsupp.single W (1 : ℚ))) :=
      hGeo
    have hGeoE :
        (rationalChowQuotientComparison Y hY
            (m + ((r' : ℕ) : ℤ) - (((r' + 0 : ℕ) : ℤ)))).exists.choose
          (Submodule.Quotient.mk
            (cyclePushforward hP hY p hpProper
              (m + ((r' : ℕ) : ℤ) - (((r' + 0 : ℕ) : ℤ))) γ)) =
      (rationalChowQuotientComparison Y hY
          (m + ((r' : ℕ) : ℤ) - (((r' + 0 : ℕ) : ℤ)))).exists.choose
        (cast (congrArg
          (fun n : ℤ => rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2 n ⧸
            rationalEquivalenceSubspace K Y hY n)
          (by push_cast; omega : m = m + ((r' : ℕ) : ℤ) - (((r' + 0 : ℕ) : ℤ))))
          ((rationalEquivalenceSubspace K Y hY m).mkQ (Finsupp.single W (1 : ℚ)))) := by
      have hmk : Submodule.Quotient.mk
          (cyclePushforward hP hY p hpProper
            (m + ((r' : ℕ) : ℤ) - (((r' + 0 : ℕ) : ℤ))) γ) =
        (rationalEquivalenceSubspace K Y hY
            (m + ((r' : ℕ) : ℤ) - (((r' + 0 : ℕ) : ℤ)))).mkQ
          (cyclePushforward hP hY p hpProper
            (m + ((r' : ℕ) : ℤ) - (((r' + 0 : ℕ) : ℤ))) γ) := rfl
      rw [hmk, hGeo']
    simp only [segreOperationsDMStacks, LinearMap.coe_comp, Function.comp_apply]
    rw [hPull, hStep, hGeoE]
    -- cast bookkeeping: transport the quotient cast through the comparison
    have hET : ∀ (a b : ℤ) (h : a = b)
        (q : (rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2 a ⧸
          rationalEquivalenceSubspace K Y hY a)),
        (rationalChowQuotientComparison Y hY b).exists.choose
          (cast (congrArg (fun n : ℤ => rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2 n ⧸
            rationalEquivalenceSubspace K Y hY n) h) q) =
        cast (congrArg (rationalChowGroup Y.X) h)
          ((rationalChowQuotientComparison Y hY a).exists.choose q) := by
      intro a b h q
      cases h
      rfl
    rw [hET m (m + ((r' : ℕ) : ℤ) - (((r' + 0 : ℕ) : ℤ)))
      (by push_cast; omega : m = m + ((r' : ℕ) : ℤ) - (((r' + 0 : ℕ) : ℤ)))
      ((rationalEquivalenceSubspace K Y hY m).mkQ (Finsupp.single W (1 : ℚ)))]
    have hcast : ∀ (a b : ℤ) (h : a = b)
        (x : rationalChowGroup Y.X a),
        ((h ▸ (LinearMap.id : rationalChowGroup Y.X a →ₗ[ℚ] rationalChowGroup Y.X a) :
          rationalChowGroup Y.X a →ₗ[ℚ] rationalChowGroup Y.X b) x =
            cast (congrArg (rationalChowGroup Y.X) h) x) := by
      intro a b h x
      cases h
      rfl
    simp only [hcast]
    have hCC : ∀ (a b c : ℤ) (h₁ : a = b) (h₂ : b = c)
        (x : rationalChowGroup Y.X a),
        cast (congrArg (rationalChowGroup Y.X) h₂)
          (cast (congrArg (rationalChowGroup Y.X) h₁) x) =
        cast (congrArg (rationalChowGroup Y.X) (h₁.trans h₂)) x := by
      intro a b c h₁ h₂ x
      cases h₁
      cases h₂
      rfl
    have hPI : ∀ (a b : ℤ) (h₁ h₂ : a = b) (x : rationalChowGroup Y.X a),
        cast (congrArg (rationalChowGroup Y.X) h₁) x =
        cast (congrArg (rationalChowGroup Y.X) h₂) x := by
      intro a b h₁ h₂ x
      cases h₁
      cases h₂
      rfl
    repeat rw [hCC]
    rw [hPI]
    rfl
    all_goals push_cast
    all_goals omega

end HodgeAtoms.Stack
