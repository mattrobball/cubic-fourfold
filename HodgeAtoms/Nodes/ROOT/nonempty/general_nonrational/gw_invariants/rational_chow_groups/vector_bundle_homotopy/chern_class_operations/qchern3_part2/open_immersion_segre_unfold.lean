module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Segre unfolding in positive rank: for a Cartesian finite locally free module of rank
`r' + 1` on a separated finite-type Deligne-Mumford stack over a field,
`S_e(F')(delta) = p'_* (c_1(O_{P'}(1))^e cap p'^* delta)` with `P' = P(F')`,
`p' : P' -> Y'` the projective bundle structure morphism (proper, flat, pure relative
dimension `r'`), `O_{P'}(1)` the tautological twisting line bundle on the small etale
site of `P'`, `p'^* delta` the rational Chow flat pullback to `CH_{m + r'}(P')_Q`,
`c_1(O_{P'}(1))^e cap` the `e`-fold iterated first Chern cap in degree `m + r'`
landing in `CH_{m + r' - e}(P')_Q`, and `p'_*` proper pushforward to
`CH_{m + r' - e}(Y')_Q`, transported along
`m + ((0 : N) : Z) + (r' : Z) - (e : Z) = m + ((0 : N) : Z) + ((r' + 1 : N) : Z) - 1 - (e : Z)`
(both sides equal `m + r' - e`) via `cast`.
Here the prime-side (pulled-back bundle) instance is stated; the unprimed one is proved
inline where needed. -/
@[blueprint "open_immersion_segre_unfold"]
theorem segreOperations_openImmersion_segre_unfold
    {K : Type u} [Field K]
    (Y' : StackOver (Spec (CommRingCat.of K)))
    (hY' : IsDeligneMumford Y'.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
    (gF : StackFiniteLocallyFreeModule Y'.X)
    (r' : ℕ)
    (hgF : ∀ (x : Y'.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (gF.pullback x).rank t = r' + 1)
    (m : ℤ) (e : ℕ) (δ : rationalChowGroup Y'.X (m + ((0 : ℕ) : ℤ))) :
    let F'_et := stackFiniteLocallyFree_toEtale gF
    let hF'_et := stackFiniteLocallyFree_toEtale_hasRank hY'.1 gF (r' + 1) hgF
    let P' := (stackProjectiveBundleStack Y' hY'.1 F'_et hF'_et)
    let p' := (stackProjectiveBundleProj Y' hY'.1 F'_et hF'_et)
    let hP' : IsDeligneMumford P'.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack P' ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack P' :=
      ⟨stackProjectiveBundle_isDeligneMumford hY'.1 F'_et hF'_et,
        HodgeAtoms.stackProjectiveBundle_isSeparated hY'.1 hY'.2.1 F'_et hF'_et,
        stackProjectiveBundle_isFiniteType hY'.1 hY'.2.2 F'_et hF'_et⟩
    let hpProper' : IsProperMorphismDMStacks hP' hY' p' :=
      stackProjectiveBundle_isProper hY' F'_et hF'_et
    let hpFlat' : IsFlatMorphismDMStacks p'.left :=
      stackProjectiveBundle_isFlat hY'.1 F'_et hF'_et
    let hpRelDim' : IsPureRelativeDimensionDMStacks p'.left r' :=
      stackProjectiveBundle_isPureRelativeDimension hY'.1 F'_et (Nat.succ_pos r') hF'_et
    let taut' := stackTautologicalLineSubbundle Y' hY'.1 gF hgF
    let O1'_et := stackFiniteLocallyFree_toEtale taut'.twisting
    let hO1'_rank := stackFiniteLocallyFree_toEtale_hasRank hP'.1 taut'.twisting 1
      taut'.twisting_rank_eq
    letI : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P'.X.toSchPseudofunctor)
        O1'_et := etaleModuleHasRank_one_isInvertible O1'_et hO1'_rank
    (segreOperationsDMStacks Y' hY' gF (r' + 1) hgF).1 e (m + ((0 : ℕ) : ℤ)) δ =
      cast (congrArg (rationalChowGroup Y'.X)
          (by omega : m + ((0 : ℕ) : ℤ) + (r' : ℤ) - (e : ℤ) =
            m + ((0 : ℕ) : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ)))
        (chowProperPushforward K (m + ((0 : ℕ) : ℤ) + (r' : ℤ) - (e : ℤ)) hP' hY' p'
          hpProper'
          (firstChernChowOperationIter P' hP' O1'_et e (m + ((0 : ℕ) : ℤ) + (r' : ℤ))
            (rationalChowFlatPullback hP' hY' p' hpFlat' r' hpRelDim' (m + ((0 : ℕ) : ℤ)) δ))) := by
  have hcast : ∀ {a b : ℤ} (h : a = b) (x : rationalChowGroup Y'.X a),
      ((h ▸ (LinearMap.id : rationalChowGroup Y'.X a →ₗ[ℚ] rationalChowGroup Y'.X a)) :
          rationalChowGroup Y'.X a →ₗ[ℚ] rationalChowGroup Y'.X b) x =
        cast (congrArg (rationalChowGroup Y'.X) h) x := by
    intro a b h x; subst h; rfl
  exact hcast _ _

end HodgeAtoms.Stack
