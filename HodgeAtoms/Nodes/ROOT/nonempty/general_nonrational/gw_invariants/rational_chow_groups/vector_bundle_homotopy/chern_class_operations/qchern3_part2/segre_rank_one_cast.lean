module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Cast of Segre at rank one. Let `K` be a field, `Y` a separated finite-type
Deligne-Mumford stack over `K`, and `F` a Cartesian finite locally free module of rank
one on `Y`. Let `p : P(F) → Y` be its projective-bundle projection (relative dimension
`0`), `m : ℤ`, `e : ℕ`, and `γ ∈ CH_m(Y)_ℚ`. Let `𝒪(1)` on `P(F)` be the twisting line
bundle: the dual of the tautological subbundle `𝒪(-1) ⊆ p^*F`, restricted to the small
étale site, as in `segreOperationsDMStacks`; it is not `𝒪(-1)` itself. Under the
identification `m + 1 - 1 - e = m - e`, `S_e(F)(γ) = p_*(c₁(𝒪(1))^e ∩ p^*γ)` in
`CH_{m-e}(Y)_ℚ`, with the cast on the right-hand side along `m + 0 - e = m - e`. -/
@[blueprint "segre_rank_one_cast"]
theorem segreRankOne_cast
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F : StackFiniteLocallyFreeModule Y.X)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = 1)
    (m : ℤ) (e : ℕ) (γ : rationalChowGroup Y.X m) :
    cast (congrArg (rationalChowGroup Y.X)
        (show m + ((1 : ℕ) : ℤ) - 1 - (e : ℤ) = m - (e : ℤ) by omega))
      (((segreOperationsDMStacks Y hY F 1 hF).1 e m) γ) =
    let F_et := stackFiniteLocallyFree_toEtale F
    let hF_et := stackFiniteLocallyFree_toEtale_hasRank hY.1 F 1 hF
    let P := stackProjectiveBundleStack Y hY.1 F_et hF_et
    let p := stackProjectiveBundleProj Y hY.1 F_et hF_et
    let hP : IsDeligneMumford P.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack P ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack P :=
      ⟨stackProjectiveBundle_isDeligneMumford hY.1 F_et hF_et,
        stackProjectiveBundle_isSeparated hY.1 hY.2.1 F_et hF_et,
        stackProjectiveBundle_isFiniteType hY.1 hY.2.2 F_et hF_et⟩
    let hpProper : IsProperMorphismDMStacks hP hY p :=
      stackProjectiveBundle_isProper hY F_et hF_et
    let hpFlat : IsFlatMorphismDMStacks p.left :=
      stackProjectiveBundle_isFlat hY.1 F_et hF_et
    let hpDim : IsPureRelativeDimensionDMStacks p.left 0 :=
      stackProjectiveBundle_isPureRelativeDimension hY.1 F_et (Nat.succ_pos 0) hF_et
    -- `tautSub` is `𝒪(-1) ⊆ p^*F`; its `twisting` field is `𝒪(1) = 𝒪(-1)∨`.
    let tautSub := stackTautologicalLineSubbundle Y hY.1 F hF
    let O1_et := stackFiniteLocallyFree_toEtale tautSub.twisting
    letI : TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf P.X.toSchPseudofunctor) O1_et :=
      etaleModuleHasRank_one_isInvertible O1_et
        (stackFiniteLocallyFree_toEtale_hasRank hP.1 tautSub.twisting 1 tautSub.twisting_rank_eq)
    let pull := rationalChowFlatPullback hP hY p hpFlat 0 hpDim m
    cast (congrArg (rationalChowGroup Y.X)
        (show m + ((0 : ℕ) : ℤ) - (e : ℤ) = m - (e : ℤ) by omega))
      (chowProperPushforward K (m + ((0 : ℕ) : ℤ) - (e : ℤ)) hP hY p hpProper
        (firstChernChowOperationIter P hP O1_et e (m + ((0 : ℕ) : ℤ)) (pull γ))) := by
  have hidcast : ∀ {a b : ℤ} (h : a = b) (z : rationalChowGroup Y.X a),
      ((h ▸ (LinearMap.id : rationalChowGroup Y.X a →ₗ[ℚ] rationalChowGroup Y.X a)) :
        rationalChowGroup Y.X a →ₗ[ℚ] rationalChowGroup Y.X b) z =
      cast (congrArg (rationalChowGroup Y.X) h) z := by
    intro a b h z
    cases h
    rfl
  have hcast : ∀ {a b c : ℤ} {x : rationalChowGroup Y.X a} (h1 : a = b) (h2 : b = c),
      cast (congrArg (rationalChowGroup Y.X) h2)
        (cast (congrArg (rationalChowGroup Y.X) h1) x) =
      cast (congrArg (rationalChowGroup Y.X) (h1.trans h2)) x := by
    intro a b c x h1 h2
    cases h1
    cases h2
    rfl
  simp only [segreOperationsDMStacks, LinearMap.coe_comp, Function.comp_apply]
  rw [hidcast]
  have heqD : m + ((0 : ℕ) : ℤ) - (e : ℤ) = m + ((1 : ℕ) : ℤ) - 1 - (e : ℤ) := by omega
  have heqC : m + ((1 : ℕ) : ℤ) - 1 - (e : ℤ) = m - (e : ℤ) := by omega
  have heqA : m + ((0 : ℕ) : ℤ) - (e : ℤ) = m - (e : ℤ) := by omega
  have heqTrans : (heqD.trans heqC) = heqA := by apply Subsingleton.elim
  let F_et := stackFiniteLocallyFree_toEtale F
  let hF_et := stackFiniteLocallyFree_toEtale_hasRank hY.1 F 1 hF
  let P := stackProjectiveBundleStack Y hY.1 F_et hF_et
  let p := stackProjectiveBundleProj Y hY.1 F_et hF_et
  let hP : IsDeligneMumford P.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack P ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack P :=
    ⟨stackProjectiveBundle_isDeligneMumford hY.1 F_et hF_et,
      stackProjectiveBundle_isSeparated hY.1 hY.2.1 F_et hF_et,
      stackProjectiveBundle_isFiniteType hY.1 hY.2.2 F_et hF_et⟩
  let hpProper : IsProperMorphismDMStacks hP hY p :=
    stackProjectiveBundle_isProper hY F_et hF_et
  let hpFlat : IsFlatMorphismDMStacks p.left :=
    stackProjectiveBundle_isFlat hY.1 F_et hF_et
  let hpDim : IsPureRelativeDimensionDMStacks p.left 0 :=
    stackProjectiveBundle_isPureRelativeDimension hY.1 F_et (Nat.succ_pos 0) hF_et
  -- `tautSub` is `𝒪(-1) ⊆ p^*F`; its `twisting` field is `𝒪(1) = 𝒪(-1)∨`.
  let tautSub := stackTautologicalLineSubbundle Y hY.1 F hF
  let O1_et := stackFiniteLocallyFree_toEtale tautSub.twisting
  haveI : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf P.X.toSchPseudofunctor) O1_et :=
    etaleModuleHasRank_one_isInvertible O1_et
      (stackFiniteLocallyFree_toEtale_hasRank hP.1 tautSub.twisting 1
        tautSub.twisting_rank_eq)
  let pull := rationalChowFlatPullback hP hY p hpFlat 0 hpDim m
  let elem : rationalChowGroup Y.X (m + ((0 : ℕ) : ℤ) - (e : ℤ)) :=
    chowProperPushforward K (m + ((0 : ℕ) : ℤ) - (e : ℤ)) hP hY p hpProper
      (firstChernChowOperationIter P hP O1_et e (m + ((0 : ℕ) : ℤ)) (pull γ))
  have hmerge := hcast (a := m + ((0 : ℕ) : ℤ) - (e : ℤ))
    (b := m + ((1 : ℕ) : ℤ) - 1 - (e : ℤ)) (c := m - (e : ℤ))
    (x := elem) heqD heqC
  rw [heqTrans] at hmerge
  exact hmerge

end HodgeAtoms.Stack
