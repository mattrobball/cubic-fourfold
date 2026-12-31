module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback.api.rational_chow_flat_pullback_def
import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward.api.chow_proper_pushforward_def
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_cycle_pushforward_comp_flat_pullback

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Pushforward along a fibrewise equivalence recovers the class after flat pullback. -/
@[blueprint "chow_iso_push_pull"]
theorem chowIso_push_pull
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
    (hfEquiv : f.left.IsFiberwiseEquiv)
    (k : ℤ) (γ : rationalChowGroup Y.X k) :
    let pull := rationalChowFlatPullback hX hY f hfFlat 0 hfDim k γ
    let push := chowProperPushforward K (k + ((0 : ℕ) : ℤ)) hX hY f hfProper
    cast (congrArg (rationalChowGroup Y.X) (show k + ((0 : ℕ) : ℤ) = k by simp))
      (push pull) = γ := by
  classical
  -- Descent of the cycle pushforward to quotients at degree `k + 0`.
  have hdesc : (rationalEquivalenceSubspace K X hX (k + ((0 : ℕ) : ℤ))) ≤
      (rationalEquivalenceSubspace K Y hY (k + ((0 : ℕ) : ℤ))).comap
        (cyclePushforward hX hY f hfProper (k + ((0 : ℕ) : ℤ))) := by
    rw [rationalEquivalenceSubspace_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨W, hW, ν, g, rfl⟩
    exact principal_divisor_pushforward hX hY f hfProper (k + ((0 : ℕ) : ℤ)) W hW ν g
  -- Casts commute with the comparison isomorphisms (by `subst`).
  have hcastE : ∀ {a b : ℤ} (h : a = b)
      (w : rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2 a ⧸
        rationalEquivalenceSubspace K Y hY a),
      cast (congrArg (rationalChowGroup Y.X) h)
          ((rationalChowQuotientComparison Y hY a).exists.choose w) =
        (rationalChowQuotientComparison Y hY b).exists.choose
          (cast (congrArg (fun d : ℤ =>
            rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2 d ⧸
              rationalEquivalenceSubspace K Y hY d) h) w) := by
    intro a b h w
    subst h
    rfl
  -- Casts commute with quotient classes of cycles (by `subst`).
  have hcastMk : ∀ {a b : ℤ} (h : a = b)
      (c : rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2 a),
      cast (congrArg (fun d : ℤ =>
          rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2 d ⧸
            rationalEquivalenceSubspace K Y hY d) h)
          (Submodule.Quotient.mk c) =
        Submodule.Quotient.mk
          (cast (congrArg (rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2) h) c) := by
    intro a b h c
    subst h
    rfl
  -- Cancellation on cycle quotients: pushforward after flat pullback is the identity.
  have hquot : ∀ β : rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2 k ⧸
        rationalEquivalenceSubspace K Y hY k,
      cast (congrArg (fun d : ℤ =>
          rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2 d ⧸
            rationalEquivalenceSubspace K Y hY d)
          (show k + ((0 : ℕ) : ℤ) = k by simp))
        (((rationalEquivalenceSubspace K X hX (k + ((0 : ℕ) : ℤ))).mapQ
            (rationalEquivalenceSubspace K Y hY (k + ((0 : ℕ) : ℤ)))
            (cyclePushforward hX hY f hfProper (k + ((0 : ℕ) : ℤ))) hdesc)
          (FlatPullback K hX hY f hfFlat 0 hfDim k β)) = β := by
    intro β
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective
      (p := rationalEquivalenceSubspace K Y hY k) β
    have hflat : FlatPullback K hX hY f hfFlat 0 hfDim k (Submodule.Quotient.mk c) =
        Submodule.Quotient.mk ((flatPullbackCycleMap hX hY f hfFlat 0 hfDim
          (flat_pullback_dimension_over_field K hX hY f hfFlat 0 hfDim) k) c) := by
      rw [FlatPullback_mkQ]
      exact Submodule.mapQ_apply _ _ _ _
    have hpushmk : ((rationalEquivalenceSubspace K X hX (k + ((0 : ℕ) : ℤ))).mapQ
          (rationalEquivalenceSubspace K Y hY (k + ((0 : ℕ) : ℤ)))
          (cyclePushforward hX hY f hfProper (k + ((0 : ℕ) : ℤ))) hdesc)
        (Submodule.Quotient.mk ((flatPullbackCycleMap hX hY f hfFlat 0 hfDim
          (flat_pullback_dimension_over_field K hX hY f hfFlat 0 hfDim) k) c)) =
        Submodule.Quotient.mk ((cyclePushforward hX hY f hfProper (k + ((0 : ℕ) : ℤ)))
          ((flatPullbackCycleMap hX hY f hfFlat 0 hfDim
            (flat_pullback_dimension_over_field K hX hY f hfFlat 0 hfDim) k) c)) :=
      Submodule.mapQ_apply _ _ _ _
    rw [hflat, hpushmk, hcastMk (show k + ((0 : ℕ) : ℤ) = k by simp) _]
    exact congrArg Submodule.Quotient.mk
      (cyclePushforward_comp_flatPullback_of_isEquivalence hX hY f hfEquiv hfProper
        hfFlat hfDim k c)
  -- Assemble through the comparison isomorphisms.
  show cast (congrArg (rationalChowGroup Y.X) (show k + ((0 : ℕ) : ℤ) = k by simp))
      ((chowProperPushforward K (k + ((0 : ℕ) : ℤ)) hX hY f hfProper)
        (rationalChowFlatPullback hX hY f hfFlat 0 hfDim k γ)) = γ
  have hpull := DFunLike.congr_fun (rationalChowFlatPullback_def hX hY f hfFlat 0 hfDim k) γ
  have hpush := DFunLike.congr_fun
    (chowProperPushforward_def K (k + ((0 : ℕ) : ℤ)) hX hY f hfProper)
    (rationalChowFlatPullback hX hY f hfFlat 0 hfDim k γ)
  simp only [LinearMap.comp_apply] at hpull hpush
  rw [hpush, hpull]
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  rw [hcastE (show k + ((0 : ℕ) : ℤ) = k by simp) _, hquot]
  exact LinearEquiv.apply_symm_apply _ _

end HodgeAtoms.Stack
