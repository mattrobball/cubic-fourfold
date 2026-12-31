module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.first_chern_chow_operation_iter_iso_congr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.first_chern_chow_operation_iter_proper_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.segre_model

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack
local notation "DM" X => IsDeligneMumford (StackOver.X X) ∧
  dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X

/-- One lift along a stack equivalence realizes every power of a line operation,
including after a further proper pushforward. -/
theorem qrrFlowLiftPowers {K : Type} [Field K] {X P Y : StackOver (Spec (.of K))}
    (hX : DM X) (hP : DM P) (hY : DM Y)
    (q : StackOver.Hom X P) (hq : q.left.IsFiberwiseEquiv)
    (p : StackOver.Hom P Y) (hp : IsProperMorphismDMStacks hP hY p)
    (f : StackOver.Hom X Y) (hf : IsProperMorphismDMStacks hX hY f)
    (he : CategoryStruct.comp (X := StackOver.toOver X) (Y := StackOver.toOver P)
      (Z := StackOver.toOver Y) q p = f)
    (B : StackFiniteLocallyFreeModule P.X)
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale B)]
    [hB : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback q.left B))]
    (m : ℤ) (x : rationalChowGroup P.X m) :
    ∃ y : rationalChowGroup X.X m, ∀ j : ℕ,
      chowProperPushforward K _ hP hY p hp
        (firstChernChowOperationIter P hP (stackFiniteLocallyFree_toEtale B) j m x) =
      chowProperPushforward K _ hX hY f hf
        (firstChernChowOperationIter X hX
          (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback q.left B)) j m y) := by
  obtain ⟨hqP, hqF, hqD⟩ := equiv_isProper_flat_pureDimensionZero hX hP q hq
  obtain ⟨i⟩ := stackFiniteLocallyFree_toEtale_pullback_iso q.left hP.1 hX.1 B
  let hi : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor)
      (rationalSectionPullbackTarget q.left hX.1 hP.1 (stackFiniteLocallyFree_toEtale B)) :=
    isInvertible_rationalSectionPullbackTarget _ _ _ (stackFiniteLocallyFree_toEtale B) inferInstance
  let y := rationalChowReindex (Int.add_zero m) (rationalChowFlatPullback hX hP q hqF 0 hqD m x)
  have hy : chowProperPushforward K m hX hP q hqP y = x :=
    chowProperPushforward_flatPullback_of_equiv hX hP q hq hqP hqF hqD m x
  refine ⟨y, fun j => ?_⟩
  erw [chowProperPushforward_of_comp_eq hX hP hY _ q p f he hqP hp hf,
    ← @firstChernChowOperationIter_iso_congr K _ X hX _ _ hi hB i j m,
    firstChernChowOperationIter_properPushforward hX hP q hqP (stackFiniteLocallyFree_toEtale B) j m y, hy]

/-- Compute the raw Segre operations on any equivalent global chart of the
projective bundle, using one lifted class and the pulled-back twisting line. -/
theorem qrrFlowSegreChart {K : Type} [Field K] {X Y : StackOver (Spec (.of K))}
    (hX : DM X) (hY : DM Y)
    (E : StackFiniteLocallyFreeModule Y.X) (r : ℕ) (hr : ∀ x t, (E.pullback x).rank t = r)
    (hr' : 1 ≤ r) (m : ℤ) (x : rationalChowGroup Y.X m) :
    let F := stackFiniteLocallyFree_toEtale E
    let hF := stackFiniteLocallyFree_toEtale_hasRank hY.1 E r hr
    let P := stackProjectiveBundleStack Y hY.1 F hF
    let p := stackProjectiveBundleProj Y hY.1 F hF
    let B := (stackTautologicalLineSubbundle Y hY.1 E hr).twisting
    ∀ (q : StackOver.Hom X P) (_ : q.left.IsFiberwiseEquiv)
      (f : StackOver.Hom X Y) (hf : IsProperMorphismDMStacks hX hY f)
      (_ : CategoryStruct.comp (X := StackOver.toOver X) (Y := StackOver.toOver P)
        (Z := StackOver.toOver Y) q p = f)
      (_ : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor)
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback q.left B))),
      ∃ y : rationalChowGroup X.X (m + (r : ℤ) - 1), ∀ j : ℕ,
        (segreOperationsDMStacks Y hY E r hr).1 j m x =
          chowProperPushforward K _ hX hY f hf
            (firstChernChowOperationIter X hX
              (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback q.left B))
              j (m + (r : ℤ) - 1) y) := by
  cases r with
  | zero => omega
  | succ r =>
    intro F hF P p B q hq f hf he hB
    obtain ⟨U, hU, π, hπ, hflat, hdim, L, hL, ⟨hu, hπ', hL'⟩, hraw⟩ :=
      exists_segreModel Y hY E r hr
    subst U
    have hπeq : π = p := eq_of_heq hπ'
    have hLeq : L = stackFiniteLocallyFree_toEtale B := eq_of_heq hL'
    subst π L
    obtain ⟨y, hy⟩ := qrrFlowLiftPowers hX hU hY q hq p hπ f hf he B _
      (rationalChowFlatPullback hU hY p hflat r hdim m x)
    have aux {a b : ℤ} (h : a = b) (u : rationalChowGroup X.X a) (j : ℕ) :
        cast (congrArg (rationalChowGroup Y.X) (show a - (j : ℤ) = b - (j : ℤ) by omega))
          (chowProperPushforward K _ hX hY f hf
            (firstChernChowOperationIter X hX
              (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback q.left B)) j a u)) =
        chowProperPushforward K _ hX hY f hf
          (firstChernChowOperationIter X hX
            (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback q.left B)) j b
            (cast (congrArg (rationalChowGroup X.X) h) u)) := by
      subst b
      rfl
    have h : m + (r : ℤ) = m + ((r + 1 : ℕ) : ℤ) - 1 := by omega
    refine ⟨cast (congrArg (rationalChowGroup X.X) h) y, fun j => ?_⟩
    rw [hraw m j x, hy j]
    exact aux h y j
end HodgeAtoms.Stack
