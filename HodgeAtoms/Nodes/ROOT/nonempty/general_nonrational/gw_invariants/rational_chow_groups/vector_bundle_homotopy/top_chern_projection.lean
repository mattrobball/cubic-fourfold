module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_tensor
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_tensor
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionProjPair
import TauCeti.Topology.Sheaves.Cohomology.Instances

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- Top Chern projection for the projective completion of a vector bundle on a separated
finite-type Deligne–Mumford stack over a field `K`: with `P = P_X(E ⊕ 𝒪_X)`, `q : P → X` as
in `projectiveCompletionProjPair`, and `F = q^*E ⊗ 𝒪(1)` the twist of the pullback by the
tautological twisting line bundle, the top Chern operation followed by proper pushforward
along `q` recovers the identity on every rational Chow group of `X`. See the node statement. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.top_chern_projection"]
theorem topChernProjection {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (r : ℕ) (E : StackFiniteLocallyFreeModule X.X)
    (hE : ∀ (x : Pseudofunctor.CoGrothendieck X.X.toSchPseudofunctor) (t : x.base),
      (E.pullback x).rank t = r) :
    let P : StackOver (Spec (CommRingCat.of K)) := (projectiveCompletionProjPair X hX.1 E hE).1
    let q : StackOver.Hom P X := (projectiveCompletionProjPair X hX.1 E hE).2
    let hP : IsDeligneMumford P.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack P ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack P :=
      ⟨stackProjectiveBundle_isDeligneMumford hX.1 _ _,
        HodgeAtoms.stackProjectiveBundle_isSeparated hX.1 hX.2.1 _ _,
        stackProjectiveBundle_isFiniteType hX.1 hX.2.2 _ _⟩
    let hqProper : IsProperMorphismDMStacks hP hX q :=
      stackProjectiveBundle_isProper hX _ _
    let hqFlat : IsFlatMorphismDMStacks q.left :=
      stackProjectiveBundle_isFlat hX.1 _ _
    let hqRel : IsPureRelativeDimensionDMStacks q.left r :=
      stackProjectiveBundle_isPureRelativeDimension hX.1 _ (by omega) _
    let taut := projectiveCompletionTaut X hX.1 E hE
    let F : StackFiniteLocallyFreeModule P.X :=
      stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback q.left E) taut.twisting
    let hF : ∀ (x : P.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (F.pullback x).rank t = r :=
      fun x t => by
        change ((stackFiniteLocallyFree_pullback q.left E).pullback x ⊗ taut.twisting.pullback x).rank t = r
        have hrE : ((stackFiniteLocallyFree_pullback q.left E).pullback x).rank t = r :=
          hE ((Pseudofunctor.CoGrothendieck.map q.left).obj x) t
        rw [FiniteLocallyFreeSheaf.rank_tensor_apply, hrE, taut.twisting_rank_eq x t, mul_one]
    ∀ (k : ℤ) (α : rationalChowGroup X.X k),
      chowProperPushforward K k hP hX q hqProper
        (cast (congrArg (rationalChowGroup P.X) (add_sub_cancel_right k (r : ℤ)))
          (chernOperationsDMStacks P hP F r hF r (k + (r : ℤ))
            (rationalChowFlatPullback hP hX q hqFlat r hqRel k α))) = α := by
  intro P q hP hqProper hqFlat hqRel taut F hF k α
  let E₀ := stackFiniteLocallyFree_pullback q.left E
  have hE₀ : ∀ (x : P.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E₀.pullback x).rank t = r :=
    fun x t => hE ((Pseudofunctor.CoGrothendieck.map q.left).obj x) t
  let L := stackFiniteLocallyFree_toEtale taut.twisting
  have hLInv : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf P.X.toSchPseudofunctor) L :=
    etaleModuleHasRank_one_isInvertible L
      (stackFiniteLocallyFree_toEtale_hasRank hP.1 taut.twisting 1 taut.twisting_rank_eq)
  have hTensor := stackFiniteLocallyFree_toEtale_tensor hP.1 E₀ taut.twisting
  have hTwist :=
    (chernClassOperations_properties.2.2 (K := K) P hP E₀ r hE₀ L).2.2.2.2.2.2
      F hF hTensor (k + (r : ℤ))
      (rationalChowFlatPullback hP hX q hqFlat r hqRel k α)
  let castOut : rationalChowGroup P.X ((k + (r : ℤ)) - (r : ℤ)) →ₗ[ℚ]
      rationalChowGroup P.X k :=
    (LinearEquiv.cast (R := ℚ) (M := fun n : ℤ => rationalChowGroup P.X n)
      (add_sub_cancel_right k (r : ℤ))).toLinearMap
  let pushOut := (chowProperPushforward K k hP hX q hqProper).comp castOut
  change pushOut
      (chernOperationsDMStacks P hP F r hF r (k + (r : ℤ))
        (rationalChowFlatPullback hP hX q hqFlat r hqRel k α)) = α
  rw [hTwist, map_sum]
  let Eplus := projectiveCompletionBundle X E
  have hEplus : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (Eplus.pullback x).rank t = r + 1 :=
    stackFiniteLocallyFree_biprod_unit_rank E hE
  let G := stackFiniteLocallyFree_toEtale Eplus
  have hG : EtaleModuleHasRank G (r + 1) :=
    stackFiniteLocallyFree_toEtale_hasRank hX.1 Eplus (r + 1) hEplus
  let LX := stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_unit X.X)
  have hLX_rank : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((stackFiniteLocallyFree_unit X.X).pullback x).rank t = 1 :=
    fun x t => by
      change ((InvertibleSheaf.toFiniteLocallyFree x.base).obj (InvertibleSheaf.trivial x.base)).rank t = 1
      exact InvertibleSheaf.rank_toFiniteLocallyFree_apply (InvertibleSheaf.trivial x.base) t
  have hLXInv : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf X.X.toSchPseudofunctor) LX :=
    etaleModuleHasRank_one_isInvertible LX
      (stackFiniteLocallyFree_toEtale_hasRank hX.1 (stackFiniteLocallyFree_unit X.X) 1 hLX_rank)
  have hcastIter : ∀ (e : ℕ) {n₁ n₂ : ℤ} (hn : n₁ = n₂) (β : rationalChowGroup P.X n₁),
      firstChernChowOperationIter P hP L e n₂ (cast (congrArg (rationalChowGroup P.X) hn) β) =
      cast (congrArg (rationalChowGroup P.X) (congrArg (· - (e : ℤ)) hn))
        (firstChernChowOperationIter P hP L e n₁ β) := by
    rintro e n₁ _ rfl β; rfl
  have hcastPush : ∀ {n₁ n₂ : ℤ} (hn : n₁ = n₂) (β : rationalChowGroup P.X n₁),
      chowProperPushforward K n₂ hP hX q hqProper (cast (congrArg (rationalChowGroup P.X) hn) β) =
      cast (congrArg (rationalChowGroup X.X) hn)
        (chowProperPushforward K n₁ hP hX q hqProper β) := by
    rintro n₁ _ rfl β; rfl
  have hcastCast : ∀ {F : ℤ → Type (u + 1)} {n₁ n₂ n₃ : ℤ} (h1 : n₁ = n₂) (h2 : n₂ = n₃) (x : F n₁),
      cast (congrArg F h2) (cast (congrArg F h1) x) = cast (congrArg F (h1.trans h2)) x := by
    rintro F n₁ _ _ rfl rfl x; rfl
  have hcastZero : ∀ {n₁ n₂ : ℤ} (hn : n₁ = n₂),
      cast (congrArg (rationalChowGroup X.X) hn) (0 : rationalChowGroup X.X n₁) = 0 := by
    rintro n₁ _ rfl; rfl
  have hEqRecLinearId : ∀ {n₁ n₂ : ℤ} (hn : n₁ = n₂) (x : rationalChowGroup X.X n₁),
      (@Eq.rec ℤ n₁ (fun n _ => rationalChowGroup X.X n₁ →ₗ[ℚ] rationalChowGroup X.X n)
        LinearMap.id n₂ hn) x =
      cast (congrArg (rationalChowGroup X.X) hn) x := by
    rintro n₁ _ rfl x; rfl
  have hterm : ∀ i : Fin (r + 1),
      pushOut
        (cast (congrArg (rationalChowGroup P.X)
            (by omega : (k + (r : ℤ)) - (i.val : ℤ) - ((r - i.val : ℕ) : ℤ) =
              (k + (r : ℤ)) - (r : ℤ)))
          (firstChernChowOperationIter P hP L (r - i.val) ((k + (r : ℤ)) - (i.val : ℤ))
            (chernOperationsDMStacks P hP E₀ r hE₀ i.val (k + (r : ℤ))
              (rationalChowFlatPullback hP hX q hqFlat r hqRel k α)))) =
      cast (congrArg (rationalChowGroup X.X)
          (by omega : (k - (i.val : ℤ)) + ((r + 1 : ℕ) : ℤ) - 1 - ((r - i.val : ℕ) : ℤ) = k))
        ((segreOperationsDMStacks X hX Eplus (r + 1) hEplus).1 (r - i.val) (k - (i.val : ℤ))
          (chernOperationsDMStacks X hX E r hE i.val k α)) := by
    intro i
    have hPull :=
      (chernClassOperations_properties.2.2 (K := K) X hX E r hE LX).2.2.2.1.2
        k i.val (Nat.succ_pos r) G hG α
    have hPull' :
        chernOperationsDMStacks P hP E₀ r hE₀ i.val (k + (r : ℤ))
          (rationalChowFlatPullback hP hX q hqFlat r hqRel k α) =
        cast (congrArg (rationalChowGroup P.X)
            (by omega : k - (i.val : ℤ) + (r : ℤ) = (k + (r : ℤ)) - (i.val : ℤ)))
          (rationalChowFlatPullback hP hX q hqFlat r hqRel (k - (i.val : ℤ))
            (chernOperationsDMStacks X hX E r hE i.val k α)) :=
      hPull.symm
    have hLinCast : ∀ {n₁ n₂ : ℤ} (hn : n₁ = n₂) (x : rationalChowGroup P.X n₁),
        (LinearEquiv.cast (R := ℚ) (M := fun n : ℤ => rationalChowGroup P.X n) hn) x =
        cast (congrArg (rationalChowGroup P.X) hn) x := by
      rintro n₁ _ rfl x; rfl
    rw [hPull', hcastIter (r - i.val)]
    dsimp only [pushOut, castOut, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [hLinCast, hcastCast, hcastCast, hcastPush]
    have hSegre :
        (segreOperationsDMStacks X hX Eplus (r + 1) hEplus).1 (r - i.val) (k - (i.val : ℤ))
            (chernOperationsDMStacks X hX E r hE i.val k α) =
        cast (congrArg (rationalChowGroup X.X)
            (by push_cast; omega :
              (k - (i.val : ℤ)) + (r : ℤ) - ((r - i.val : ℕ) : ℤ) =
                (k - (i.val : ℤ)) + ((r + 1 : ℕ) : ℤ) - 1 - ((r - i.val : ℕ) : ℤ)))
          (chowProperPushforward K ((k - (i.val : ℤ)) + (r : ℤ) - ((r - i.val : ℕ) : ℤ))
              hP hX q hqProper
            (firstChernChowOperationIter P hP L (r - i.val) ((k - (i.val : ℤ)) + (r : ℤ))
              (rationalChowFlatPullback hP hX q hqFlat r hqRel (k - (i.val : ℤ))
                (chernOperationsDMStacks X hX E r hE i.val k α)))) := by
      exact hEqRecLinearId _ _
    rw [hSegre, hcastCast]
    all_goals omega
  simp_rw [hterm]
  rw [Finset.sum_eq_single (0 : Fin (r + 1))]
  · have hS :=
      (chernClassOperations_properties.2.1 (K := K) X hX Eplus (r + 1) hEplus
        LX (k - ((0 : ℕ) : ℤ)) r).2.2.2.2
        (Nat.succ_pos r) (chernOperationsDMStacks X hX E r hE 0 k α)
    have hC0 :=
      (chernClassOperations_properties.2.2 (K := K) X hX E r hE LX).1 k α
    have hS0 :
        cast (congrArg (rationalChowGroup X.X)
            (by omega : (k - ((0 : ℕ) : ℤ)) + ((r + 1 : ℕ) : ℤ) - 1 - (r : ℤ) = k - ((0 : ℕ) : ℤ)))
          ((segreOperationsDMStacks X hX Eplus (r + 1) hEplus).1 r (k - ((0 : ℕ) : ℤ))
            (chernOperationsDMStacks X hX E r hE 0 k α)) =
        chernOperationsDMStacks X hX E r hE 0 k α :=
      hS.2.1
    change cast (congrArg (rationalChowGroup X.X)
        (by omega : (k - ((0 : ℕ) : ℤ)) + ((r + 1 : ℕ) : ℤ) - 1 - (r : ℤ) = k))
      ((segreOperationsDMStacks X hX Eplus (r + 1) hEplus).1 r (k - ((0 : ℕ) : ℤ))
        (chernOperationsDMStacks X hX E r hE 0 k α)) = α
    rw [← hcastCast
        (by omega : (k - ((0 : ℕ) : ℤ)) + ((r + 1 : ℕ) : ℤ) - 1 - (r : ℤ) = k - ((0 : ℕ) : ℤ))
        (by omega : k - ((0 : ℕ) : ℤ) = k), hS0, hC0]
  · intro i _ hi
    have hi_pos : 1 ≤ i.val := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
    have hS :=
      (chernClassOperations_properties.2.1 (K := K) X hX Eplus (r + 1) hEplus
        LX (k - (i.val : ℤ)) (r - i.val)).2.2.2.2
        (Nat.succ_pos r) (chernOperationsDMStacks X hX E r hE i.val k α)
    have hvan : (segreOperationsDMStacks X hX Eplus (r + 1) hEplus).1 (r - i.val) (k - (i.val : ℤ))
        (chernOperationsDMStacks X hX E r hE i.val k α) = 0 :=
      hS.1 (by omega)
    rw [hvan, hcastZero]
    omega
  · intro h0
    exact absurd (Finset.mem_univ _) h0

end HodgeAtoms.Stack
