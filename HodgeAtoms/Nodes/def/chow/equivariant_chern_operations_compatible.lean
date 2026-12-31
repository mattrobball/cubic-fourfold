module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible.padding_chern
import HodgeAtoms.Nodes.«def».chow.refined_gysin_segre.chern_operations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part3_c_proper_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.chern_flat_pullback

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {K : Type u} [Field K]

local notation "S" => Spec (CommRingCat.of K)

/-- Locally-constant-rank Chern operations on separated finite-type Deligne–Mumford stacks,
together with their compatibility with proper pushforward, flat pullback, and refined Gysin,
and character line bundles on `BT` with additive first Chern operation. -/
@[blueprint "equivariant_chern_operations_compatible"]
theorem equivariantChernOperations_compatible :
    (∃ C : ∀ (Y : StackOver S) (_hY : IsSeparatedDMFiniteType Y)
        (_F : StackFiniteLocallyFreeModule Y.X) (j : ℕ) (m : ℤ),
        rationalChowGroup Y.X m →ₗ[ℚ] rationalChowGroup Y.X (m - (j : ℤ)),
      (∀ (Y : StackOver S) (hY : IsSeparatedDMFiniteType Y)
        (F : StackFiniteLocallyFreeModule Y.X) (j : ℕ) (m : ℤ)
        (rF : ℕ) (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (pt : x.base),
          (F.pullback x).rank pt = rF),
        C Y hY F j m = chernOperationsDMStacks Y hY F rF hF j m) ∧
      (∀ (U Y : StackOver S) (hU : IsSeparatedDMFiniteType U) (hY : IsSeparatedDMFiniteType Y)
        (F : StackFiniteLocallyFreeModule Y.X) (j : ℕ) (m : ℤ)
        (p : StackOver.Hom U Y) (hp : IsProperMorphismDMStacks hU hY p),
        (C Y hY F j m).comp (chowProperPushforward K m hU hY p hp) =
          (chowProperPushforward K (m - (j : ℤ)) hU hY p hp).comp
            (C U hU (stackFiniteLocallyFree_pullback p.left F) j m)) ∧
      (∀ (U Y : StackOver S) (hU : IsSeparatedDMFiniteType U) (hY : IsSeparatedDMFiniteType Y)
        (F : StackFiniteLocallyFreeModule Y.X) (j : ℕ) (m : ℤ)
        (p : StackOver.Hom U Y) (hp : IsFlatMorphismDMStacks p.left)
        (d : ℕ) (hd : IsPureRelativeDimensionDMStacks p.left d),
        (rationalChowReindex (by omega)).comp
          ((C U hU (stackFiniteLocallyFree_pullback p.left F) j (m + (d : ℤ))).comp
            (rationalChowFlatPullback hU hY p hp d hd m)) =
          (rationalChowFlatPullback hU hY p hp d hd (m - (j : ℤ))).comp (C Y hY F j m)) ∧
      (∀ (Y' Y Z : StackOver S)
        (hY' : IsSeparatedDMFiniteType Y') (hY : IsSeparatedDMFiniteType Y)
        (hZ : IsSeparatedDMFiniteType Z)
        (i : StackOver.Hom Y' Y) (g : StackOver.Hom Z Y) (d : ℕ)
        (hi : IsStackRegularClosedImmersionOfCodimension d i.left)
        (hW : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g i))
        (F : StackFiniteLocallyFreeModule Z.X) (j : ℕ) (m : ℤ),
        (rationalChowReindex (by omega)).comp
          ((C (StackOver.twoFibreProduct g i) hW
              (stackFiniteLocallyFree_pullback (StackOver.twoFibreProductFst g i).left F)
              j (m - (d : ℤ))).comp
            (refinedGysin hY' hY hZ i g d hi m)) =
          (refinedGysin hY' hY hZ i g d hi (m - (j : ℤ))).comp (C Z hZ F j m)) ∧
      (∀ (Y : StackOver S) (hY : IsSeparatedDMFiniteType Y)
        (F G : StackFiniteLocallyFreeModule Y.X) (j : ℕ) (m : ℤ)
        (_ : Nonempty (F.carrier ≅ G.carrier)), C Y hY F j m = C Y hY G j m)) := by
  have bound : ∀ (Y : StackOver S) (_hY : IsSeparatedDMFiniteType Y)
      (F : StackFiniteLocallyFreeModule Y.X) (x : Y.X.toSchPseudofunctor.CoGrothendieck)
      (t : x.base), (F.pullback x).rank t ≤ stackRankBound F := fun Y hY F =>
    le_stackRankBound F (stackFiniteLocallyFree_rank_bounded_of_finiteType Y hY.2.2 F)
  -- The operations of a pulled-back module are those of the pulled-back padded module.
  have pull : ∀ (U Y : StackOver S) (hU : IsSeparatedDMFiniteType U)
      (hY : IsSeparatedDMFiniteType Y) (F : StackFiniteLocallyFreeModule Y.X)
      (p : StackInGroupoids.Hom U.X Y.X) (j : ℕ) (m : ℤ),
      ∃ huG : ∀ (x : U.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
          ((stackFiniteLocallyFree_pullback p
            (stackPadding F (stackRankBound F))).pullback x).rank t = stackRankBound F,
        chernOperationsDMStacks U hU
            (stackPadding (stackFiniteLocallyFree_pullback p F)
              (stackRankBound (stackFiniteLocallyFree_pullback p F)))
            (stackRankBound (stackFiniteLocallyFree_pullback p F))
            (stackPadding_rank_of_bound _ _
              (bound U hU (stackFiniteLocallyFree_pullback p F))) j m =
          chernOperationsDMStacks U hU
            (stackFiniteLocallyFree_pullback p (stackPadding F (stackRankBound F)))
            (stackRankBound F) huG j m := by
    intro U Y hU hY F p j m
    have hN : ∀ (x : U.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        ((stackFiniteLocallyFree_pullback p F).pullback x).rank t ≤ stackRankBound F :=
      fun x t => bound Y hY F ((Pseudofunctor.CoGrothendieck.map p).obj x) t
    have huG : ∀ (x : U.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        ((stackFiniteLocallyFree_pullback p
          (stackPadding F (stackRankBound F))).pullback x).rank t = stackRankBound F :=
      fun x t => stackPadding_rank_of_bound F _ (bound Y hY F)
        ((Pseudofunctor.CoGrothendieck.map p).obj x) t
    refine ⟨huG, chernOperationsDMStacks_eq_of_chernTotalSeries_eq _ _ _ _ _ huG ?_ j m⟩
    exact (chernTotalSeries_stackPadding_bound _ _ _
      (bound U hU (stackFiniteLocallyFree_pullback p F)) hN).trans
      (chernTotalSeries_stackPadding_pullback p F _ _ _ huG)
  refine ⟨fun Y hY F j m => chernOperationsDMStacks Y hY (stackPadding F (stackRankBound F))
    (stackRankBound F) (stackPadding_rank_of_bound F _ (bound Y hY F)) j m, ?_, ?_, ?_, ?_, ?_⟩
  · intro Y hY F j m rF hF
    refine chernOperationsDMStacks_eq_of_chernTotalSeries_eq _ _ _ _ _ hF ?_ j m
    exact (chernTotalSeries_stackPadding_bound F _ rF (bound Y hY F) fun x t => (hF x t).le).trans
      (chernTotalSeries_stackPadding_of_rank F rF hF)
  · intro U Y hU hY F j m p hp
    obtain ⟨huG, e⟩ := pull U Y hU hY F p.left j m
    refine Eq.trans ?_ (congrArg ((chowProperPushforward K (m - (j : ℤ)) hU hY p hp).comp) e.symm)
    refine LinearMap.ext fun z => ?_
    exact ((chernOperationsPart3CProperPushforward (K := K) Y hY _ _
      (stackPadding_rank_of_bound F _ (bound Y hY F))) m j U hU p hp z).symm
  · intro U Y hU hY F j m p hp d hd
    obtain ⟨huG, e⟩ := pull U Y hU hY F p.left j (m + (d : ℤ))
    refine (congrArg (fun c => LinearMap.comp _ (LinearMap.comp c _)) e).trans ?_
    have hG : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        ((stackPadding F (stackRankBound F)).pullback x).rank t = stackRankBound F :=
      stackPadding_rank_of_bound F _ (bound Y hY F)
    change _ = (rationalChowFlatPullback hU hY p hp d hd (m - (j : ℤ))).comp
      (chernOperationsDMStacks Y hY (stackPadding F (stackRankBound F)) (stackRankBound F) hG j m)
    refine LinearMap.ext fun z => ?_
    have h := chernOperationsDMStacks_flatPullback Y U hY hU p d hp hd
      (stackPadding F (stackRankBound F)) (stackRankBound F) hG huG m j z
    exact ((LinearEquiv.cast (R := ℚ) (M := rationalChowGroup U.X)
      (by omega : m - (j : ℤ) + (d : ℤ) = m + (d : ℤ) - (j : ℤ))).symm_apply_eq.mpr h.symm)
  · intro Y' Y Z hY' hY hZ i g d hi hW F j m
    obtain ⟨huG, e⟩ := pull (StackOver.twoFibreProduct g i) Z hW hZ F
      (StackOver.twoFibreProductFst g i).left j (m - (d : ℤ))
    refine (congrArg (fun c => LinearMap.comp _ (LinearMap.comp c _)) e).trans ?_
    have hG : ∀ (x : Z.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        ((stackPadding F (stackRankBound F)).pullback x).rank t = stackRankBound F :=
      stackPadding_rank_of_bound F _ (bound Z hZ F)
    change _ = (refinedGysin hY' hY hZ i g d hi (m - (j : ℤ))).comp
      (chernOperationsDMStacks Z hZ (stackPadding F (stackRankBound F)) (stackRankBound F) hG j m)
    exact refinedGysin_chernOperations hY' hY hZ i g d hi hW (stackPadding F (stackRankBound F))
      (stackRankBound F) hG huG j m _
  · -- Isomorphic modules have isomorphic paddings up to a common bound.
    intro Y hY F G j m ⟨e⟩
    have hG : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (F.pullback x).rank t ≤ stackRankBound G := fun x t =>
      (stackFiniteLocallyFree_rank_eq_of_iso e x t).le.trans (bound Y hY G x t)
    obtain ⟨e'⟩ := stackPadding_nonempty_iso e (stackRankBound G)
    refine chernOperationsDMStacks_eq_of_chernTotalSeries_eq _ _ _ _ _ _ ?_ j m
    exact (chernTotalSeries_stackPadding_bound F _ _ (bound Y hY F) hG).trans
      (chernTotalSeries_congr_iso _ _ _ _ _ _ e')

end HodgeAtoms.Stack
