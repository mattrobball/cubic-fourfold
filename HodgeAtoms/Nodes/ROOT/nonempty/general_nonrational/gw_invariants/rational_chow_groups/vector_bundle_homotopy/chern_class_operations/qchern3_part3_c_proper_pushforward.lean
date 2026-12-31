module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.proper_pushforward

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped BigOperators

namespace HodgeAtoms.Stack

universe u

/-- Chern operations satisfy the proper pushforward formula. -/
@[blueprint "qchern3_part3_c_proper_pushforward"]
theorem chernOperationsPart3CProperPushforward
    {K : Type u} [Field K] :
    let B := Spec (CommRingCat.of K)
    let HasRank {X : StackOver B} (E : StackFiniteLocallyFreeModule X.X) (n : ℕ) :=
      ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E.pullback x).rank t = n
    ∀ (Y : StackOver B) (hY : IsSeparatedDMFiniteType Y)
      (F : StackFiniteLocallyFreeModule Y.X) (r : ℕ) (hF : HasRank F r),
      let c := chernOperationsDMStacks Y hY F r hF
      (∀ (m : ℤ) (j : ℕ) (Y' : StackOver B) (hY' : IsSeparatedDMFiniteType Y')
        (u : StackOver.Hom Y' Y) (hu : IsProperMorphismDMStacks hY' hY u)
        (γ : rationalChowGroup Y'.X m),
        let uF := stackFiniteLocallyFree_pullback u.left F
        have huF : HasRank uF r :=
          fun x t => hF ((Pseudofunctor.CoGrothendieck.map u.left).obj x) t
        chowProperPushforward K (m - (j : ℤ)) hY' hY u hu
            (chernOperationsDMStacks Y' hY' uF r huF j m γ) =
          c j m (chowProperPushforward K m hY' hY u hu γ)) := by
  intro B HasRank Y hY F r hF c m j W hW f hf γ E hE
  exact chernOperationsDMStacks_naturality W hW E r hE Y hY F hF
    (fun d => d) (fun d => (add_zero d).symm)
    (fun d => chowProperPushforward K d hW hY f hf)
    (fun d e x => segreOperations_properPushforward Y hY F r hF d e W hW f hf x)
    m j γ

end HodgeAtoms.Stack
