module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.TensorProduct.Closure

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part3_a_zero_identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part3_b_commutes_with_first_chern
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part3_c_proper_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part3_d_flat_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part3_e_line_bundle_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part3_f_twist_top_chern_formula
public import Mathlib.Order.SuccPred.Fin

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped BigOperators

namespace HodgeAtoms.Stack

universe u

/-- Chern operations on rational Chow groups of separated finite-type Deligne–Mumford
stacks over a field commute with the first Chern operation and are compatible with proper
pushforward and with flat pullback along open immersions and projective bundle projections. They
satisfy the line bundle formula and the top Chern formula for a twist by a line bundle.
The latter two formulas use Cartesian realizations of the line bundle and the tensor
product on the étale site. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part3"]
theorem chernOperations_properties
    {K : Type u} [Field K] :
    let B := Spec (CommRingCat.of K)
    let Good (X : StackOver B) := IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X
    let HasRank {X : StackOver B} (E : StackFiniteLocallyFreeModule X.X) (n : ℕ) :=
      ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E.pullback x).rank t = n
    ∀ (Y : StackOver B) (hY : Good Y)
      (F : StackFiniteLocallyFreeModule Y.X) (r : ℕ) (hF : HasRank F r)
      (L : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
      [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L],
      let c := chernOperationsDMStacks Y hY F r hF
      -- (a) The operation is linear by its type, and its zeroth coefficient is the identity.
      (∀ (m : ℤ) (γ : rationalChowGroup Y.X m),
        cast (congrArg (rationalChowGroup Y.X) (by omega : m - ((0 : ℕ) : ℤ) = m))
          (c 0 m γ) = γ) ∧
      -- (b) Commutativity with the first Chern operation.
      (∀ (m : ℤ) (j : ℕ) (γ : rationalChowGroup Y.X m),
        cast (congrArg (rationalChowGroup Y.X)
          (by omega : m - (j : ℤ) - 1 = m - 1 - (j : ℤ)))
          (firstChernChowOperation Y hY L (m - (j : ℤ)) (c j m γ)) =
        c j (m - 1) (firstChernChowOperation Y hY L m γ)) ∧
      -- (c) Projection formula for proper pushforward.
      (∀ (m : ℤ) (j : ℕ) (Y' : StackOver B) (hY' : Good Y')
        (u : StackOver.Hom Y' Y) (hu : IsProperMorphismDMStacks hY' hY u)
        (γ : rationalChowGroup Y'.X m),
        let uF := stackFiniteLocallyFree_pullback u.left F
        have huF : HasRank uF r :=
          fun x t => hF ((Pseudofunctor.CoGrothendieck.map u.left).obj x) t
        chowProperPushforward K (m - (j : ℤ)) hY' hY u hu
            (chernOperationsDMStacks Y' hY' uF r huF j m γ) =
          c j m (chowProperPushforward K m hY' hY u hu γ)) ∧
      -- (d) Compatibility with flat pullback along open immersions and projective bundles.
      ((∀ (m : ℤ) (j : ℕ) (Y' : StackOver B) (hY' : Good Y') (g : StackOver.Hom Y' Y),
        representableOpenImmersion Y.X.toSchPseudofunctor Y'.X.toSchPseudofunctor g.left →
        ∃ (hgFlat : IsFlatMorphismDMStacks g.left)
          (hgDim : IsPureRelativeDimensionDMStacks g.left 0),
          let gF := stackFiniteLocallyFree_pullback g.left F
          have hgF : HasRank gF r :=
            fun x t => hF ((Pseudofunctor.CoGrothendieck.map g.left).obj x) t
          ∀ γ : rationalChowGroup Y.X m,
            cast (congrArg (rationalChowGroup Y'.X)
              (by omega : m - (j : ℤ) + (0 : ℤ) = m + (0 : ℤ) - (j : ℤ)))
              (rationalChowFlatPullback hY' hY g hgFlat 0 hgDim (m - (j : ℤ))
                (c j m γ)) =
            chernOperationsDMStacks Y' hY' gF r hgF j (m + 0)
              (rationalChowFlatPullback hY' hY g hgFlat 0 hgDim m γ)) ∧
        (∀ (m : ℤ) (j : ℕ) {ρ : ℕ} (hρ : 1 ≤ ρ)
          (G : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
          (hG : EtaleModuleHasRank G ρ),
          let P := (stackProjectiveBundleStack Y hY.1 G hG)
          let p := (stackProjectiveBundleProj Y hY.1 G hG)
          let hP : Good P :=
            ⟨stackProjectiveBundle_isDeligneMumford hY.1 G hG,
              HodgeAtoms.stackProjectiveBundle_isSeparated hY.1 hY.2.1 G hG,
              stackProjectiveBundle_isFiniteType hY.1 hY.2.2 G hG⟩
          let hpFlat : IsFlatMorphismDMStacks p.left :=
            stackProjectiveBundle_isFlat hY.1 G hG
          let hpDim : IsPureRelativeDimensionDMStacks p.left (ρ - 1) :=
            stackProjectiveBundle_isPureRelativeDimension hY.1 G (Nat.pos_of_ne_zero (by omega)) hG
          let pF := stackFiniteLocallyFree_pullback p.left F
          have hpF : HasRank pF r :=
            fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t
          ∀ γ : rationalChowGroup Y.X m,
            cast (congrArg (rationalChowGroup P.X)
              (by omega : m - (j : ℤ) + ((ρ - 1 : ℕ) : ℤ) =
                m + ((ρ - 1 : ℕ) : ℤ) - (j : ℤ)))
              (rationalChowFlatPullback hP hY p hpFlat (ρ - 1) hpDim
                (m - (j : ℤ)) (c j m γ)) =
            chernOperationsDMStacks P hP pF r hpF j (m + (ρ - 1 : ℕ))
              (rationalChowFlatPullback hP hY p hpFlat (ρ - 1) hpDim m γ))) ∧
      -- (e) The total Chern operation of a line bundle is 1 + c₁(L)t.
      ((∃ E : StackFiniteLocallyFreeModule Y.X,
          HasRank E 1 ∧ Nonempty (stackFiniteLocallyFree_toEtale E ≅ L)) ∧
        (∀ (E : StackFiniteLocallyFreeModule Y.X) (hE : HasRank E 1),
          Nonempty (stackFiniteLocallyFree_toEtale E ≅ L) →
          let cL := chernOperationsDMStacks Y hY E 1 hE
          ∀ (m : ℤ) (γ : rationalChowGroup Y.X m),
            cL 1 m γ = firstChernChowOperation Y hY L m γ ∧
            ∀ j : ℕ, 2 ≤ j → cL j m γ = 0)) ∧
      -- (f) The top Chern operation of F ⊗ L.
      (let toComm := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y.X).hom
        let fromComm := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y.X).inv
        let FL := fromComm.obj (TauCeti.SheafOfModules.tensorProduct
          (structureSheafCommRing Y.X.toSchPseudofunctor)
          (toComm.obj (stackFiniteLocallyFree_toEtale F)) (toComm.obj L))
        (∃ E : StackFiniteLocallyFreeModule Y.X,
          HasRank E r ∧ Nonempty (stackFiniteLocallyFree_toEtale E ≅ FL)) ∧
        (∀ (E : StackFiniteLocallyFreeModule Y.X) (hE : HasRank E r),
          Nonempty (stackFiniteLocallyFree_toEtale E ≅ FL) →
          ∀ (m : ℤ) (γ : rationalChowGroup Y.X m),
            chernOperationsDMStacks Y hY E r hE r m γ =
              ∑ i : Fin (r + 1),
                cast (congrArg (rationalChowGroup Y.X)
                  (by omega : m - (i.val : ℤ) - ((r - i.val : ℕ) : ℤ) = m - (r : ℤ)))
                  (firstChernChowOperationIter Y hY L (r - i.val) (m - (i.val : ℤ))
                    (c i.val m γ)))) := by
  intro B Good HasRank Y hY F r hF L hL c
  exact ⟨chernOperationsPart3AZeroIdentity Y hY F r hF,
    chernOperationsPart3BCommutesWithFirstChern Y hY F r hF L,
    chernOperationsPart3CProperPushforward Y hY F r hF,
    chernOperationsPart3DFlatPullback Y hY F r hF,
    chernOperationsPart3ELineBundleFormula Y hY L,
    chernOperationsPart3FTwistTopChernFormula Y hY F r hF L⟩


end HodgeAtoms.Stack
