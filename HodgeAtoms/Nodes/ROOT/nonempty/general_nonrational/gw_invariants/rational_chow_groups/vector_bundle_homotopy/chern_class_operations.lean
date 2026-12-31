module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.TensorProduct.Closure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part3
public import Mathlib.Order.SuccPred.Fin

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped BigOperators

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped BigOperators

namespace HodgeAtoms.Stack

universe u

/-- Chern operations on rational Chow groups of separated finite-type Deligne–Mumford
stacks over a field commute with the first Chern operation and are compatible with proper
pushforward and with flat pullback along open immersions and projective bundle projections. They
satisfy the line bundle formula and the top Chern formula for a twist by a line bundle.
The latter two formulas use Cartesian realizations of the line bundle and the tensor
product on the étale site. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations"]
theorem chernClassOperations_properties :
    (∀ {K : Type u} [Field K],
let B := Spec (CommRingCat.of K)
    let Good (X : StackOver B) := IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X
    -- (b) Vanishing on R_m(Y)_ℚ, inducing c₁(L) ∩ - : CH_m(Y)_ℚ →ₗ[ℚ] CH_{m-1}(Y)_ℚ
    ∃ hvan : ∀ (Y : StackOver B) (hY : Good Y)
        (L : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
        [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L]
        (m : ℤ),
        rationalEquivalenceSubspace K Y hY m ≤
          LinearMap.ker (firstChernOperationDMStacks Y hY L m),
      ∀ (Y : StackOver B) (hY : Good Y)
        (L M : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
        [hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L]
        [hM : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) M]
        (m : ℤ),
        -- (a) Independence of N ≥ 1, nonzero rational section s of L^{⊗N}|_W, and normalization
        (∀ (W : IntegralClosedSubstack Y)
          (hWdim : W.dimension = WithBot.some (Int.toNat m : ℕ∞)) (hm : 0 ≤ m)
          (N : ℕ) (hN : 1 ≤ N),
          let hW := wholeIntegralClosedSubstack Y W
          let hWDM := hW.isDeligneMumford
          let LW := restrictLineBundleToSubstack
            (ClosedSubstack.inclusionOver Y W.W).left hY.1 hWDM L
          let LN_pow := (TauCeti.SheafOfModules.nFoldSheafTensorPower
            (structureSheafCommRing W.W.toStack.toSchPseudofunctor) LW N).1
          let LN : SheafOfModules.{u + 1} (structureSheaf W.W.toStack.toSchPseudofunctor) :=
            (SheafOfModules.restrictScalars.{u + 1}
              (structureSheafComparison W.W.toStack).inv).obj LN_pow
          ∀ (s : rationalSection W.W.toStack LN)
            (hs : s ≠ zeroRationalSection W.W.toStack LN)
            (a : normalizationDatum Y W),
            let hLNInv := isInvertible_restrictScalars_of_isIso
              (structureSheafComparison W.W.toStack).inv LN_pow
              (hM := isInvertible_nFoldSheafTensorPower
                (structureSheafCommRing W.W.toStack.toSchPseudofunctor) LW N hN
                (hE := isInvertible_restrictLineBundleToSubstack Y hY.1 L W))
            let divCycle := firstChernNormalizedDivisor Y W hWDM LN hLNInv s hs a (m - 1)
            let pushed := cyclePushforward
              ⟨a.sourceWhole.isDeligneMumford, a.sourceWhole.isSeparated,
                a.sourceWhole.isFiniteType⟩
              hY
              (show a.source.toOver ⟶ Y.toOver from a.nu ≫ ClosedSubstack.inclusionOver Y W.W)
              (normalization_pushforward_proper Y W a)
              (m - 1)
              divCycle
            ((N : ℚ)⁻¹) • (rationalChowQuotientComparison Y hY (m - 1)).exists.choose
                (Submodule.Quotient.mk pushed) =
              firstChernOperationDMStacks Y hY L m (Finsupp.single ⟨W, hWdim, hm⟩ 1)) ∧
        -- (c) Additivity in L ⊗ M and commutativity
        (let toCommY := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y.X).hom
         let fromCommY := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y.X).inv
         let LM := fromCommY.obj (TauCeti.SheafOfModules.tensorProduct
           (structureSheafCommRing Y.X.toSchPseudofunctor) (toCommY.obj L) (toCommY.obj M))
         haveI : TauCeti.SheafOfModules.IsInvertible
             (R := TauCeti.SheafOfModules.ringCatSheaf
               (structureSheafCommRing Y.X.toSchPseudofunctor))
             (toCommY.obj L) :=
           isInvertible_restrictScalars_of_isIso
             (structureSheafComparison Y.X).hom L (hM := hL)
         haveI : TauCeti.SheafOfModules.IsInvertible
             (R := TauCeti.SheafOfModules.ringCatSheaf
               (structureSheafCommRing Y.X.toSchPseudofunctor))
             (toCommY.obj M) :=
           isInvertible_restrictScalars_of_isIso
             (structureSheafComparison Y.X).hom M (hM := hM)
         haveI : TauCeti.SheafOfModules.IsInvertible
             (R := structureSheaf Y.X.toSchPseudofunctor) LM :=
           isInvertible_restrictScalars_of_isIso
             (structureSheafComparison Y.X).inv _
             (hM := TauCeti.SheafOfModules.IsInvertible.tensorProduct
               (R := structureSheafCommRing Y.X.toSchPseudofunctor)
               (M := toCommY.obj L) (N := toCommY.obj M))
         firstChernChowOperation Y hY LM m = firstChernChowOperation Y hY L m + firstChernChowOperation Y hY M m ∧
         ∀ γ : rationalChowGroup Y.X m,
           firstChernChowOperation Y hY L (m - 1) (firstChernChowOperation Y hY M m γ) = firstChernChowOperation Y hY M (m - 1) (firstChernChowOperation Y hY L m γ)) ∧
        -- (d) Projection formula for proper morphisms u : Y' → Y
        (∀ (Y' : StackOver B) (hY' : Good Y')
          (u : StackOver.Hom Y' Y) (hu : IsProperMorphismDMStacks hY' hY u)
          (γ : rationalChowGroup Y'.X m),
          let uL := rationalSectionPullbackTarget u.left hY'.1 hY.1 L
          haveI : TauCeti.SheafOfModules.IsInvertible
              (R := structureSheaf Y'.X.toSchPseudofunctor) uL :=
            isInvertible_rationalSectionPullbackTarget u.left hY'.1 hY.1 L hL
          chowProperPushforward K (m - 1) hY' hY u hu (firstChernChowOperation Y' hY' uL m γ) =
            firstChernChowOperation Y hY L m (chowProperPushforward K m hY' hY u hu γ)) ∧
        -- (e) Flat pullback for open immersions and projective bundle projections
        ((∀ (Y' : StackOver B) (hY' : Good Y') (g : StackOver.Hom Y' Y),
          representableOpenImmersion Y.X.toSchPseudofunctor Y'.X.toSchPseudofunctor g.left →
          ∃ (hgFlat : IsFlatMorphismDMStacks g.left)
            (hgDim : IsPureRelativeDimensionDMStacks g.left 0),
            let gL := rationalSectionPullbackTarget g.left hY'.1 hY.1 L
            haveI : TauCeti.SheafOfModules.IsInvertible
                (R := structureSheaf Y'.X.toSchPseudofunctor) gL :=
              isInvertible_rationalSectionPullbackTarget g.left hY'.1 hY.1 L hL
            ∀ γ : rationalChowGroup Y.X m,
              cast (congrArg (rationalChowGroup Y'.X) (sub_add_eq_add_sub m 1 (0 : ℕ)))
                (rationalChowFlatPullback hY' hY g hgFlat 0 hgDim (m - 1) (firstChernChowOperation Y hY L m γ)) =
              firstChernChowOperation Y' hY' gL (m + (0 : ℕ))
                (rationalChowFlatPullback hY' hY g hgFlat 0 hgDim m γ)) ∧
        (∀ {ρ : ℕ} (_hρ : 1 ≤ ρ)
          (G : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
          (hG : EtaleModuleHasRank G ρ),
          let P := (stackProjectiveBundleStack Y hY.1 G hG)
          let p := (stackProjectiveBundleProj Y hY.1 G hG)
          ∃ (hP : Good P)
            (hpFlat : IsFlatMorphismDMStacks p.left)
            (hpDim : IsPureRelativeDimensionDMStacks p.left (ρ - 1)),
            let pL := rationalSectionPullbackTarget p.left hP.1 hY.1 L
            haveI : TauCeti.SheafOfModules.IsInvertible
                (R := structureSheaf P.X.toSchPseudofunctor) pL :=
              isInvertible_rationalSectionPullbackTarget p.left hP.1 hY.1 L hL
            ∀ γ : rationalChowGroup Y.X m,
              cast (congrArg (rationalChowGroup P.X)
                  (sub_add_eq_add_sub m 1 ((ρ - 1 : ℕ) : ℤ)))
                (rationalChowFlatPullback hP hY p hpFlat (ρ - 1) hpDim (m - 1) (firstChernChowOperation Y hY L m γ)) =
              firstChernChowOperation P hP pL (m + ((ρ - 1 : ℕ) : ℤ))
                (rationalChowFlatPullback hP hY p hpFlat (ρ - 1) hpDim m γ)))) ∧
    (∀ {K : Type u} [Field K],
let B := Spec (CommRingCat.of K)
    let Good (X : StackOver B) := IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X
    ∀ (Y : StackOver B) (hY : Good Y)
      (F : StackFiniteLocallyFreeModule Y.X)
      (r : ℕ)
      (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (F.pullback x).rank t = r)
      (L : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
      [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L]
      (m : ℤ) (e : ℕ),
      let S := (segreOperationsDMStacks Y hY F r hF).1
      let s := (segreOperationsDMStacks Y hY F r hF).2
      -- (b) Commutativity with c₁(L) ∩ -
      (∀ γ : rationalChowGroup Y.X m,
        cast (congrArg (rationalChowGroup Y.X)
            (by omega : m + (r : ℤ) - 1 - (e : ℤ) - 1 = m - 1 + (r : ℤ) - 1 - (e : ℤ)))
          (firstChernChowOperation Y hY L (m + (r : ℤ) - 1 - (e : ℤ)) (S e m γ)) =
        S e (m - 1) (firstChernChowOperation Y hY L m γ)) ∧
      -- (c) Projection formula for proper morphisms u : Y' → Y
      (∀ (Y' : StackOver B) (hY' : Good Y')
        (u : StackOver.Hom Y' Y) (hu : IsProperMorphismDMStacks hY' hY u)
        (γ : rationalChowGroup Y'.X m),
        let uF := stackFiniteLocallyFree_pullback u.left F
        have huF : ∀ (x : Y'.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
            (uF.pullback x).rank t = r :=
          fun x t => hF ((Pseudofunctor.CoGrothendieck.map u.left).obj x) t
        chowProperPushforward K (m + (r : ℤ) - 1 - (e : ℤ)) hY' hY u hu
            ((segreOperationsDMStacks Y' hY' uF r huF).1 e m γ) =
          S e m (chowProperPushforward K m hY' hY u hu γ)) ∧
      -- (d) Compatibility with flat pullback along open immersions and projective bundle projections
      ((∀ (Y' : StackOver B) (hY' : Good Y') (g : StackOver.Hom Y' Y),
        representableOpenImmersion Y.X.toSchPseudofunctor Y'.X.toSchPseudofunctor g.left →
        ∃ (hgFlat : IsFlatMorphismDMStacks g.left)
          (hgDim : IsPureRelativeDimensionDMStacks g.left 0),
          let gF := stackFiniteLocallyFree_pullback g.left F
          have hgF : ∀ (x : Y'.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
              (gF.pullback x).rank t = r :=
            fun x t => hF ((Pseudofunctor.CoGrothendieck.map g.left).obj x) t
          ∀ γ : rationalChowGroup Y.X m,
            cast (congrArg (rationalChowGroup Y'.X)
                (by omega : m + (r : ℤ) - 1 - (e : ℤ) + ((0 : ℕ) : ℤ) =
                  m + ((0 : ℕ) : ℤ) + (r : ℤ) - 1 - (e : ℤ)))
              (rationalChowFlatPullback hY' hY g hgFlat 0 hgDim (m + (r : ℤ) - 1 - (e : ℤ))
                (S e m γ)) =
            (segreOperationsDMStacks Y' hY' gF r hgF).1 e (m + ((0 : ℕ) : ℤ))
              (rationalChowFlatPullback hY' hY g hgFlat 0 hgDim m γ)) ∧
      (∀ {ρ : ℕ} (hρ : 1 ≤ ρ)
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
        have hpF : ∀ (x : P.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
            (pF.pullback x).rank t = r :=
          fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t
        ∀ γ : rationalChowGroup Y.X m,
          cast (congrArg (rationalChowGroup P.X)
              (by omega : m + (r : ℤ) - 1 - (e : ℤ) + ((ρ - 1 : ℕ) : ℤ) =
                m + ((ρ - 1 : ℕ) : ℤ) + (r : ℤ) - 1 - (e : ℤ)))
            (rationalChowFlatPullback hP hY p hpFlat (ρ - 1) hpDim (m + (r : ℤ) - 1 - (e : ℤ))
              (S e m γ)) =
          (segreOperationsDMStacks P hP pF r hpF).1 e (m + ((ρ - 1 : ℕ) : ℤ))
            (rationalChowFlatPullback hP hY p hpFlat (ρ - 1) hpDim m γ))) ∧
      -- (e) Line bundle case: S_e(F) ∩ γ = (-1)^e c₁(F)^e ∩ γ
      (∀ (hr : r = 1) (γ : rationalChowGroup Y.X m),
        let hF1 : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
            (F.pullback x).rank t = 1 :=
          fun x t => (hF x t).trans hr
        let F_et := stackFiniteLocallyFree_toEtale F
        let hF_rank := stackFiniteLocallyFree_toEtale_hasRank hY.1 F 1 hF1
        letI : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor)
            F_et := etaleModuleHasRank_one_isInvertible F_et hF_rank
        cast (congrArg (rationalChowGroup Y.X)
            (by omega : m + (r : ℤ) - 1 - (e : ℤ) = m - (e : ℤ)))
          (S e m γ) =
        ((-1 : ℚ) ^ e) • firstChernChowOperationIter Y hY F_et e m γ) ∧
      -- (f) Vanishing for 0 ≤ e ≤ r - 2 and S_{r-1}(F) ∩ γ = s_0(F) ∩ γ = γ when r ≥ 1
      (∀ (hr : 1 ≤ r) (γ : rationalChowGroup Y.X m),
        (e + 2 ≤ r → S e m γ = 0) ∧
        cast (congrArg (rationalChowGroup Y.X)
            (by omega : m + (r : ℤ) - 1 - ((r - 1 : ℕ) : ℤ) = m))
          (S (r - 1) m γ) = γ ∧
        cast (congrArg (rationalChowGroup Y.X)
            (by omega : m - ((0 : ℕ) : ℤ) = m))
          (s 0 m γ) = γ)) ∧
    (∀ {K : Type u} [Field K],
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
                    (c i.val m γ))))) := by
  constructor
  · exact firstChernOperation_properties
  constructor
  · exact segreOperations_properties
  · exact chernOperations_properties

end HodgeAtoms.Stack
