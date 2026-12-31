module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.c1_commutation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.proper_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.open_immersion_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.projective_bundle_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.rank_one
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.rank_vanishing

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Properties of the Segre class cap operations `S_e(F) ∩ -` and `s_i(F) ∩ -` on the rational
Chow groups of a separated finite-type Deligne–Mumford stack `Y` over a field `K`:
(a) `ℚ`-linearity of `S_e(F) ∩ - : CH_m(Y)_ℚ →ₗ[ℚ] CH_{m+r-1-e}(Y)_ℚ` and
`s_i(F) ∩ - : CH_m(Y)_ℚ →ₗ[ℚ] CH_{m-i}(Y)_ℚ` (built into `segreOperationsDMStacks`);
(b) commutativity with `c₁(L) ∩ -`;
(c) the projection formula for proper morphisms `u : Y' → Y`;
(d) compatibility with flat pullback along representable open immersions and projective bundle
projections `P(G) → Y`;
(e) for a line bundle `F` (rank `1`), `S_e(F) ∩ γ = (-1)^e c₁(F)^e ∩ γ`;
(f) for `r ≥ 1`, `S_e(F) ∩ γ = 0` for `e + 2 ≤ r` and `S_{r-1}(F) ∩ γ = s_0(F) ∩ γ = γ`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2"]
theorem segreOperations_properties
    {K : Type u} [Field K] :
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
          (s 0 m γ) = γ) := by
  dsimp only
  intro Y hY F r hF L hL m e
  constructor
  · intro γ
    exact segreOperations_c1Commutation Y hY F r hF L m e γ
  constructor
  · intro Y' hY' u hu γ
    exact segreOperations_properPushforward Y hY F r hF m e Y' hY' u hu γ
  constructor
  · constructor
    · intro Y' hY' g hOpen
      exact segreOperations_openImmersionPullback Y hY F r hF m e Y' hY' g hOpen
    · intro ρ hρ G hG
      exact segreOperations_projectiveBundlePullback Y hY F r hF m e (ρ := ρ) hρ G hG
  · constructor
    · intro hr γ
      exact segreOperations_rankOne Y hY F r hF m e hr γ
    · intro hr γ
      exact segreOperations_rankVanishing Y hY F r hF m e hr γ

end HodgeAtoms.Stack
