module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iter
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_flat_pullback
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iter.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

private theorem firstChernIter_iso_pullback_aux
    (GX GY : ℤ → Type (u + 1))
    (cX : ∀ t : ℤ, GX t → GX (t - 1))
    (cY : ∀ t : ℤ, GY t → GY (t - 1))
    (iterX : ∀ (e : ℕ) (t : ℤ), GX t → GX (t - (e : ℤ)))
    (iterY : ∀ (e : ℕ) (t : ℤ), GY t → GY (t - (e : ℤ)))
    (pull : ∀ t : ℤ, GY t → GX (t + ((0 : ℕ) : ℤ)))
    (h0X : ∀ (t : ℤ) (h : t = t - ((0 : ℕ) : ℤ)) (x : GX t),
      iterX 0 t x = cast (congrArg GX h) x)
    (h0Y : ∀ (t : ℤ) (h : t = t - ((0 : ℕ) : ℤ)) (x : GY t),
      iterY 0 t x = cast (congrArg GY h) x)
    (hSX : ∀ (e : ℕ) (t : ℤ) (h : t - (e : ℤ) - 1 = t - ((e + 1 : ℕ) : ℤ)) (x : GX t),
      iterX (e + 1) t x = cast (congrArg GX h) (cX (t - (e : ℤ)) (iterX e t x)))
    (hSY : ∀ (e : ℕ) (t : ℤ) (h : t - (e : ℤ) - 1 = t - ((e + 1 : ℕ) : ℤ)) (x : GY t),
      iterY (e + 1) t x = cast (congrArg GY h) (cY (t - (e : ℤ)) (iterY e t x)))
    (hcomm : ∀ (t : ℤ) (x : GY t),
      cX (t + ((0 : ℕ) : ℤ)) (pull t x) =
        cast (congrArg GX (by omega : (t - 1) + ((0 : ℕ) : ℤ) = t + ((0 : ℕ) : ℤ) - 1))
          (pull (t - 1) (cY t x)))
    (m : ℤ) (k : ℕ) (x : GY m) :
    cast (congrArg GX (show m + ((0 : ℕ) : ℤ) - (k : ℤ) = m - (k : ℤ) by omega))
      (iterX k (m + ((0 : ℕ) : ℤ)) (pull m x)) =
    cast (congrArg GX (show m - (k : ℤ) + ((0 : ℕ) : ℤ) = m - (k : ℤ) by simp))
      (pull (m - (k : ℤ)) (iterY k m x)) := by
  have hcastPull : ∀ {a b : ℤ} (h : a = b) (y : GY a),
      pull b (cast (congrArg GY h) y) =
        cast (congrArg GX (congrArg (· + ((0 : ℕ) : ℤ)) h)) (pull a y) := by
    intro a b h y; cases h; rfl
  have hcastCX : ∀ {a b : ℤ} (h : a = b) (y : GX a),
      cX b (cast (congrArg GX h) y) =
        cast (congrArg GX (congrArg (· - 1) h)) (cX a y) := by
    intro a b h y; cases h; rfl
  have hmerge : ∀ {a b c : ℤ} (h₁ : a = b) (h₂ : b = c) (y : GX a),
      cast (congrArg GX h₂) (cast (congrArg GX h₁) y) =
        cast (congrArg GX (h₁.trans h₂)) y := by
    intro a b c h₁ h₂ y; cases h₁; cases h₂; rfl
  have hcastMove : ∀ {a b c : ℤ} (h₁ : a = c) (h₂ : b = c) (y : GX a) (z : GX b),
      cast (congrArg GX h₁) y = cast (congrArg GX h₂) z →
      y = cast (congrArg GX (h₂.trans h₁.symm)) z := by
    intro a b c h₁ h₂ y z h; cases h₁; cases h₂; exact h
  induction k with
  | zero =>
    have h1 : m + ((0 : ℕ) : ℤ) = m + ((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) := by simp
    have h2 : m + ((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) = m - ((0 : ℕ) : ℤ) := by omega
    have h3 : m = m - ((0 : ℕ) : ℤ) := by simp
    have h4 : m - ((0 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) = m - ((0 : ℕ) : ℤ) := by simp
    rw [h0X (m + ((0 : ℕ) : ℤ)) h1 (pull m x), h0Y m h3 x, hcastPull h3 x]
  | succ k ih =>
    have h1 : m + ((0 : ℕ) : ℤ) - (k : ℤ) = m - (k : ℤ) := by omega
    have h2 : m - (k : ℤ) + ((0 : ℕ) : ℤ) = m - (k : ℤ) := by simp
    have hih := hcastMove h1 h2 _ _ ih
    have hiX : m + ((0 : ℕ) : ℤ) - (k : ℤ) - 1 = m + ((0 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ) := by
      push_cast; omega
    have hiY : m - (k : ℤ) - 1 = m - ((k + 1 : ℕ) : ℤ) := by
      push_cast; omega
    rw [hSX k (m + ((0 : ℕ) : ℤ)) hiX (pull m x),
      hSY k m hiY x, hcastPull hiY _, hih, hcastCX (h2.trans h1.symm) _,
      hcomm (m - (k : ℤ)) _]
    have j1 : (m - (k : ℤ) - 1) + ((0 : ℕ) : ℤ) = m - (k : ℤ) + ((0 : ℕ) : ℤ) - 1 := by omega
    have j2 : m - (k : ℤ) + ((0 : ℕ) : ℤ) - 1 = m + ((0 : ℕ) : ℤ) - (k : ℤ) - 1 := by omega
    have j3 : m + ((0 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ) = m - ((k + 1 : ℕ) : ℤ) := by omega
    have j4 : (m - (k : ℤ) - 1) + ((0 : ℕ) : ℤ) = m - ((k + 1 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) := by
      push_cast; omega
    have j5 : m - ((k + 1 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) = m - ((k + 1 : ℕ) : ℤ) := by simp
    exact ((congrArg (cast (congrArg GX j3))
      ((congrArg (cast (congrArg GX hiX)) (hmerge j1 j2 _)).trans
        (hmerge (j1.trans j2) hiX _))).trans
      (hmerge ((j1.trans j2).trans hiX) j3 _)).trans (hmerge j4 j5 _).symm

private theorem firstChernIter_iso_pullback_core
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
    (L : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L]
    (Lp : SheafOfModules.{u + 1} (structureSheaf X.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor) Lp]
    (hcomm : ∀ (t : ℤ) (x : rationalChowGroup Y.X t),
      firstChernChowOperation X hX Lp (t + ((0 : ℕ) : ℤ))
          (rationalChowFlatPullback hX hY f hfFlat 0 hfDim t x) =
        cast (congrArg (rationalChowGroup X.X)
            (by omega : (t - 1) + ((0 : ℕ) : ℤ) = t + ((0 : ℕ) : ℤ) - 1))
          (rationalChowFlatPullback hX hY f hfFlat 0 hfDim (t - 1)
            (firstChernChowOperation Y hY L t x)))
    (m : ℤ) (e : ℕ) (γ : rationalChowGroup Y.X m) :
    cast (congrArg (rationalChowGroup X.X) (show m + ((0 : ℕ) : ℤ) - (e : ℤ) = m - (e : ℤ) by omega))
      (firstChernChowOperationIter X hX Lp e (m + ((0 : ℕ) : ℤ))
        (rationalChowFlatPullback hX hY f hfFlat 0 hfDim m γ)) =
    cast (congrArg (rationalChowGroup X.X) (show m - (e : ℤ) + ((0 : ℕ) : ℤ) = m - (e : ℤ) by simp))
      (rationalChowFlatPullback hX hY f hfFlat 0 hfDim (m - (e : ℤ))
        (firstChernChowOperationIter Y hY L e m γ)) :=
  firstChernIter_iso_pullback_aux (rationalChowGroup X.X) (rationalChowGroup Y.X)
    (fun t x => firstChernChowOperation X hX Lp t x)
    (fun t x => firstChernChowOperation Y hY L t x)
    (fun k t x => firstChernChowOperationIter X hX Lp k t x)
    (fun k t x => firstChernChowOperationIter Y hY L k t x)
    (fun t x => rationalChowFlatPullback hX hY f hfFlat 0 hfDim t x)
    (firstChernChowOperationIter_zero X hX Lp)
    (firstChernChowOperationIter_zero Y hY L)
    (firstChernChowOperationIter_succ X hX Lp)
    (firstChernChowOperationIter_succ Y hY L)
    hcomm m e γ

private theorem firstChernIter_iso_pullback_nolet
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
    (L : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    [instL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L]
    (m : ℤ) (e : ℕ) (γ : rationalChowGroup Y.X m) :
    cast (congrArg (rationalChowGroup X.X) (show m + ((0 : ℕ) : ℤ) - (e : ℤ) = m - (e : ℤ) by omega))
      (@firstChernChowOperationIter K _ X hX
        (rationalSectionPullbackTarget f.left hX.1 hY.1 L)
        (isInvertible_rationalSectionPullbackTarget f.left hX.1 hY.1 L instL)
        e (m + ((0 : ℕ) : ℤ)) (rationalChowFlatPullback hX hY f hfFlat 0 hfDim m γ)) =
    cast (congrArg (rationalChowGroup X.X) (show m - (e : ℤ) + ((0 : ℕ) : ℤ) = m - (e : ℤ) by simp))
      (rationalChowFlatPullback hX hY f hfFlat 0 hfDim (m - (e : ℤ))
        (firstChernChowOperationIter Y hY L e m γ)) :=
  @firstChernIter_iso_pullback_core K _ X Y hX hY f hfFlat hfDim L instL
    (rationalSectionPullbackTarget f.left hX.1 hY.1 L)
    (isInvertible_rationalSectionPullbackTarget f.left hX.1 hY.1 L instL)
    (fun t x => firstChow_flatPullback hX hY f hfFlat 0 hfDim L t x)
    m e γ

/-- For every `e : ℕ`, `m : ℤ` and `γ : rationalChowGroup Y.X m`, the `e`-fold first Chern
cap operation for the pullback sheaf `Lp` applied to the flat pullback of `γ` equals, in
`rationalChowGroup X.X (m - (e : ℤ))`, the flat pullback of `c₁(L)^e ∩ γ`: flat pullback
along the isomorphism `f` commutes with the iterated first Chern operation. -/
@[blueprint "first_chern_iter_iso_pullback"]
theorem firstChernIter_iso_pullback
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
    (hfIso : IsIso f.left)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    [instL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L]
    (m : ℤ) (e : ℕ) (γ : rationalChowGroup Y.X m) :
    let Lp : SheafOfModules.{u + 1} (structureSheaf X.X.toSchPseudofunctor) :=
      rationalSectionPullbackTarget f.left hX.1 hY.1 L
    haveI : TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf X.X.toSchPseudofunctor) Lp :=
      isInvertible_rationalSectionPullbackTarget f.left hX.1 hY.1 L instL
    let pull_m : rationalChowGroup Y.X m →ₗ[ℚ] rationalChowGroup X.X (m + ((0 : ℕ) : ℤ)) :=
      rationalChowFlatPullback hX hY f hfFlat 0 hfDim m
    let pull_me : rationalChowGroup Y.X (m - (e : ℤ)) →ₗ[ℚ]
        rationalChowGroup X.X (m - (e : ℤ) + ((0 : ℕ) : ℤ)) :=
      rationalChowFlatPullback hX hY f hfFlat 0 hfDim (m - (e : ℤ))
    let push : rationalChowGroup X.X (m - (e : ℤ)) →ₗ[ℚ] rationalChowGroup Y.X (m - (e : ℤ)) :=
      chowProperPushforward K (m - (e : ℤ)) hX hY f hfProper
    cast (congrArg (rationalChowGroup X.X) (show m + ((0 : ℕ) : ℤ) - (e : ℤ) = m - (e : ℤ) by omega))
      (firstChernChowOperationIter X hX Lp e (m + ((0 : ℕ) : ℤ)) (pull_m γ)) =
      cast (congrArg (rationalChowGroup X.X) (show m - (e : ℤ) + ((0 : ℕ) : ℤ) = m - (e : ℤ) by simp))
        (pull_me (firstChernChowOperationIter Y hY L e m γ)) :=
  firstChernIter_iso_pullback_nolet hX hY f hfFlat hfDim L m e γ

end HodgeAtoms.Stack
