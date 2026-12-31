module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iter
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_flat_pullback
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iter.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

private theorem firstChernIterFlat_aux
    (GX GY : ℤ → Type (u + 1))
    (d : ℤ)
    (cX : ∀ t : ℤ, GX t → GX (t - 1))
    (cY : ∀ t : ℤ, GY t → GY (t - 1))
    (iterX : ∀ (e : ℕ) (t : ℤ), GX t → GX (t - (e : ℤ)))
    (iterY : ∀ (e : ℕ) (t : ℤ), GY t → GY (t - (e : ℤ)))
    (pull : ∀ t : ℤ, GY t → GX (t + d))
    (h0X : ∀ (t : ℤ) (h : t = t - ((0 : ℕ) : ℤ)) (x : GX t),
      iterX 0 t x = cast (congrArg GX h) x)
    (h0Y : ∀ (t : ℤ) (h : t = t - ((0 : ℕ) : ℤ)) (x : GY t),
      iterY 0 t x = cast (congrArg GY h) x)
    (hSX : ∀ (e : ℕ) (t : ℤ) (h : t - (e : ℤ) - 1 = t - ((e + 1 : ℕ) : ℤ)) (x : GX t),
      iterX (e + 1) t x = cast (congrArg GX h) (cX (t - (e : ℤ)) (iterX e t x)))
    (hSY : ∀ (e : ℕ) (t : ℤ) (h : t - (e : ℤ) - 1 = t - ((e + 1 : ℕ) : ℤ)) (x : GY t),
      iterY (e + 1) t x = cast (congrArg GY h) (cY (t - (e : ℤ)) (iterY e t x)))
    (hcomm : ∀ (t : ℤ) (x : GY t),
      cX (t + d) (pull t x) =
        cast (congrArg GX (by omega : (t - 1) + d = t + d - 1))
          (pull (t - 1) (cY t x)))
    (m : ℤ) (k : ℕ) (x : GY m) :
    cast (congrArg GX (show m + d - (k : ℤ) = m - (k : ℤ) + d by omega))
      (iterX k (m + d) (pull m x)) =
    pull (m - (k : ℤ)) (iterY k m x) := by
  have hcastPull : ∀ {a b : ℤ} (h : a = b) (y : GY a),
      pull b (cast (congrArg GY h) y) =
        cast (congrArg GX (congrArg (· + d) h)) (pull a y) := by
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
    have h1 : m + d = m + d - ((0 : ℕ) : ℤ) := by simp
    have h3 : m = m - ((0 : ℕ) : ℤ) := by simp
    have C0 : m + d - ((0 : ℕ) : ℤ) = m - ((0 : ℕ) : ℤ) + d := by omega
    rw [h0X (m + d) h1 (pull m x), h0Y m h3 x, hcastPull h3 x]
    exact hmerge h1 C0 _
  | succ k ih =>
    have h1 : m + d - (k : ℤ) = m - (k : ℤ) + d := by omega
    have hih : iterX k (m + d) (pull m x) =
        cast (congrArg GX (show m - (k : ℤ) + d = m + d - (k : ℤ) by omega))
          (pull (m - (k : ℤ)) (iterY k m x)) := by
      have h2 : m - (k : ℤ) + d = m - (k : ℤ) + d := rfl
      exact hcastMove h1 h2 _ _ ih
    have hiX : m + d - (k : ℤ) - 1 = m + d - ((k + 1 : ℕ) : ℤ) := by
      push_cast; omega
    have hiY : m - (k : ℤ) - 1 = m - ((k + 1 : ℕ) : ℤ) := by
      push_cast; omega
    rw [hSX k (m + d) hiX (pull m x),
      hSY k m hiY x, hcastPull hiY _, hih, hcastCX (show m - (k : ℤ) + d = m + d - (k : ℤ) by omega) _,
      hcomm (m - (k : ℤ)) _]
    have j1 : (m - (k : ℤ) - 1) + d = m - (k : ℤ) + d - 1 := by omega
    have j2 : m - (k : ℤ) + d - 1 = m + d - (k : ℤ) - 1 := by omega
    have Cgoal : m + d - ((k + 1 : ℕ) : ℤ) = m - ((k + 1 : ℕ) : ℤ) + d := by push_cast; omega
    exact (congrArg (cast (congrArg GX Cgoal))
      ((congrArg (cast (congrArg GX hiX)) (hmerge j1 j2 _)).trans
        (hmerge (j1.trans j2) hiX _))).trans
      (hmerge ((j1.trans j2).trans hiX) Cgoal _)

private theorem firstChernIterFlat_core
    {K : Type u} [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y)
    (hfFlat : IsFlatMorphismDMStacks f.left)
    (n : ℕ) (hfDim : IsPureRelativeDimensionDMStacks f.left n)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L]
    (Lp : SheafOfModules.{u + 1} (structureSheaf X.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor) Lp]
    (hcomm : ∀ (t : ℤ) (x : rationalChowGroup Y.X t),
      firstChernChowOperation X hX Lp (t + (n : ℤ))
          (rationalChowFlatPullback hX hY f hfFlat n hfDim t x) =
        cast (congrArg (rationalChowGroup X.X)
            (by omega : (t - 1) + (n : ℤ) = t + (n : ℤ) - 1))
          (rationalChowFlatPullback hX hY f hfFlat n hfDim (t - 1)
            (firstChernChowOperation Y hY L t x)))
    (m : ℤ) (e : ℕ) (γ : rationalChowGroup Y.X m) :
    cast (congrArg (rationalChowGroup X.X) (show m + (n : ℤ) - (e : ℤ) = m - (e : ℤ) + (n : ℤ) by omega))
      (firstChernChowOperationIter X hX Lp e (m + (n : ℤ))
        (rationalChowFlatPullback hX hY f hfFlat n hfDim m γ)) =
    rationalChowFlatPullback hX hY f hfFlat n hfDim (m - (e : ℤ))
      (firstChernChowOperationIter Y hY L e m γ) :=
  firstChernIterFlat_aux (rationalChowGroup X.X) (rationalChowGroup Y.X) (n : ℤ)
    (fun t x => firstChernChowOperation X hX Lp t x)
    (fun t x => firstChernChowOperation Y hY L t x)
    (fun k t x => firstChernChowOperationIter X hX Lp k t x)
    (fun k t x => firstChernChowOperationIter Y hY L k t x)
    (fun t x => rationalChowFlatPullback hX hY f hfFlat n hfDim t x)
    (firstChernChowOperationIter_zero X hX Lp)
    (firstChernChowOperationIter_zero Y hY L)
    (firstChernChowOperationIter_succ X hX Lp)
    (firstChernChowOperationIter_succ Y hY L)
    hcomm m e γ

/-- The e-fold first Chern cap commutes with flat pullback. -/
@[blueprint "first_chern_iter_flat_pullback"]
theorem firstChernIterFlatPullback
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (Y' : StackOver (Spec (CommRingCat.of K)))
    (hY' : IsDeligneMumford Y'.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
    (g : StackOver.Hom Y' Y)
    (hgFlat : IsFlatMorphismDMStacks g.left)
    (n : ℕ)
    (hgn : IsPureRelativeDimensionDMStacks g.left n)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L]
    (e : ℕ) (m : ℤ) :
    let gL := rationalSectionPullbackTarget g.left hY'.1 hY.1 L
    haveI : TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf Y'.X.toSchPseudofunctor) gL :=
      isInvertible_rationalSectionPullbackTarget g.left hY'.1 hY.1 L
        (inferInstanceAs (TauCeti.SheafOfModules.IsInvertible
          (R := structureSheaf Y.X.toSchPseudofunctor) L))
    ∀ γ : rationalChowGroup Y.X m,
      cast (congrArg (rationalChowGroup Y'.X)
          (by omega : m - (e : ℤ) + (n : ℤ) = m + (n : ℤ) - (e : ℤ)))
        (rationalChowFlatPullback hY' hY g hgFlat n hgn (m - (e : ℤ))
          (firstChernChowOperationIter Y hY L e m γ)) =
      firstChernChowOperationIter Y' hY' gL e (m + (n : ℤ))
        (rationalChowFlatPullback hY' hY g hgFlat n hgn m γ) := by
  intro _ γ
  have h := @firstChernIterFlat_core K _ Y' Y hY' hY g hgFlat n hgn L
    (inferInstanceAs (TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf Y.X.toSchPseudofunctor) L))
    (rationalSectionPullbackTarget g.left hY'.1 hY.1 L)
    (isInvertible_rationalSectionPullbackTarget g.left hY'.1 hY.1 L
      (inferInstanceAs (TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf Y.X.toSchPseudofunctor) L)))
    (fun t x => firstChow_flatPullback hY' hY g hgFlat n hgn L t x)
    m e γ
  have hcast : ∀ {a b : ℤ} (hab : a = b) (y : rationalChowGroup Y'.X a),
      cast (congrArg (rationalChowGroup Y'.X) hab.symm)
          (cast (congrArg (rationalChowGroup Y'.X) hab) y) = y := by
    intro a b hab y; cases hab; rfl
  rw [← h]
  exact hcast (show m + (n : ℤ) - (e : ℤ) = m - (e : ℤ) + (n : ℤ) by omega) _

end HodgeAtoms.Stack
