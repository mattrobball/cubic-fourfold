module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
import all HodgeAtoms.Nodes.«def».segre_operations_dm_stacks
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack
universe u
/-- Naturality of the raw Segre powers implies naturality of the normalized coefficients. -/
@[blueprint "segre_coeff_naturality"]
theorem segreOperationsDMStacks_coeff_naturality
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsSeparatedDMFiniteType Y)
    (F : StackFiniteLocallyFreeModule Y.X) (r : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r)
    (W : StackOver (Spec (CommRingCat.of K)))
    (hW : IsSeparatedDMFiniteType W)
    (E : StackFiniteLocallyFreeModule W.X)
    (hE : ∀ (x : W.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E.pullback x).rank t = r)
    (σ : ℤ → ℤ) (hσ : ∀ d, σ d = d + σ 0)
    (P : ∀ d, rationalChowGroup Y.X d →ₗ[ℚ] rationalChowGroup W.X (σ d))
    (hraw : ∀ (d : ℤ) (e : ℕ) (x : rationalChowGroup Y.X d),
      cast (congrArg (rationalChowGroup W.X)
        (by rw [hσ (d + (r : ℤ) - 1 - (e : ℤ)), hσ d]; omega :
            σ (d + (r : ℤ) - 1 - (e : ℤ)) = σ d + (r : ℤ) - 1 - (e : ℤ)))
        (P (d + (r : ℤ) - 1 - (e : ℤ)) ((segreOperationsDMStacks Y hY F r hF).1 e d x)) =
      (segreOperationsDMStacks W hW E r hE).1 e (σ d) (P d x))
    (m : ℤ) (i : ℕ) (γ : rationalChowGroup Y.X m) :
    cast (congrArg (rationalChowGroup W.X)
      (by rw [hσ (m - (i : ℤ)), hσ m]; omega : σ (m - (i : ℤ)) = σ m - (i : ℤ)))
      (P (m - (i : ℤ)) ((segreOperationsDMStacks Y hY F r hF).2 i m γ)) =
      (segreOperationsDMStacks W hW E r hE).2 i (σ m) (P m γ) := by
  have hPcast {a b : ℤ} (h : a = b) (x : rationalChowGroup Y.X a) :
      P b (cast (congrArg (rationalChowGroup Y.X) h) x) =
        cast (congrArg (rationalChowGroup W.X) (congrArg σ h))
          (P a x) := by cases h; rfl
  have hcast {Z : StackOver (Spec (CommRingCat.of K))} {b c : ℤ}
      (h : b = c) (y : rationalChowGroup Z.X b) :
      ((h ▸ (LinearMap.id : rationalChowGroup Z.X b →ₗ[ℚ] rationalChowGroup Z.X b)) :
          rationalChowGroup Z.X b →ₗ[ℚ] rationalChowGroup Z.X c) y =
        cast (congrArg (rationalChowGroup Z.X) h) y := by cases h; rfl
  cases r with
  | zero =>
    cases i with
    | zero =>
      simp only [segreOperationsDMStacks, hcast (Z := Y), hcast (Z := W)]
      rw [hPcast (by simp : m = m - ((0 : ℕ) : ℤ)), cast_cast]
    | succ i =>
      simp only [segreOperationsDMStacks, LinearMap.zero_apply, map_zero]
      have hcastZero {a b : ℤ} (h : a = b) :
          cast (congrArg (rationalChowGroup W.X) h) (0 : rationalChowGroup W.X a) = 0 := by
        cases h
        rfl
      exact hcastZero (by rw [hσ (m - ((i + 1 : ℕ) : ℤ)), hσ m]; omega)
  | succ r =>
    have hcoeff {Z : StackOver (Spec (CommRingCat.of K))}
        (hZ : IsSeparatedDMFiniteType Z)
        (E : StackFiniteLocallyFreeModule Z.X)
        (hE : ∀ (x : Z.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
          (E.pullback x).rank t = r + 1) (a : ℤ) (j : ℕ) (x : rationalChowGroup Z.X a) :
        (segreOperationsDMStacks Z hZ E (r + 1) hE).2 j a x =
          cast (congrArg (rationalChowGroup Z.X)
            (by push_cast; omega : a + ((r + 1 : ℕ) : ℤ) - 1 - ((r + j : ℕ) : ℤ) = a - (j : ℤ)))
            ((segreOperationsDMStacks Z hZ E (r + 1) hE).1 (r + j) a x) := by
      dsimp only [segreOperationsDMStacks]
      simp only [LinearMap.comp_apply, hcast (Z := Z)]
    rw [hcoeff, hcoeff, hPcast (by push_cast; omega :
      m + ((r + 1 : ℕ) : ℤ) - 1 - ((r + i : ℕ) : ℤ) = m - (i : ℤ))]
    simpa only [cast_cast] using
      congrArg (cast (congrArg (rationalChowGroup W.X)
        (by push_cast; omega :
          σ m + ((r + 1 : ℕ) : ℤ) - 1 - ((r + i : ℕ) : ℤ) = σ m - (i : ℤ))))
        (hraw m (r + i) γ)
end HodgeAtoms.Stack
