module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks
import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks.segre_zero_eq_id_dm_stacks

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The zeroth Segre operation fixes every class, transported along `m - 0 = m`, given the
provider form of the zeroth Segre operation. -/
@[blueprint "HodgeAtoms.Stack.segreZero_transport"]
theorem segreZero_transport {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F : StackFiniteLocallyFreeModule Y.X)
    (r : ℕ) (hr : 1 ≤ r)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r)
    (m : ℤ) (γ : rationalChowGroup Y.X m) :
    cast (congrArg (rationalChowGroup Y.X)
        (show m - ((0 : ℕ) : ℤ) = m by omega))
      (((segreOperationsDMStacks Y hY F r hF).2 0 m) γ) = γ := by
  have key := segreZero_eq_id_dm_stacks Y hY F r hr hF m
  have hcast : ∀ {a b : ℤ} (h : a = b) (x : rationalChowGroup Y.X a),
      (((h ▸ (LinearMap.id : rationalChowGroup Y.X a →ₗ[ℚ] rationalChowGroup Y.X a) :
        rationalChowGroup Y.X a →ₗ[ℚ] rationalChowGroup Y.X b)) x) =
        cast (congrArg (rationalChowGroup Y.X) h) x := by
    intro a b h x
    cases h
    rfl
  have hcastself : ∀ {a : ℤ} (e : a = a) (x : rationalChowGroup Y.X a),
      cast (congrArg (rationalChowGroup Y.X) e) x = x := by
    intro a e x
    cases e
    rfl
  have hThelper : ∀ {a b c : ℤ} (h1 : a = b) (h2 : b = c) (h3 : a = c)
      (x : rationalChowGroup Y.X a),
      cast (congrArg (rationalChowGroup Y.X) h3) x =
        cast (congrArg (rationalChowGroup Y.X) h2)
          (cast (congrArg (rationalChowGroup Y.X) h1) x) := by
    intro a b c h1 h2 h3 x
    cases h1
    cases h2
    cases h3
    rfl
  have hγ := LinearMap.congr_fun key γ
  rw [hγ]
  exact congrArg
    (fun z => cast (congrArg (rationalChowGroup Y.X)
      (show m - ((0 : ℕ) : ℤ) = (m : ℤ) by omega)) z)
    (hcast (by simp : (m : ℤ) = m - ((0 : ℕ) : ℤ)) γ) |>.trans
      ((hThelper (by simp : (m : ℤ) = m - ((0 : ℕ) : ℤ))
        (show m - ((0 : ℕ) : ℤ) = (m : ℤ) by omega)
        (((by simp : (m : ℤ) = m - ((0 : ℕ) : ℤ)).trans
          (show m - ((0 : ℕ) : ℤ) = (m : ℤ) by omega))) γ).symm.trans
          (hcastself (((by simp : (m : ℤ) = m - ((0 : ℕ) : ℤ)).trans
            (show m - ((0 : ℕ) : ℤ) = (m : ℤ) by omega))) γ))

end HodgeAtoms.Stack
