module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks
import HodgeAtoms.Nodes.«ROOT».nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.segre_zero_transport
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For rank `r' + 1`, the top Segre operation `S_{r'}` (Fulton's `s₀`, index rank minus one) is the identity
(Fulton, §3.1, Proposition 3.1(a)(ii)). -/
@[blueprint "HodgeAtoms.Stack.segreTopIdentity_succ"]
theorem segreTopIdentity_succ {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F : StackFiniteLocallyFreeModule Y.X)
    (r' : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r' + 1)
    (m : ℤ) (γ : rationalChowGroup Y.X m) :
    cast (congrArg (rationalChowGroup Y.X)
        (show m + ((r' + 1 : ℕ) : ℤ) - 1 - (((r' + 1) - 1 : ℕ) : ℤ) = m by omega))
      (((segreOperationsDMStacks Y hY F (r' + 1) hF).1 (r' + 1 - 1) m) γ) = γ := by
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
  have hs0S : ((segreOperationsDMStacks Y hY F (r' + 1) hF).2 0 m) γ =
      cast (congrArg (rationalChowGroup Y.X)
        (show m + ((r' + 1 : ℕ) : ℤ) - 1 - (((r' + 1) - 1 : ℕ) : ℤ) = m - ((0 : ℕ) : ℤ) by omega))
        (((segreOperationsDMStacks Y hY F (r' + 1) hF).1 (r' + 1 - 1) m) γ) :=
    hcast _ _
  have hzero := segreZero_transport Y hY F (r' + 1) (Nat.succ_pos r') hF m γ
  have hTf : cast (congrArg (rationalChowGroup Y.X)
        (show m + ((r' + 1 : ℕ) : ℤ) - 1 - (((r' + 1) - 1 : ℕ) : ℤ) = m by omega))
        (((segreOperationsDMStacks Y hY F (r' + 1) hF).1 (r' + 1 - 1) m) γ) =
      cast (congrArg (rationalChowGroup Y.X) (show m - ((0 : ℕ) : ℤ) = (m : ℤ) by omega))
        (cast (congrArg (rationalChowGroup Y.X)
          (show m + ((r' + 1 : ℕ) : ℤ) - 1 - (((r' + 1) - 1 : ℕ) : ℤ) = m - ((0 : ℕ) : ℤ) by omega))
          (((segreOperationsDMStacks Y hY F (r' + 1) hF).1 (r' + 1 - 1) m) γ)) :=
    hThelper
      (show m + ((r' + 1 : ℕ) : ℤ) - 1 - (((r' + 1) - 1 : ℕ) : ℤ) = m - ((0 : ℕ) : ℤ) by omega)
      (show m - ((0 : ℕ) : ℤ) = (m : ℤ) by omega)
      (show m + ((r' + 1 : ℕ) : ℤ) - 1 - (((r' + 1) - 1 : ℕ) : ℤ) = m by omega)
      (((segreOperationsDMStacks Y hY F (r' + 1) hF).1 (r' + 1 - 1) m) γ)
  exact hTf.trans
    ((congrArg (fun z => cast (congrArg (rationalChowGroup Y.X)
      (show m - ((0 : ℕ) : ℤ) = (m : ℤ) by omega)) z) hs0S).symm.trans hzero)

end HodgeAtoms.Stack
