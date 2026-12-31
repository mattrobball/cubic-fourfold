module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_cap_operator_public.chernCap

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

universe u

namespace HodgeAtoms.ChernOperators

/-- The `d`-fold iterated first Chern cap operator `c₁(L)^d ∩ - : CH_{k + d}(X) →+ CH_k(X)`. -/
def chernCapPow (F : Type u) [Field F] {X : Scheme.{u}} [IsLocallyNoetherian X]
    [X.Over (Spec (.of F))] [LocallyOfFiniteType (X ↘ Spec (.of F))]
    (L : X.Modules) [SheafOfModules.isInvertible X L] :
    ∀ (d : ℕ) (k : ℤ), ChowGroup X (k + d) →+ ChowGroup X k
  | 0, k =>
      Eq.mp (congrArg (fun t => ChowGroup X (k + (0 : ℕ)) →+ ChowGroup X t) (add_zero k))
        (AddMonoidHom.id _)
  | d + 1, k =>
      have h : k + ((d + 1 : ℕ) : ℤ) = (k + (d : ℤ)) + 1 := by push_cast; ring
      (chernCapPow F L d k).comp
        ((HodgeAtoms.Chow.ChowGroup.chernCap F L (n := k + d)).comp
          (Eq.mp (congrArg (fun t => ChowGroup X (k + ((d + 1 : ℕ) : ℤ)) →+ ChowGroup X t) h)
            (AddMonoidHom.id _)))

/-- Zero iterations of first Chern cap act by the identity, with the source degree reindexed. -/
@[blueprint "HodgeAtoms.ChernOperators.chernCapPow_zero_apply"]
theorem chernCapPow_zero_apply (F : Type u) [Field F] {X : Scheme.{u}} [IsLocallyNoetherian X]
    [X.Over (Spec (.of F))] [LocallyOfFiniteType (X ↘ Spec (.of F))]
    (L : X.Modules) [SheafOfModules.isInvertible X L] (k : ℤ)
    (β : ChowGroup X (k + (0 : ℕ))) :
    chernCapPow F L 0 k β = Eq.mp (congrArg (ChowGroup X) (add_zero k)) β := by
  rw [chernCapPow.eq_1]
  have castId (m n : ℤ) (h : m = n) (γ : ChowGroup X m) :
      (Eq.mp (congrArg (fun t => ChowGroup X m →+ ChowGroup X t) h)
        (AddMonoidHom.id _)) γ = Eq.mp (congrArg (ChowGroup X) h) γ := by
    cases h
    rfl
  exact castId _ _ (add_zero k) β

/-- A successor power applies one first Chern cap, then the preceding power. -/
@[blueprint "HodgeAtoms.ChernOperators.chernCapPow_succ_apply"]
theorem chernCapPow_succ_apply (F : Type u) [Field F] {X : Scheme.{u}} [IsLocallyNoetherian X]
    [X.Over (Spec (.of F))] [LocallyOfFiniteType (X ↘ Spec (.of F))]
    (L : X.Modules) [SheafOfModules.isInvertible X L] (d : ℕ) (k : ℤ)
    (β : ChowGroup X (k + ((d + 1 : ℕ) : ℤ))) :
    chernCapPow F L (d + 1) k β =
      chernCapPow F L d k (HodgeAtoms.Chow.ChowGroup.chernCap F L (n := k + d)
        (Eq.mp (congrArg (ChowGroup X) (show k + ((d + 1 : ℕ) : ℤ) = k + (d : ℤ) + 1 by
          push_cast; ring)) β)) := by
  simp only [chernCapPow.eq_2, AddMonoidHom.comp_apply]
  have castId (m n : ℤ) (h : m = n) (γ : ChowGroup X m) :
      (Eq.mp (congrArg (fun t => ChowGroup X m →+ ChowGroup X t) h)
        (AddMonoidHom.id _)) γ = Eq.mp (congrArg (ChowGroup X) h) γ := by
    cases h
    rfl
  rw [castId _ _ (by push_cast; ring)]

end HodgeAtoms.ChernOperators
