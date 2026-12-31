module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.top_chern_forces_zero.chern_operators.chern_cap_pow
import HodgeAtoms.Nodes.«def».first_chern_cap_operator.comm

/-! An iterated first Chern cap operator commutes with a first Chern cap operator. -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace Order MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open scoped Classical

universe u

namespace HodgeAtoms.ChernOperators

/-- On a quasi-compact scheme over `F`, the iterated Chern cap `c₁(M)^r ∩ -` commutes with `c₁(N) ∩ -`. -/
@[blueprint "chern_cap_pow.comm"]
lemma chernCapPow_chernCap_comm (F : Type u) [Field F] {X : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X]
    [X.Over (Spec (CommRingCat.of F))] [LocallyOfFiniteType (X ↘ Spec (CommRingCat.of F))]
    (M N : X.Modules) [SheafOfModules.isInvertible X M]
    [SheafOfModules.isInvertible X N] (r : ℕ) (k : ℤ)
    (β : ChowGroup X ((k + 1) + r)) :
    ChernOperators.chernCapPow F M r k
        (Eq.mp (congrArg (ChowGroup X) (by ring : (k + r) = (k + r)))
          (HodgeAtoms.Chow.ChowGroup.chernCap F N (n := k + r)
            (Eq.mp (congrArg (ChowGroup X) (by ring : (k + 1) + r = (k + r) + 1)) β))) =
      HodgeAtoms.Chow.ChowGroup.chernCap F N (n := k)
        (ChernOperators.chernCapPow F M r (k + 1) β) := by
  classical
  revert k
  induction r with
  | zero =>
    intro k β
    simp only [chernCapPow_zero_apply]
    have hCapCast : ∀ (u v : ℤ) (h : u = v) (x : ChowGroup X (u + 1)),
        HodgeAtoms.Chow.ChowGroup.chernCap F N (n := v)
          (Eq.mp (congrArg (ChowGroup X) (congrArg (· + 1) h)) x) =
        Eq.mp (congrArg (ChowGroup X) h) (HodgeAtoms.Chow.ChowGroup.chernCap F N (n := u) x) := by
      rintro u _ rfl x; rfl
    have hEq := hCapCast (k + ((0 : ℕ) : ℤ)) k (by simp)
      (Eq.mp (congrArg (ChowGroup X) (by ring : (k + 1) + ((0 : ℕ) : ℤ) = (k + ((0 : ℕ) : ℤ)) + 1)) β)
    have hAssoc : ∀ (u v w : ℤ) (huv : u = v) (hvw : v = w) (x : ChowGroup X u),
        Eq.mp (congrArg (ChowGroup X) hvw) (Eq.mp (congrArg (ChowGroup X) huv) x) =
          Eq.mp (congrArg (ChowGroup X) (huv.trans hvw)) x := by
      rintro u _ _ rfl rfl x; rfl
    rw [hAssoc _ _ _ (by ring) (by simp)] at hEq
    exact hEq.symm
  | succ r ihr =>
    intro k β
    simp only [chernCapPow_succ_apply]
    have hStep := ihr k
    -- Use `HodgeAtoms.Chow.ChowGroup.chernCap_comm F` on the inner `chernCap M` and `chernCap N`!
    have hInner : ∀ (t : ℤ) (γ : ChowGroup X ((t + 1) + 1)),
        HodgeAtoms.Chow.ChowGroup.chernCap F M (n := t)
          (HodgeAtoms.Chow.ChowGroup.chernCap F N (n := t + 1) γ) =
        HodgeAtoms.Chow.ChowGroup.chernCap F N (n := t)
          (HodgeAtoms.Chow.ChowGroup.chernCap F M (n := t + 1) γ) := fun t γ =>
      HodgeAtoms.Chow.ChowGroup.chernCap_comm F N M γ
    have hgen : ∀ (a1 a2 a3 : ℤ) (h12 : a1 = a2) (h23 : a2 = a3)
        (x : ChowGroup X (a1 + 1)),
        HodgeAtoms.Chow.ChowGroup.chernCap F M (n := a2)
            (Eq.mp (congrArg (ChowGroup X) (congrArg (· + 1) h12)) x) =
          Eq.mp (congrArg (ChowGroup X) h12)
            (HodgeAtoms.Chow.ChowGroup.chernCap F M (n := a1) x) := by
      rintro a1 _ _ rfl _ x; rfl
    have hAssoc : ∀ (u v w : ℤ) (huv : u = v) (hvw : v = w) (x : ChowGroup X u),
        Eq.mp (congrArg (ChowGroup X) hvw) (Eq.mp (congrArg (ChowGroup X) huv) x) =
          Eq.mp (congrArg (ChowGroup X) (huv.trans hvw)) x := by
      rintro u _ _ rfl rfl x; rfl
    -- Rewrite the inner `chernCap M (chernCap N _)` via `hInner`, then apply `ihr k`!
    have hStep2 :
        HodgeAtoms.Chow.ChowGroup.chernCap F M (n := k + r)
          (Eq.mp (congrArg (ChowGroup X) (by push_cast; ring : k + ((r + 1 : ℕ) : ℤ) = (k + r) + 1))
            (HodgeAtoms.Chow.ChowGroup.chernCap F N (n := k + ((r + 1 : ℕ) : ℤ))
              (Eq.mp (congrArg (ChowGroup X) (by push_cast; ring : (k + 1) + ((r + 1 : ℕ) : ℤ) = (k + ((r + 1 : ℕ) : ℤ)) + 1)) β))) =
        HodgeAtoms.Chow.ChowGroup.chernCap F N (n := k + r)
          (Eq.mp (congrArg (ChowGroup X) (by push_cast; ring : (k + 1) + r = (k + r) + 1))
            (HodgeAtoms.Chow.ChowGroup.chernCap F M (n := (k + 1) + r)
              (Eq.mp (congrArg (ChowGroup X) (by push_cast; ring : (k + 1) + ((r + 1 : ℕ) : ℤ) = ((k + 1) + r) + 1)) β))) := by
      have hE : ∀ (s t : ℤ) (hst : s = t) (y : ChowGroup X ((s + 1) + 1)),
          HodgeAtoms.Chow.ChowGroup.chernCap F M (n := t)
            (Eq.mp (congrArg (ChowGroup X) (congrArg (· + 1) hst))
              (HodgeAtoms.Chow.ChowGroup.chernCap F N (n := s + 1) y)) =
          HodgeAtoms.Chow.ChowGroup.chernCap F N (n := t)
            (Eq.mp (congrArg (ChowGroup X) (congrArg (· + 1) hst))
              (HodgeAtoms.Chow.ChowGroup.chernCap F M (n := s + 1) y)) := by
        rintro s _ rfl y; exact hInner s y
      have hE' := hE (k + r) (k + r) rfl
        (Eq.mp (congrArg (ChowGroup X) (by push_cast; ring : (k + 1) + ((r + 1 : ℕ) : ℤ) = ((k + r) + 1) + 1)) β)
      have hTrans : ∀ (p q : ℤ) (hpq : p = q) (L : X.Modules) [SheafOfModules.isInvertible X L]
          (x : ChowGroup X (p + 1)),
          HodgeAtoms.Chow.ChowGroup.chernCap F L (n := q) (Eq.mp (congrArg (ChowGroup X) (congrArg (· + 1) hpq)) x) =
            Eq.mp (congrArg (ChowGroup X) hpq) (HodgeAtoms.Chow.ChowGroup.chernCap F L (n := p) x) := by
        rintro p _ rfl L _ x; rfl
      have hL := hTrans (k + r + 1) (k + ((r + 1 : ℕ) : ℤ)) (by push_cast; ring) N
        (Eq.mp (congrArg (ChowGroup X) (by push_cast; ring : (k + 1) + ((r + 1 : ℕ) : ℤ) = ((k + r) + 1) + 1)) β)
      have hR := hTrans (k + r + 1) ((k + 1) + r) (by push_cast; ring) M
        (Eq.mp (congrArg (ChowGroup X) (by push_cast; ring : (k + 1) + ((r + 1 : ℕ) : ℤ) = ((k + r) + 1) + 1)) β)
      rw [hAssoc _ _ _ (by push_cast; ring) (by push_cast; ring)] at hL
      rw [hAssoc _ _ _ (by push_cast; ring) (by push_cast; ring)] at hR
      rw [hL, hR, hAssoc _ _ _ (by push_cast; ring) (by push_cast; ring),
        hAssoc _ _ _ (by push_cast; ring) (by push_cast; ring)]
      exact hE'
    rw [hAssoc _ _ _ (by push_cast; ring) (by push_cast; ring), hStep2]
    exact hStep _

end HodgeAtoms.ChernOperators
