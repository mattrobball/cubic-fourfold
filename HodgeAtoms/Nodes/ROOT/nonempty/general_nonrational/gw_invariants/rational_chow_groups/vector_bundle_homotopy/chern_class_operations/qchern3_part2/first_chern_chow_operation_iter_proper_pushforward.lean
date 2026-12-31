module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iter
public import HodgeAtoms.Nodes.def.chow.stack_rational_pushforward
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_proper_pushforward
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The `e`-fold iterated first Chern cap operation commutes with proper pushforward when the
line bundle is pulled back along the morphism: the projection formula
`u_* (c₁(u^*L)^e ∩ γ) = c₁(L)^e ∩ u_* γ` on rational Chow groups. -/
@[blueprint "firstChernChowOperationIter_properPushforward"]
theorem firstChernChowOperationIter_properPushforward
    {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L]
    (e : ℕ) (m : ℤ) (γ : rationalChowGroup X.X m) :
    let pL := rationalSectionPullbackTarget p.left hX.1 hY.1 L
    haveI : TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf X.X.toSchPseudofunctor) pL :=
      isInvertible_rationalSectionPullbackTarget _ _ _ L ‹_›
    chowProperPushforward K (m - (e : ℤ)) hX hY p hp
        (firstChernChowOperationIter X hX pL e m γ) =
      firstChernChowOperationIter Y hY L e m (chowProperPushforward K m hX hY p hp γ) := by
  intro pL
  haveI : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf X.X.toSchPseudofunctor) pL :=
    isInvertible_rationalSectionPullbackTarget _ _ _ L ‹_›
  have hcastPush : ∀ {a b : ℤ} (h : a = b) (x : rationalChowGroup X.X a),
      chowProperPushforward K b hX hY p hp
        (((h ▸ (LinearMap.id : rationalChowGroup X.X a →ₗ[ℚ] rationalChowGroup X.X a)) :
            rationalChowGroup X.X a →ₗ[ℚ] rationalChowGroup X.X b) x) =
      (((h ▸ (LinearMap.id : rationalChowGroup Y.X a →ₗ[ℚ] rationalChowGroup Y.X a)) :
          rationalChowGroup Y.X a →ₗ[ℚ] rationalChowGroup Y.X b)
        (chowProperPushforward K a hX hY p hp x)) := by
    intro a b h x; subst h; rfl
  induction e with
  | zero =>
    unfold firstChernChowOperationIter
    exact hcastPush (by simp : m = m - ((0 : ℕ) : ℤ)) γ
  | succ e ih =>
    have hEq : m - (e : ℤ) - 1 = m - ((e + 1 : ℕ) : ℤ) := by push_cast; omega
    calc
      chowProperPushforward K (m - ((e + 1 : ℕ) : ℤ)) hX hY p hp
          (firstChernChowOperationIter X hX pL (e + 1) m γ)
        = chowProperPushforward K (m - ((e + 1 : ℕ) : ℤ)) hX hY p hp
            (((hEq ▸ (LinearMap.id : rationalChowGroup X.X (m - (e : ℤ) - 1) →ₗ[ℚ] _)) :
                rationalChowGroup X.X (m - (e : ℤ) - 1) →ₗ[ℚ]
                  rationalChowGroup X.X (m - ((e + 1 : ℕ) : ℤ)))
              (firstChernChowOperation X hX pL (m - (e : ℤ))
                (firstChernChowOperationIter X hX pL e m γ))) := rfl
      _ = ((hEq ▸ (LinearMap.id : rationalChowGroup Y.X (m - (e : ℤ) - 1) →ₗ[ℚ] _)) :
              rationalChowGroup Y.X (m - (e : ℤ) - 1) →ₗ[ℚ]
                rationalChowGroup Y.X (m - ((e + 1 : ℕ) : ℤ)))
            (chowProperPushforward K (m - (e : ℤ) - 1) hX hY p hp
              (firstChernChowOperation X hX pL (m - (e : ℤ))
                (firstChernChowOperationIter X hX pL e m γ))) := hcastPush hEq _
      _ = ((hEq ▸ (LinearMap.id : rationalChowGroup Y.X (m - (e : ℤ) - 1) →ₗ[ℚ] _)) :
              rationalChowGroup Y.X (m - (e : ℤ) - 1) →ₗ[ℚ]
                rationalChowGroup Y.X (m - ((e + 1 : ℕ) : ℤ)))
            (firstChernChowOperation Y hY L (m - (e : ℤ))
              (chowProperPushforward K (m - (e : ℤ)) hX hY p hp
                (firstChernChowOperationIter X hX pL e m γ))) := by
          congr 1
          exact (firstChow_properPushforward hX hY p hp L (m - (e : ℤ)) _).symm
      _ = firstChernChowOperationIter Y hY L (e + 1) m
            (chowProperPushforward K m hX hY p hp γ) := by
          rw [ih]; rfl

end HodgeAtoms.Stack
