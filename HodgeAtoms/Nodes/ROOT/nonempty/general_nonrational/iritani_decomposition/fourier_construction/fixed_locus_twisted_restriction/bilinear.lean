module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.fundamental_class_single
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.constant_rank_ordinary.reduction
import Mathlib.LinearAlgebra.Basis.VectorSpace

public section

open AlgebraicGeometry CategoryTheory HodgeAtoms.Stack HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms

/-- Two families of Chow operations agreeing on integral pairs induce
a unique bilinear operation. Evaluation on integral classes is injective,
so a linear retraction recovers the first family from the second. -/
theorem bigJFixed_bilinear {K : Type} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (a b : ℤ) {M : Type*} [AddCommGroup M] [Module ℚ M] :
    let A := {I : IntegralClosedSubstack X // I.dimension = WithBot.some (a.toNat : ℕ∞) ∧ 0 ≤ a}
    let B := {J : IntegralClosedSubstack Y // J.dimension = WithBot.some (b.toNat : ℕ∞) ∧ 0 ≤ b}
    let x := fun I : A => closedSubstackFundamentalChowClass X hX I.1.W a
    let y := fun J : B => closedSubstackFundamentalChowClass Y hY J.1.W b
    ∀ (L : A → rationalChowGroup Y.X b →ₗ[ℚ] M) (R : B → rationalChowGroup X.X a →ₗ[ℚ] M),
      (∀ I J, L I (y J) = R J (x I)) →
      ∃! F : rationalChowGroup X.X a →ₗ[ℚ] rationalChowGroup Y.X b →ₗ[ℚ] M,
        (∀ I, F (x I) = L I) ∧ ∀ J, F.flip (y J) = R J := by
  intro A B x y L R agree
  let ev : (rationalChowGroup Y.X b →ₗ[ℚ] M) →ₗ[ℚ] (B → M) :=
    LinearMap.pi fun J => LinearMap.applyₗ (y J)
  have hinj : Function.Injective ev := by
    intro f g h
    apply rationalChowGroup_linearMap_ext hY b
    intro J
    rw [← closedSubstackFundamentalChowClass_eq_quotient_single hY J.1 b J.2]
    exact congrFun h J
  obtain ⟨ret, hret⟩ := LinearMap.exists_leftInverse_of_injective ev
    (LinearMap.ker_eq_bot.mpr hinj)
  let F := ret.comp (LinearMap.pi R)
  have left (I : A) : F (x I) = L I := by
    have eq : (LinearMap.pi R) (x I) = ev (L I) := funext fun J => (agree I J).symm
    exact (congrArg ret eq).trans (LinearMap.congr_fun hret (L I))
  refine ⟨F, ⟨left, ?_⟩, ?_⟩
  · intro J
    apply rationalChowGroup_linearMap_ext hX a
    intro I
    rw [← closedSubstackFundamentalChowClass_eq_quotient_single hX I.1 a I.2]
    exact (LinearMap.congr_fun (left I) (y J)).trans (agree I J)
  · intro G hG
    apply rationalChowGroup_linearMap_ext hX a
    intro I
    rw [← closedSubstackFundamentalChowClass_eq_quotient_single hX I.1 a I.2]
    exact (hG.1 I).trans (left I).symm

end HodgeAtoms
