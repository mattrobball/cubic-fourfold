module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_coefficient
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
import TauCeti.AlgebraicGeometry.AlgebraicCycle.OverField
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.scheme_stack_pushforward_principal_divisor_norm.scheme_stack_single_pushforward_height
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.scheme_stack_pushforward_principal_divisor_norm.scheme_stack_linear_extension

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TensorProduct Order
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

open Classical in
/-- For a proper morphism `g : S₁ ⟶ S₂` of separated quasi-compact locally-of-finite-type schemes
over a field `K`, proper pushforward of rational `k`-cycles on the associated scheme stacks agrees
pointwise, under the cycle basis comparisons `e₁`, `e₂`, with Mathlib/TauCeti's scheme cycle
pushforward `AlgebraicCycle.map g height height`. -/
@[blueprint "generically_finite_image.scheme_stack_cycle_pushforward_eq_map_height"]
theorem schemeStack_cyclePushforward_pointCoefficient_eq_map_height {K : Type u} [Field K]
    (k : ℤ)
    (S₁ S₂ : Scheme.{u}) [S₁.Over (Spec (.of K))] [S₂.Over (Spec (.of K))]
    [IsSeparated (S₁ ↘ Spec (.of K))]
    [LocallyOfFiniteType (S₁ ↘ Spec (.of K))]
    [QuasiCompact (S₁ ↘ Spec (.of K))]
    [IsSeparated (S₂ ↘ Spec (.of K))]
    [LocallyOfFiniteType (S₂ ↘ Spec (.of K))]
    [QuasiCompact (S₂ ↘ Spec (.of K))]
    (g : S₁ ⟶ S₂) [g.IsOver (Spec (.of K))] [IsProper g]
    (hS₁ : IsDeligneMumford
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₁ ↘ Spec (.of K))))).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₁ ↘ Spec (.of K))))) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₁ ↘ Spec (.of K))))))
    (hS₂ : IsDeligneMumford
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₂ ↘ Spec (.of K))))).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₂ ↘ Spec (.of K))))) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₂ ↘ Spec (.of K))))))
    (gStack : StackOver.Hom
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₁ ↘ Spec (.of K)))))
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₂ ↘ Spec (.of K))))))
    (hg_eq : gStack.left = HodgeAtoms.Stack.ofPresheafHom (yoneda.map g))
    (hg_proper : IsProperMorphismDMStacks hS₁ hS₂ gStack)
    (e₁ : rationalCycleGroupDMStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₁ ↘ Spec (.of K)))))
        hS₁.1 hS₁.2.1 hS₁.2.2 k ≃ₗ[ℚ]
      (ℚ ⊗[ℤ] cyclesOfDimension
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₁ ↘ Spec (.of K))))).X k))
    (he₁ : ∀ (W : {W : IntegralClosedSubstack
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₁ ↘ Spec (.of K))))) //
          W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
        (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) W.1.W.toStack),
        IsRepresentableWith (HoldsViaSome @Etale) t →
        IsRepresentableWith (HoldsViaSome @Surjective) t →
        ∃ (ξ : StackPoints
            (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₁ ↘ Spec (.of K))))).X)
          (α : cyclesOfDimension
            (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₁ ↘ Spec (.of K))))).X k),
          closure {ξ} = Set.range (StackPoints.ofScheme
            (t.vcomp (ClosedSubstack.inclusionOver _ W.1.W).left)) ∧
          (∀ η : StackPoints
              (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₁ ↘ Spec (.of K))))).X,
            closure {η} = closure {ξ} → η = ξ) ∧
          (α : Function.locallyFinsuppWithin (Set.univ : Set (StackPoints
              (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₁ ↘ Spec (.of K))))).X)) ℤ) =
            Function.locallyFinsuppWithin.single ξ 1 ∧
          e₁ (Finsupp.single W 1) = (1 : ℚ) ⊗ₜ[ℤ] α)
    (e₂ : rationalCycleGroupDMStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₂ ↘ Spec (.of K)))))
        hS₂.1 hS₂.2.1 hS₂.2.2 k ≃ₗ[ℚ]
      (ℚ ⊗[ℤ] cyclesOfDimension
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₂ ↘ Spec (.of K))))).X k))
    (he₂ : ∀ (W : {W : IntegralClosedSubstack
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₂ ↘ Spec (.of K))))) //
          W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
        (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) W.1.W.toStack),
        IsRepresentableWith (HoldsViaSome @Etale) t →
        IsRepresentableWith (HoldsViaSome @Surjective) t →
        ∃ (ξ : StackPoints
            (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₂ ↘ Spec (.of K))))).X)
          (α : cyclesOfDimension
            (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₂ ↘ Spec (.of K))))).X k),
          closure {ξ} = Set.range (StackPoints.ofScheme
            (t.vcomp (ClosedSubstack.inclusionOver _ W.1.W).left)) ∧
          (∀ η : StackPoints
              (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₂ ↘ Spec (.of K))))).X,
            closure {η} = closure {ξ} → η = ξ) ∧
          (α : Function.locallyFinsuppWithin (Set.univ : Set (StackPoints
              (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₂ ↘ Spec (.of K))))).X)) ℤ) =
            Function.locallyFinsuppWithin.single ξ 1 ∧
          e₂ (Finsupp.single W 1) = (1 : ℚ) ⊗ₜ[ℤ] α)
    (z : rationalCycleGroupDMStack
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₁ ↘ Spec (.of K)))))
      hS₁.1 hS₁.2.1 hS₁.2.2 k)
    (α : AlgebraicGeometry.AlgebraicCycle S₁ ℚ)
    (hzα : ∀ x : S₁,
      rationalCyclePointCoefficient
        (StackPoints.ofScheme
          (Pseudofunctor.StrongTrans.id (schemeStack S₁).toSchPseudofunctor) x)
        (e₁ z) = α x)
    (y : S₂) :
    rationalCyclePointCoefficient
      (StackPoints.ofScheme
        (Pseudofunctor.StrongTrans.id (schemeStack S₂).toSchPseudofunctor) y)
      (e₂ (cyclePushforward hS₁ hS₂ gStack hg_proper k z)) =
      AlgebraicGeometry.AlgebraicCycle.map g height height α y := by
  classical
  -- Reduced to generators via `Finsupp.linearCombination`:
  -- both sides are `ℚ`-linear in `z`; it suffices to check a single generator `[W]`.
  have h_single : ∀ (D : {W : IntegralClosedSubstack
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₁ ↘ Spec (.of K))))) //
          W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}),
      rationalCyclePointCoefficient
        (StackPoints.ofScheme
          (Pseudofunctor.StrongTrans.id (schemeStack S₂).toSchPseudofunctor) y)
        (e₂ (cyclePushforward hS₁ hS₂ gStack hg_proper k (Finsupp.single D 1))) =
      ∑ᶠ x ∈ g ⁻¹' {y},
        rationalCyclePointCoefficient
          (StackPoints.ofScheme
            (Pseudofunctor.StrongTrans.id (schemeStack S₁).toSchPseudofunctor) x)
          (e₁ (Finsupp.single D 1)) * (g.residueDegree x : ℚ) := by
    intro D
    exact schemeStack_cyclePushforward_single_height (K := K) k S₁ S₂ g hS₁ hS₂ gStack hg_eq hg_proper e₁ he₁ e₂ he₂ D y
  -- Use `AlgebraicCycle.map_height_apply` for the RHS.
  have h_map_apply : ∀ (β : AlgebraicGeometry.AlgebraicCycle S₁ ℚ),
      AlgebraicGeometry.AlgebraicCycle.map g height height β y =
        ∑ᶠ x ∈ g ⁻¹' {y}, β x * (g.residueDegree x : ℚ) := by
    intro β
    exact AlgebraicGeometry.AlgebraicCycle.map_height_apply K g β y
  -- Linear extension from the single-generator case.
  have h_linear : ∀ (z' : rationalCycleGroupDMStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₁ ↘ Spec (.of K)))))
        hS₁.1 hS₁.2.1 hS₁.2.2 k),
      rationalCyclePointCoefficient
        (StackPoints.ofScheme
          (Pseudofunctor.StrongTrans.id (schemeStack S₂).toSchPseudofunctor) y)
        (e₂ (cyclePushforward hS₁ hS₂ gStack hg_proper k z')) =
      ∑ᶠ x ∈ g ⁻¹' {y},
        rationalCyclePointCoefficient
          (StackPoints.ofScheme
            (Pseudofunctor.StrongTrans.id (schemeStack S₁).toSchPseudofunctor) x)
          (e₁ z') * (g.residueDegree x : ℚ) := by
    intro z'
    exact schemeStack_cyclePushforward_linear_height (K := K) k S₁ S₂ g hS₁ hS₂ gStack hg_eq hg_proper e₁ he₁ e₂ he₂ z' y
  have h_main : rationalCyclePointCoefficient
        (StackPoints.ofScheme
          (Pseudofunctor.StrongTrans.id (schemeStack S₂).toSchPseudofunctor) y)
        (e₂ (cyclePushforward hS₁ hS₂ gStack hg_proper k z)) =
      ∑ᶠ x ∈ g ⁻¹' {y},
        rationalCyclePointCoefficient
          (StackPoints.ofScheme
            (Pseudofunctor.StrongTrans.id (schemeStack S₁).toSchPseudofunctor) x)
          (e₁ z) * (g.residueDegree x : ℚ) :=
    h_linear z
  -- The function `x ↦ (e₁ z) coefficient` has finite support (it is α), so the finsum over the
  -- fibre equals `AlgebraicCycle.map g height height α y` by `map_height_apply`.
  rw [h_main, h_map_apply α]
  exact finsum_congr fun x => by rw [hzα x]

end HodgeAtoms.Stack
