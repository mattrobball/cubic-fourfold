module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.universalPrestableCurve_2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import StacksFrontier.CategoryTheory.TwoFibreProduct.CategoricalPullbackSquareDiagonal
import HodgeAtoms.Nodes.«def».stack_layer.product_over_scheme.maps
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso

public section

open CategoryTheory Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open Stacks.CategoryTheory.Limits.CategoricalPullback (squareComparison)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "fib[" f "," b "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f b)
local notation "cell[" e "," b "]" => Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e b)

/-- A common classifier over the upper scheme with a prescribed first family
and both Cartesian base squares. -/
theorem commonFamilyClassifier {G : SchPseudofunctor.{0}} {S₁ S₂ S₃ : Scheme.{0}} (g₁ : S₂ ⟶ S₁)
    (g₃ : S₂ ⟶ S₃) {B₁ B₂ B₃ M₁ M₃ P : StackInGroupoids.{0}}
    (b₁ : B₁.toSchPseudofunctor ⟶ G)
    (s₁ : StackInGroupoids.Hom B₁ (schemeStack S₁))
    (b₂ : B₂.toSchPseudofunctor ⟶ G)
    (s₂ : StackInGroupoids.Hom B₂ (schemeStack S₂))
    (hB₂ : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (fib[b₂,T].prod' fib[s₂,T]).IsEquivalence)
    (s₃ : StackInGroupoids.Hom B₃ (schemeStack S₃))
    (u : StackInGroupoids.Hom P (schemeStack S₂))
    (p₁ : StackInGroupoids.Hom M₁ B₁) (m₁ : StackInGroupoids.Hom P M₁)
    (ρ₁ : Cell(P, schemeStack S₁; m₁ ≫ p₁ ≫ s₁, u ≫ schemeStackMap g₁))
    (hM₁ : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (squareComparison fib[m₁,T] fib[u,T]
      fib[(p₁ ≫ s₁ : M₁.toSchPseudofunctor ⟶ (schemeStack S₁).toSchPseudofunctor),T]
      fib[schemeStackMap g₁,T] cell[ρ₁,T]).IsEquivalence)
    (p₃ : StackInGroupoids.Hom M₃ B₃) (m₃ : StackInGroupoids.Hom P M₃)
    (ρ₃ : Cell(P, schemeStack S₃; m₃ ≫ p₃ ≫ s₃, u ≫ schemeStackMap g₃))
    (hM₃ : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (squareComparison fib[m₃,T] fib[u,T]
      fib[(p₃ ≫ s₃ : M₃.toSchPseudofunctor ⟶ (schemeStack S₃).toSchPseudofunctor),T]
      fib[schemeStackMap g₃,T] cell[ρ₃,T]).IsEquivalence) :
    ∃ (p₂ : StackInGroupoids.Hom P B₂) (_v₁ : p₂ ≫ b₂ ≅ m₁ ≫ p₁ ≫ b₁)
      (ρ₁' : Cell(P, schemeStack S₁; m₁ ≫ p₁ ≫ s₁, (p₂ ≫ s₂) ≫ schemeStackMap g₁))
      (ρ₃' : Cell(P, schemeStack S₃; m₃ ≫ p₃ ≫ s₃, (p₂ ≫ s₂) ≫ schemeStackMap g₃)),
      Nonempty (Cell(P, schemeStack S₂; p₂ ≫ s₂, u)) ∧
      (∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (squareComparison fib[m₁,T] fib[(p₂ ≫ s₂ : P.toSchPseudofunctor ⟶ (schemeStack S₂).toSchPseudofunctor),T]
      fib[(p₁ ≫ s₁ : M₁.toSchPseudofunctor ⟶ (schemeStack S₁).toSchPseudofunctor),T]
      fib[schemeStackMap g₁,T] cell[ρ₁',T]).IsEquivalence) ∧
      (∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (squareComparison fib[m₃,T] fib[(p₂ ≫ s₂ : P.toSchPseudofunctor ⟶ (schemeStack S₂).toSchPseudofunctor),T]
      fib[(p₃ ≫ s₃ : M₃.toSchPseudofunctor ⟶ (schemeStack S₃).toSchPseudofunctor),T]
      fib[schemeStackMap g₃,T] cell[ρ₃',T]).IsEquivalence) := by
  -- The family of curves over `P`, as a map to the stack of curves over `S₂`.
  refine (exists_hom_of_product_over_scheme (K := P.toSchPseudofunctor)
    (X := B₂.toSchPseudofunctor) b₂ s₂ hB₂
    (m₁ ≫ p₁ ≫ b₁) u).elim fun p₂ hp =>
      hp.1.elim fun v => hp.2.elim fun σ => ?_
  -- The two squares stay Cartesian when `u` is replaced by `p₂ ≫ s₂`, which equals it.
  have sq₁ : ∀ f : StackInGroupoids.Hom P (schemeStack S₂), f = u →
      ∃ ρ : Cell(P, schemeStack S₁; m₁ ≫ p₁ ≫ s₁, f ≫ schemeStackMap g₁),
        ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (squareComparison fib[m₁,T] fib[f,T]
          fib[(p₁ ≫ s₁ : M₁.toSchPseudofunctor ⟶ (schemeStack S₁).toSchPseudofunctor),T]
          fib[schemeStackMap g₁,T] cell[ρ,T]).IsEquivalence := by
    rintro f rfl
    exact ⟨ρ₁, hM₁⟩
  have sq₃ : ∀ f : StackInGroupoids.Hom P (schemeStack S₂), f = u →
      ∃ ρ : Cell(P, schemeStack S₃; m₃ ≫ p₃ ≫ s₃, f ≫ schemeStackMap g₃),
        ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (squareComparison fib[m₃,T] fib[f,T]
          fib[(p₃ ≫ s₃ : M₃.toSchPseudofunctor ⟶ (schemeStack S₃).toSchPseudofunctor),T]
          fib[schemeStackMap g₃,T] cell[ρ,T]).IsEquivalence := by
    rintro f rfl
    exact ⟨ρ₃, hM₃⟩
  have hu : (p₂ ≫ s₂ : P.toSchPseudofunctor ⟶ (schemeStack S₂).toSchPseudofunctor) = u :=
    hom_schemeStack_eq_of_iso σ
  obtain ⟨ρ₁', hM₁'⟩ := sq₁ (p₂ ≫ s₂) hu
  obtain ⟨ρ₃', hM₃'⟩ := sq₃ (p₂ ≫ s₂) hu
  exact ⟨p₂, v, ρ₁', ρ₃', ⟨σ⟩, hM₁', hM₃'⟩

end HodgeAtoms
