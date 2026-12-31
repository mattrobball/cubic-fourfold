module

public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.HasRanks
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.Pullback
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
import HodgeAtoms.Nodes.Concepts.relative_obstruction_etale_restriction
import HodgeAtoms.Nodes.Concepts.relative_obstruction_pullback_resolution

/-!
# The restriction of an obstruction theory along an étale map
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- A relative perfect obstruction theory restricts along a representable étale map, over the same
base and with the same ranks. -/
theorem exists_etaleRestriction {Y C Z : StackInGroupoids.{u}} {f : StackInGroupoids.Hom Y C}
    {hY : IsDeligneMumford Y} (hZ : IsDeligneMumford Z) {hC : IsAlgebraicStack C}
    (F : RelativePerfectObstructionTheory f hY hC)
    (j : StackInGroupoids.Hom Z Y) (hj : IsRepresentableWith (HoldsViaSome @Etale) j) :
    ∃ G : RelativePerfectObstructionTheory (j.vcomp f) hZ hC,
      Nonempty (F.Pullback G j (𝟙 C.toSchPseudofunctor : StackInGroupoids.Hom C C)
        (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (j.vcomp f)).symm) ∧
      ∀ s₁ s₀ : ℕ, F.HasRanks s₁ s₀ → G.HasRanks s₁ s₀ := by
  obtain ⟨R, hRge, hRle, hRf1, hRf0, m, hRranks⟩ := F.exists_pulledBackResolution (hX' := hZ) j
  obtain ⟨G, -, hGranks, b, -⟩ :=
    F.exists_etaleRestrictionResolution (hM := hZ) j hj R hRge hRle hRf1 hRf0 m
  exact ⟨G, ⟨b⟩, fun s₁ s₀ hF => (hGranks s₁ s₀).mp (hRranks s₁ s₀ hF)⟩

end HodgeAtoms
