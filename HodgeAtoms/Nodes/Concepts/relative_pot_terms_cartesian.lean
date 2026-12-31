module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.HasRanks
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.dualModules

public section

open CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory

/-- Realize the two presenting bundles of a relatively perfect obstruction theory of
constant ranks as Cartesian finite locally free modules, of the same constant ranks,
after transporting scalars along the structure-sheaf comparison. -/
@[blueprint "HodgeAtoms.relativePotTermsCartesian"]
theorem relativePotTermsCartesian {Y B : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom Y B} {hY : IsDeligneMumford Y} {hB : IsAlgebraicStack B}
    (E : RelativePerfectObstructionTheory f hY hB) (r₁ r₀ : ℕ)
    (hRanks : E.HasRanks r₁ r₀) :
    ∃ (N₁ N₀ : StackFiniteLocallyFreeModule Y),
      (∀ (x : Y.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (N₁.pullback x).rank t = r₁) ∧
      (∀ (x : Y.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (N₀.pullback x).rank t = r₀) ∧
      Nonempty (stackFiniteLocallyFree_toEtale N₁ ≅
        ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y).inv).obj
          (E.resolution.X (-1)))) ∧
      Nonempty (stackFiniteLocallyFree_toEtale N₀ ≅
        ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y).inv).obj
          (E.resolution.X 0))) := by
  obtain ⟨N₁, hN₁, e₁⟩ :=
    stackFiniteLocallyFree_ofEtale_hasRank hY
      ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y).inv).obj
        (E.resolution.X (-1))) r₁ hRanks.1
  obtain ⟨N₀, hN₀, e₀⟩ :=
    stackFiniteLocallyFree_ofEtale_hasRank hY
      ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y).inv).obj
        (E.resolution.X 0)) r₀ hRanks.2
  exact ⟨N₁, N₀, hN₁, hN₀, e₁, e₀⟩

end HodgeAtoms
