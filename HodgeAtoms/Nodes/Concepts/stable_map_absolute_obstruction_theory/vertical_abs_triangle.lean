module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.smooth_split

public section

open CategoryTheory Limits Pretriangulated TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
local notation "H[" n "]" => DerivedCategory.homologyFunctor _ (n : ℤ)

/-- Absolute obstruction comparison with different curve stacks.
Apply verticalCotangentChangeSquare to supply the base square. -/
theorem verticalAbsoluteObstructionTriangle
    {B₁ B₂ X C₁ C₂ : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X)
    (hC₁ : IsAlgebraicStack C₁) (hC₂ : IsAlgebraicStack C₂)
    (hB₁ : IsAlgebraicStack B₁) (hB₂ : IsAlgebraicStack B₂)
    (g₁ : StackInGroupoids.Hom X C₁) (g₂ : StackInGroupoids.Hom X C₂)
    (h₁ : StackInGroupoids.Hom C₁ B₁) (h₂ : StackInGroupoids.Hom C₂ B₂)
    (f₁ : StackInGroupoids.Hom X B₁) (f₂ : StackInGroupoids.Hom X B₂)
    (hf₁ : f₁ = g₁.vcomp h₁) (hf₂ : f₂ = g₂.vcomp h₂)
    (R₁ : RelativePerfectObstructionTheory g₁ hX hC₁)
    (R₂ : RelativePerfectObstructionTheory g₂ hX hC₂)
    (F₁ : RelativeDmCotangentPresentation f₁)
    (F₂ : RelativeDmCotangentPresentation f₂)
    (T₁ : StackCotangentTransitivityForComposite g₁ h₁ hX hC₁ hB₁ R₁.presentation (hf₁ ▸ F₁))
    (T₂ : StackCotangentTransitivityForComposite g₂ h₂ hX hC₂ hB₂ R₂.presentation (hf₂ ▸ F₂))
    (A : StableMapAbsoluteObstructionTheory g₁ h₁ f₁ hf₁ hX hC₁ hB₁ R₁ F₁ T₁)
    (B : StableMapAbsoluteObstructionTheory g₂ h₂ f₂ hf₂ hX hC₂ hB₂ R₂ F₂ T₂)
    (u : DerivedCategory.Q.obj R₁.resolution ⟶ DerivedCategory.Q.obj R₂.resolution)
    (hu : IsIso ((H[-1]).map u))
    (hQ : IsZero ((H[-2]).obj (T₁.pullback⟦(1 : ℤ)⟧)))
    (hP : IsZero ((H[-2]).obj (T₂.pullback⟦(1 : ℤ)⟧)))
    (hA : ∀ n : ℤ, n ≠ 0 → n ≠ -1 → IsZero ((H[n]).obj A.homotopyFiber.fiber))
    (hB : ∀ n : ℤ, n ≠ 0 → n ≠ -1 → IsZero ((H[n]).obj B.homotopyFiber.fiber)) :
    let L := (hf₁ ▸ F₁ : RelativeDmCotangentPresentation (g₁.vcomp h₁)).cotangentObject hX hB₁
    let M := (hf₂ ▸ F₂ : RelativeDmCotangentPresentation (g₂.vcomp h₂)).cotangentObject hX hB₂
    ∀ (v : R₁.presentation.cotangentObject hX hC₁ ⟶ R₂.presentation.cotangentObject hX hC₂)
      (c : L ⟶ M),
    c ≫ relativeDmCotangentChangeBaseMap h₂ _ T₂.chartComparison hX hC₂ hB₂ =
      relativeDmCotangentChangeBaseMap h₁ _ T₁.chartComparison hX hC₁ hB₁ ≫ v →
    u ≫ R₂.morphism = R₁.morphism ≫ v →
    Epi ((H[-1]).map c) → Mono ((H[-1]).map v) →
    ∀ (K : DerivedCategory (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing X.toSchPseudofunctor))))
      (k : M ⟶ K⟦(1 : ℤ)⟧)
      (m : K⟦(1 : ℤ)⟧ ⟶ (L)⟦(1 : ℤ)⟧),
      Triangle.mk c k m ∈ distTriang _ →
      (∀ n : ℤ, n ≠ -1 → IsZero ((H[n]).obj (K⟦(1 : ℤ)⟧))) →
      ∃ (q : A.homotopyFiber.fiber ⟶ B.homotopyFiber.fiber)
        (y : K⟦(1 : ℤ)⟧ ⟶ A.homotopyFiber.fiber⟦(1 : ℤ)⟧),
        Triangle.mk q (B.morphism ≫ k) y ∈ distTriang _ ∧
        A.morphism ≫ c = q ≫ B.morphism ∧
        y ≫ (shiftFunctor _ (1 : ℤ)).map A.morphism = m ∧
        q ≫ B.homotopyFiber.inclusion = A.homotopyFiber.inclusion ≫ u := by
  intro L M v c bc rel hc hv K k m cot hK
  let a := relativeDmCotangentChangeBaseMap h₁ _ T₁.chartComparison hX hC₁ hB₁
  have zero : a ≫ T₁.transitivity = 0 := by
    have h := comp_distTriang_mor_zero₃₁ _ T₁.distinguished
    change T₁.boundary ≫ T₁.transitivity⟦(1 : ℤ)⟧' = 0 at h
    rw [T₁.boundary_eq, Preadditive.neg_comp, ← Functor.map_comp, neg_eq_zero] at h
    exact (shiftFunctor _ (1 : ℤ)).map_injective (h.trans (Functor.map_zero _ _ _).symm)
  have curve := T₂.distinguished
  rw [T₂.boundary_eq] at curve
  exact verticalObstructionSquare A.homotopyFiber.distinguished B.homotopyFiber.distinguished
    curve cot zero rel bc A.comm_changeBase B.comm_changeBase B.comm_out
    A.isoH0 B.isoH0 B.epiHMinus1 hu hc hv hQ hP hK hA hB

end HodgeAtoms.Stack
