module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.triangle_sum

/-!
# Isomorphic two-term complexes of free modules have the same rank difference
-/

public section

open CategoryTheory CategoryTheory.Limits Pretriangulated ZeroObject

namespace HodgeAtoms.Stack

/-- Two complexes of free modules in degrees `-1` and `0` which are isomorphic in the derived
category have the same difference of ranks. -/
theorem rank_sub_eq_of_derivedIso {R : Type 1} [CommRing R] [Nontrivial R]
    [HasDerivedCategory.{1} (ModuleCat.{1} R)]
    (F G : CochainComplex (ModuleCat.{1} R) ℤ) (r₁ r₀ s₁ s₀ : ℕ)
    (f₁ : Nonempty (F.X (-1) ≅ ModuleCat.of R (ULift.{1} (Fin r₁) → R)))
    (f₀ : Nonempty (F.X 0 ≅ ModuleCat.of R (ULift.{1} (Fin r₀) → R)))
    (fz : ∀ i, i ≠ -1 → i ≠ 0 → IsZero (F.X i))
    (g₁ : Nonempty (G.X (-1) ≅ ModuleCat.of R (ULift.{1} (Fin s₁) → R)))
    (g₀ : Nonempty (G.X 0 ≅ ModuleCat.of R (ULift.{1} (Fin s₀) → R)))
    (gz : ∀ i, i ≠ -1 → i ≠ 0 → IsZero (G.X i))
    (e : Nonempty (DerivedCategory.Q.obj F ≅ DerivedCategory.Q.obj G)) :
    (r₀ : ℤ) - r₁ = (s₀ : ℤ) - s₁ := by
  have hO : ∀ i, IsZero ((0 : CochainComplex (ModuleCat.{1} R) ℤ).X i) := fun i =>
    (HomologicalComplex.eval _ _ i).map_isZero (isZero_zero _)
  have hE : IsZero (ModuleCat.of R (ULift.{1} (Fin 0) → R)) := ModuleCat.isZero_of_subsingleton _
  have hQ : IsZero ((DerivedCategory.Q.obj (0 : CochainComplex (ModuleCat.{1} R) ℤ))⟦(1 : ℤ)⟧) :=
    (shiftFunctor _ (1 : ℤ)).map_isZero (DerivedCategory.Q.map_isZero (isZero_zero _))
  have key := rank_sub_eq_of_distTriang _ (contractible_distinguished (DerivedCategory.Q.obj F))
    F G 0 r₁ r₀ s₁ s₀ 0 0 f₁ f₀ fz g₁ g₀ gz ⟨(hO 0).iso hE⟩ ⟨(hO 1).iso hE⟩ (fun i _ _ => hO i)
    ⟨Iso.refl _⟩ e ⟨(isZero_zero _).iso hQ⟩
  simpa using key

end HodgeAtoms.Stack
