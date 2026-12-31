module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.alternating_rank

public section

open CategoryTheory CategoryTheory.Limits Pretriangulated

namespace HodgeAtoms.Stack

/-- Rank bookkeeping: in a distinguished triangle whose first two objects are complexes of free
modules of ranks `r₁, r₀` and `s₁, s₀` in degrees `-1, 0`, and whose third object is the shift of a
complex of free modules of ranks `t₀, t₁` in degrees `0, 1`, the rank differences satisfy
`r₀ - r₁ = (s₀ - s₁) + (t₀ - t₁)`. -/
theorem rank_sub_eq_of_distTriang {R : Type 1} [CommRing R] [Nontrivial R]
    [HasDerivedCategory.{1} (ModuleCat.{1} R)]
    (T : Triangle (DerivedCategory (ModuleCat.{1} R))) (hT : T ∈ distTriang _)
    (F G H : CochainComplex (ModuleCat.{1} R) ℤ) (r₁ r₀ s₁ s₀ t₀ t₁ : ℕ)
    (f₁ : Nonempty (F.X (-1) ≅ ModuleCat.of R (ULift.{1} (Fin r₁) → R)))
    (f₀ : Nonempty (F.X 0 ≅ ModuleCat.of R (ULift.{1} (Fin r₀) → R)))
    (fz : ∀ i, i ≠ -1 → i ≠ 0 → IsZero (F.X i))
    (g₁ : Nonempty (G.X (-1) ≅ ModuleCat.of R (ULift.{1} (Fin s₁) → R)))
    (g₀ : Nonempty (G.X 0 ≅ ModuleCat.of R (ULift.{1} (Fin s₀) → R)))
    (gz : ∀ i, i ≠ -1 → i ≠ 0 → IsZero (G.X i))
    (h₀ : Nonempty (H.X 0 ≅ ModuleCat.of R (ULift.{1} (Fin t₀) → R)))
    (h₁ : Nonempty (H.X 1 ≅ ModuleCat.of R (ULift.{1} (Fin t₁) → R)))
    (hz : ∀ i, i ≠ 0 → i ≠ 1 → IsZero (H.X i))
    (e₁ : Nonempty (T.obj₁ ≅ DerivedCategory.Q.obj F))
    (e₂ : Nonempty (T.obj₂ ≅ DerivedCategory.Q.obj G))
    (e₃ : Nonempty (T.obj₃ ≅ (DerivedCategory.Q.obj H)⟦(1 : ℤ)⟧)) :
    (r₀ : ℤ) - r₁ = ((s₀ : ℤ) - s₁) + ((t₀ : ℤ) - t₁) := by
  have hfree : ∀ (N : ModuleCat.{1} R) (r : ℕ),
      Nonempty (N ≅ ModuleCat.of R (ULift.{1} (Fin r) → R)) →
        (Module.Free R N ∧ Module.Finite R N) ∧ Module.finrank R N = r := by
    rintro N r ⟨e⟩
    have l := e.toLinearEquiv
    exact ⟨⟨Module.Free.of_equiv l.symm, Module.Finite.equiv l.symm⟩, by
      rw [l.finrank_eq]; simp⟩
  have hfz : ∀ (N : ModuleCat.{1} R), IsZero N → Module.Free R N ∧ Module.Finite R N := by
    intro N hN
    have := ModuleCat.subsingleton_of_isZero hN
    exact ⟨inferInstance, inferInstance⟩
  obtain ⟨e₁⟩ := e₁
  obtain ⟨e₂⟩ := e₂
  obtain ⟨e₃⟩ := e₃
  let H' := H⟦(1 : ℤ)⟧
  have hX : ∀ i, H'.X i = H.X (i + 1) := fun i => rfl
  have key := alternatingRank_eq_of_distTriang T hT F G H' ?_ ?_ ?_ {-1, 0} ?_ ?_ ?_ e₁ e₂
    (e₃ ≪≫ (DerivedCategory.Q.commShiftIso (1 : ℤ)).symm.app H)
  · have a1 := (hfree _ _ f₁).2
    have a0 := (hfree _ _ f₀).2
    have b1 := (hfree _ _ g₁).2
    have b0 := (hfree _ _ g₀).2
    have c1 : Module.finrank R (H'.X (-1)) = t₀ := (hfree _ _ h₀).2
    have c0 : Module.finrank R (H'.X 0) = t₁ := (hfree _ _ h₁).2
    rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide), Finset.sum_pair (by decide),
      a1, a0, b1, b0, c1, c0] at key
    simp at key
    omega
  · intro i
    by_cases h : i = -1
    · subst h; exact (hfree _ _ f₁).1
    by_cases h' : i = 0
    · subst h'; exact (hfree _ _ f₀).1
    exact hfz _ (fz i h h')
  · intro i
    by_cases h : i = -1
    · subst h; exact (hfree _ _ g₁).1
    by_cases h' : i = 0
    · subst h'; exact (hfree _ _ g₀).1
    exact hfz _ (gz i h h')
  · intro i
    by_cases h : i = -1
    · subst h; exact (hfree _ _ h₀).1
    by_cases h' : i = 0
    · subst h'; exact (hfree _ _ h₁).1
    exact hfz _ (hz (i + 1) (by omega) (by omega))
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    exact fz i hi.1 hi.2
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    exact gz i hi.1 hi.2
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    exact hz (i + 1) (by omega) (by omega)

end HodgeAtoms.Stack
