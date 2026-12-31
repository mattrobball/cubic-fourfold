module
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DerivedCategory DerivedCategory.HomologySequence
namespace HodgeAtoms.Stack

/-- A right t-exact triangulated functor preserves the comparison in
nonnegative degrees for a map of connective complexes that is an
isomorphism in degree zero and onto in degree minus one. -/
theorem bigJFixed_source_bound {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D]
    (F : DerivedCategory C ⥤ DerivedCategory D) [F.CommShift ℤ] [F.IsTriangulated]
    (hF : ∀ n : ℤ, ∀ V : DerivedCategory C, V.IsLE n → (F.obj V).IsLE n)
    {X Y : DerivedCategory C} (a : X ⟶ Y) (hx : X.IsLE 0) (hy : Y.IsLE 0)
    (h₀ : IsIso ((homologyFunctor C 0).map a)) (he : Epi ((homologyFunctor C (-1)).map a))
    (i : ℤ) (hi : 0 ≤ i) : IsIso ((homologyFunctor D i).map (F.map a)) := by
  have hs (n : ℤ) (hn : 0 ≤ n) : IsIso ((homologyFunctor C n).map a) := by
    rcases hn.eq_or_lt with rfl | hn
    · exact h₀
    exact ⟨0, (isZero_of_isLE X 0 n hn).eq_of_src _ _, (isZero_of_isLE Y 0 n hn).eq_of_src _ _⟩
  obtain ⟨Z, b, c, ht⟩ := distinguished_cocone_triangle a
  let T := Triangle.mk a b c
  have hz : Z.IsLE (-2) := by
    rw [isLE_iff]
    intro j hj
    have ep : Epi ((homologyFunctor C j).map a) := by
      by_cases h : j = -1
      · subst j; exact he
      have := hs j (by omega)
      infer_instance
    have := hs (j+1) (by omega)
    exact (exact₃ T ht j (j+1)).isZero_X₂ ((epi_homologyMap_mor₁_iff T ht j).mp ep)
      ((mono_homologyMap_mor₁_iff T ht j (j+1)).mp
        (show Mono ((homologyFunctor C (j+1)).map a) by infer_instance))
  have := hF (-2) Z hz
  have hu := F.map_distinguished T ht
  let U := F.mapTriangle.obj T
  have ep := (epi_homologyMap_mor₁_iff U hu i).mpr
    ((isZero_of_isLE (F.obj Z) (-2) i (by omega)).eq_of_tgt _ _)
  have mi := (mono_homologyMap_mor₁_iff U hu (i-1) i (by omega)).mpr
    ((isZero_of_isLE (F.obj Z) (-2) (i-1) (by omega)).eq_of_src _ _)
  exact @isIso_of_mono_of_epi _ _ _ _ _ _ mi ep

end HodgeAtoms.Stack
