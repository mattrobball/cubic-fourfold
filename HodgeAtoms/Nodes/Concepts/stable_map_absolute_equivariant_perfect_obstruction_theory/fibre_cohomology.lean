module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

public section

open CategoryTheory Limits Pretriangulated DerivedCategory.HomologySequence

namespace HodgeAtoms

/-- The two projections of a two-degree fibre are jointly monic on cohomology
if the first arrow covers degree minus one and the cone of the second arrow
has zero cohomology in degree minus two. -/
theorem stableMapFibreCohomology {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
    {K E L B Z : DerivedCategory A} (i : K ⟶ E) (u : K ⟶ L) (φ : E ⟶ B) (r : L ⟶ B)
    (δ : B ⟶ K⟦(1 : ℤ)⟧)
    (ht : Triangle.mk (biprod.lift i u) (biprod.desc φ (-r)) δ ∈ distTriang _)
    (s : Z ⟶ L) (t : B ⟶ Z⟦(1 : ℤ)⟧)
    (hr : Triangle.mk s r t ∈ distTriang _)
    (hz : IsZero ((DerivedCategory.homologyFunctor A (-1)).obj Z))
    (hφ : Epi ((DerivedCategory.homologyFunctor A (-1)).map φ))
    (hk : ∀ n : ℤ, n ≠ -1 → n ≠ 0 → IsZero ((DerivedCategory.homologyFunctor A n).obj K)) :
    ∀ n, Mono ((DerivedCategory.homologyFunctor A n).map (biprod.lift i u)) := by
  intro n
  by_cases hn : n = -1
  · subst n
    have he : Epi ((DerivedCategory.homologyFunctor A (-2)).map r) :=
      (epi_homologyMap_mor₂_iff _ hr (-2) (-1)).2 (hz.eq_of_tgt _ _)
    refine (mono_homologyMap_mor₁_iff _ ht (-2) (-1)).2
      ((epi_homologyMap_mor₂_iff _ ht (-2) (-1)).1 ?_)
    change Epi ((DerivedCategory.homologyFunctor A (-2)).map (biprod.desc φ (-r)))
    refine @epi_of_epi _ _ _ _ _ ((DerivedCategory.homologyFunctor A (-2)).map
      (biprod.inr : L ⟶ E ⊞ L)) _ ?_
    rw [← Functor.map_comp, biprod.inr_desc, Functor.map_neg]
    infer_instance
  by_cases h0 : n = 0
  · subst n
    refine (mono_homologyMap_mor₁_iff _ ht (-1) 0).2
      ((epi_homologyMap_mor₂_iff _ ht (-1) 0).1 ?_)
    change Epi ((DerivedCategory.homologyFunctor A (-1)).map (biprod.desc φ (-r)))
    refine @epi_of_epi _ _ _ _ _ ((DerivedCategory.homologyFunctor A (-1)).map
      (biprod.inl : E ⟶ E ⊞ L)) _ ?_
    rw [← Functor.map_comp, biprod.inl_desc]
    exact hφ
  exact (hk n hn h0).mono _

end HodgeAtoms
