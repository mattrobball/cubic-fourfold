module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.CategoryTheory.Triangulated.Triangulated

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DerivedCategory DerivedCategory.HomologySequence

namespace HodgeAtoms

/-- Passing from the absolute obstruction arrow to the cone of a lift
of the evaluation differential preserves the two obstruction conditions.
The octahedron gives the relative arrow with the same error cone. -/
theorem bigJFixed_relative_arrow {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {A E L F R : DerivedCategory C} {u : A ⟶ E} {v : E ⟶ F} {w : F ⟶ A⟦1⟧}
    {p : A ⟶ L} {q : L ⟶ R} {r : R ⟶ A⟦1⟧}
    (upper : Triangle.mk u v w ∈ distTriang _)
    (lower : Triangle.mk p q r ∈ distTriang _)
    (φ : E ⟶ L) (lift : u ≫ φ = p)
    (h₀ : IsIso ((homologyFunctor C 0).map φ))
    (h₁ : Epi ((homologyFunctor C (-1)).map φ))
    (smooth : IsZero ((homologyFunctor C 1).obj A)) :
    ∃ ψ : F ⟶ R, v ≫ ψ = φ ≫ q ∧ ψ ≫ r = w ∧
      IsIso ((homologyFunctor C 0).map ψ) ∧ Epi ((homologyFunctor C (-1)).map ψ) := by
  obtain ⟨Z,g,h,tri⟩ := distinguished_cocone_triangle φ
  let O := Triangulated.someOctahedron lift upper tri lower
  have zero : IsZero ((homologyFunctor C (-1)).obj Z) :=
    (exact₃ _ tri (-1) 0).isZero_X₂
      ((epi_homologyMap_mor₁_iff _ tri (-1)).mp h₁)
      ((mono_homologyMap_mor₁_iff _ tri (-1) 0).mp (show Mono ((homologyFunctor C 0).map φ) by
        infer_instance))
  have eq : Epi ((homologyFunctor C 0).map q) :=
    (epi_homologyMap_mor₂_iff _ lower 0 1).mpr (smooth.eq_of_tgt _ _)
  have e : Epi ((homologyFunctor C 0).map O.m₁) := by
    have : Epi ((homologyFunctor C 0).map v ≫ (homologyFunctor C 0).map O.m₁) := by
      rw [← Functor.map_comp, O.comm₁, Functor.map_comp]
      infer_instance
    exact epi_of_epi ((homologyFunctor C 0).map v) _
  have m : Mono ((homologyFunctor C 0).map O.m₁) :=
    (mono_homologyMap_mor₁_iff _ O.mem (-1) 0).mpr (zero.eq_of_src _ _)
  exact ⟨O.m₁, O.comm₁, O.comm₂, isIso_of_mono_of_epi _,
    (epi_homologyMap_mor₁_iff _ O.mem (-1)).mpr (zero.eq_of_tgt _ _)⟩

end HodgeAtoms
