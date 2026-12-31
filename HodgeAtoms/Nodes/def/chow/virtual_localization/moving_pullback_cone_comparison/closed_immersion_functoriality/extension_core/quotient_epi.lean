module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four

public section

open CategoryTheory CategoryTheory.Pretriangulated

namespace HodgeAtoms

/-- Complete a comparison of two arrows to a morphism of distinguished triangles.
The cohomology conditions on the comparison force surjectivity on the third terms. -/
theorem coneSpecialization_quotientEpi {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory B]
    {S T : Triangle (DerivedCategory B)} (hS : S ∈ distTriang (DerivedCategory B))
    (hT : T ∈ distTriang (DerivedCategory B))
    (a : S.obj₁ ⟶ T.obj₁) (b : S.obj₂ ⟶ T.obj₂) (comm : S.mor₁ ≫ b = a ≫ T.mor₁)
    (i j : ℤ) (hij : i + 1 = j)
    (hb : Epi ((DerivedCategory.homologyFunctor B i).map b))
    (ha : Epi ((DerivedCategory.homologyFunctor B j).map a))
    (hm : Mono ((DerivedCategory.homologyFunctor B j).map b)) :
    ∃ φ : S ⟶ T, φ.hom₁ = a ∧ φ.hom₂ = b ∧
      Epi ((DerivedCategory.homologyFunctor B i).map φ.hom₃) := by
  obtain ⟨c, hc, hc'⟩ := complete_distinguished_triangle_morphism S T hS hT a b comm
  let φ : S ⟶ T := ⟨a, b, c, comm, hc, hc'⟩
  refine ⟨φ, rfl, rfl, ?_⟩
  let row (U : Triangle (DerivedCategory B)) : ComposableArrows B 3 :=
    ComposableArrows.mk₃ ((DerivedCategory.homologyFunctor B i).map U.mor₂)
      (DerivedCategory.HomologySequence.δ U i j hij)
      ((DerivedCategory.homologyFunctor B j).map U.mor₁)
  have ex {U : Triangle (DerivedCategory B)} (hU : U ∈ distTriang (DerivedCategory B)) :
      (row U).Exact :=
    ComposableArrows.exact_of_δ₀
      (DerivedCategory.HomologySequence.exact₃ _ hU i j hij).exact_toComposableArrows
      (DerivedCategory.HomologySequence.exact₁ _ hU i j hij).exact_toComposableArrows
  have sq₁ : (DerivedCategory.homologyFunctor B i).map S.mor₂ ≫
      (DerivedCategory.homologyFunctor B i).map c =
      (DerivedCategory.homologyFunctor B i).map b ≫ (DerivedCategory.homologyFunctor B i).map T.mor₂ := by
    rw [← Functor.map_comp, ← Functor.map_comp, hc]
  have sq₃ : (DerivedCategory.homologyFunctor B j).map S.mor₁ ≫
      (DerivedCategory.homologyFunctor B j).map b =
      (DerivedCategory.homologyFunctor B j).map a ≫ (DerivedCategory.homologyFunctor B j).map T.mor₁ := by
    rw [← Functor.map_comp, ← Functor.map_comp, comm]
  let ladder : row S ⟶ row T :=
    ComposableArrows.homMk₃ ((DerivedCategory.homologyFunctor B i).map b)
      ((DerivedCategory.homologyFunctor B i).map c)
      ((DerivedCategory.homologyFunctor B j).map a)
      ((DerivedCategory.homologyFunctor B j).map b)
      sq₁
      ((DerivedCategory.homologyFunctor B 0).homologySequenceδ_naturality φ i j hij).symm
      sq₃
  exact Abelian.epi_of_epi_of_epi_of_mono ladder (ex hS) (ex hT) hb ha hm

end HodgeAtoms
