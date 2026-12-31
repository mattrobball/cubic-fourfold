module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four

public section

open CategoryTheory CategoryTheory.Pretriangulated

namespace HodgeAtoms

open CochainComplex DerivedCategory
open CategoryTheory.Category
/-- The cone map induced by the specified square homotopy is epic in
degree minus one under the obstruction-theory cohomology hypotheses. -/
theorem coneSpecialization_coneEpi {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory B]
    {K L X Y : CochainComplex B ℤ} {f : K ⟶ L} {d : X ⟶ Y} {a : K ⟶ X} {b : L ⟶ Y}
    (H : Homotopy (f ≫ b) (a ≫ d))
    (hb : Epi ((homologyFunctor B (-1)).map (Q.map b)))
    (ha : Epi ((homologyFunctor B 0).map (Q.map a)))
    (hm : Mono ((homologyFunctor B 0).map (Q.map b))) :
    Epi ((homologyFunctor B (-1)).map (Q.map (mappingCone.mapOfHomotopy H))) := by
  have hS := mappingCone_triangle_distinguished f
  have hT := mappingCone_triangle_distinguished d
  let S := Q.mapTriangle.obj (mappingCone.triangle f)
  let T := Q.mapTriangle.obj (mappingCone.triangle d)
  let c := Q.map (mappingCone.mapOfHomotopy H)
  have comm : S.mor₁ ≫ Q.map b = Q.map a ≫ T.mor₁ := by
    change Q.map f ≫ Q.map b = Q.map a ≫ Q.map d
    rw [← Functor.map_comp,← Functor.map_comp,Q_map_eq_of_homotopy B H]
  have hc : S.mor₂ ≫ c = Q.map b ≫ T.mor₂ := by
    change Q.map (mappingCone.inr f) ≫ Q.map _ = Q.map b ≫ Q.map (mappingCone.inr d)
    rw [← Functor.map_comp,← Functor.map_comp,mappingCone.triangleMapOfHomotopy_comm₂]
  let φ : S ⟶ T := ⟨Q.map a,Q.map b,c,comm,hc,by
    dsimp [S,T,c]
    rw [← Functor.map_comp_assoc,mappingCone.triangleMapOfHomotopy_comm₃,
      Functor.map_comp,assoc,assoc,Q.commShiftIso_hom_naturality]
    rfl⟩
  let i : ℤ := -1
  let j : ℤ := 0
  have hij : i + 1 = j := rfl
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
      (DerivedCategory.homologyFunctor B i).map (Q.map b) ≫ (DerivedCategory.homologyFunctor B i).map T.mor₂ := by
    rw [← Functor.map_comp, ← Functor.map_comp, hc]
  have sq₃ : (DerivedCategory.homologyFunctor B j).map S.mor₁ ≫
      (DerivedCategory.homologyFunctor B j).map (Q.map b) =
      (DerivedCategory.homologyFunctor B j).map (Q.map a) ≫ (DerivedCategory.homologyFunctor B j).map T.mor₁ := by
    rw [← Functor.map_comp, ← Functor.map_comp, comm]
  let ladder : row S ⟶ row T :=
    ComposableArrows.homMk₃ ((DerivedCategory.homologyFunctor B i).map (Q.map b))
      ((DerivedCategory.homologyFunctor B i).map c)
      ((DerivedCategory.homologyFunctor B j).map (Q.map a))
      ((DerivedCategory.homologyFunctor B j).map (Q.map b))
      sq₁
      ((DerivedCategory.homologyFunctor B 0).homologySequenceδ_naturality φ i j hij).symm
      sq₃
  exact Abelian.epi_of_epi_of_epi_of_mono ladder (ex hS) (ex hT) hb ha hm

end HodgeAtoms
