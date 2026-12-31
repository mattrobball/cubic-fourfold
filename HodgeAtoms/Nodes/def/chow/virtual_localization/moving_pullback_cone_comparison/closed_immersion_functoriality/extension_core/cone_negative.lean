module
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public section
open CategoryTheory CategoryTheory.Limits CochainComplex DerivedCategory
namespace HodgeAtoms.Stack

/-- Test epimorphy of the cone projection on ordinary homology after changing
the sign convention for both cones. -/
theorem coneSpecialization_coneEpiOfNegative {B : Type*} [Category* B] [Abelian B]
    [HasDerivedCategory B] {X Y K Z : CochainComplex B ℤ}
    (d : X ⟶ Y) (v : K ⟶ Z) (x : X ⟶ K) (y : Y ⟶ Z) (sq : d ≫ y = x ≫ v)
    (hk : IsZero (Q.obj K)) (p : Q.obj (mappingCone d) ⟶ Q.obj Z)
    (hp : p ≫ Q.map (mappingCone.inr v) = Q.map (mappingCone.map d v x y sq))
    (he : Epi (HomologicalComplex.homologyMap
      (mappingCone.map (-d) (-v) x y (by simp [sq])) (-1))) :
    Epi ((homologyFunctor B (-1)).map p) := by
  let m := mappingCone.map (-d) (-v) x y (by simp [sq])
  let l := mappingCone.map (-d) d (𝟙 _) (-𝟙 _) (by simp)
  let r := mappingCone.map (-v) v (𝟙 _) (-𝟙 _) (by simp)
  have ir : IsIso r := by
    refine ⟨mappingCone.map v (-v) (𝟙 _) (-𝟙 _) (by simp), ?_, ?_⟩ <;>
      simp [r, ← mappingCone.map_comp, mappingCone.map_id]
  have h : l ≫ mappingCone.map d v x y sq = m ≫ r := by
    simp [m,l,r, ← mappingCone.map_comp]
  have ii : IsIso (Q.map (mappingCone.inr v)) :=
    (Pretriangulated.Triangle.isZero₁_iff_isIso₂ _
      (DerivedCategory.mappingCone_triangle_distinguished v)).mp hk
  let H := homologyFunctor B (-1)
  have em : Epi (H.map (Q.map m)) := by
    have e : Epi ((homologyFunctor B (-1)).map (Q.map m) ≫
        (homologyFunctorFactors B (-1)).hom.app _) := by
      rw [homologyFunctorFactors_hom_naturality]
      have : Epi (HomologicalComplex.homologyMap m (-1)) := he
      infer_instance
    exact (epi_comp_iff_of_isIso _ _).mp e
  have e : Epi (H.map (Q.map l) ≫ H.map p ≫ H.map (Q.map (mappingCone.inr v))) := by
    rw [← H.map_comp, hp, ← H.map_comp, ← Q.map_comp, h, Q.map_comp, H.map_comp]
    infer_instance
  have e' := epi_of_epi (H.map (Q.map l)) (H.map p ≫ H.map (Q.map (mappingCone.inr v)))
  exact (epi_comp_iff_of_isIso _ _).mp e'

end HodgeAtoms.Stack
