module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public section

open CategoryTheory Pretriangulated CochainComplex DerivedCategory
namespace HodgeAtoms

/-- At the closed chart the shifted source is in degrees at most minus two.
Thus agreement on the right inclusion suffices to identify the projection. -/
theorem coneSpecialization_closedProjection {B : Type*} [Category* B] [Abelian B]
    [HasDerivedCategory B] {X Y I J C : CochainComplex B ℤ}
    (d : X ⟶ Y) [(Q.obj X).IsLE (-1)] [(Q.obj C).IsGE (-1)]
    (i : I ⟶ J) (q : J ⟶ C) (w : i ≫ q = 0)
    (b : Q.obj Y ⟶ Q.obj J) (c : Q.obj (mappingCone d) ⟶ Q.obj (mappingCone i))
    (p : Q.obj (mappingCone d) ⟶ Q.obj C)
    (hc : Q.map (mappingCone.inr d) ≫ c = b ≫ Q.map (mappingCone.inr i))
    (hp : Q.map (mappingCone.inr d) ≫ p = b ≫ Q.map q) :
    c ≫ Q.map (mappingCone.descShortComplex (ShortComplex.mk i q w)) = p ∧
      (Epi ((homologyFunctor B (-1)).map (b ≫ Q.map q)) →
        Epi ((homologyFunctor B (-1)).map p)) := by
  constructor
  · let u := mappingCone.descShortComplex (ShortComplex.mk i q w)
    have hu : mappingCone.inr i ≫ u = q := mappingCone.inr_descShortComplex (ShortComplex.mk i q w)
    have hz : Q.map (mappingCone.inr d) ≫ (c ≫ Q.map u - p) = 0 := by
      rw [Preadditive.comp_sub, ← Category.assoc, hc, Category.assoc, ← Q.map_comp, hu, hp, sub_self]
    obtain ⟨t, ht⟩ := Triangle.yoneda_exact₃ _ (DerivedCategory.mappingCone_triangle_distinguished d)
      (c ≫ Q.map u - p) hz
    have h := DerivedCategory.TStructure.t.isLE_shift (Q.obj X) (-1) 1 (-2)
    have ht0 := DerivedCategory.TStructure.t.zero_of_isLE_of_isGE t (-2) (-1) (by decide) h
      (inferInstanceAs ((Q.obj C).IsGE (-1)))
    exact sub_eq_zero.mp (ht.trans (by rw [ht0, Limits.comp_zero]))
  · intro h
    rw [← hp, Functor.map_comp] at h
    exact epi_of_epi ((homologyFunctor B (-1)).map (Q.map (mappingCone.inr d))) _

end HodgeAtoms
