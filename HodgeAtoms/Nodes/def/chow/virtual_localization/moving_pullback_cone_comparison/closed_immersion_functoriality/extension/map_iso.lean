module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.CategoryTheory.EpiMono

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

set_option autoImplicit false

/-- If a functor carries `m` to an epimorphism, it carries an isomorphism followed by `m` to an
epimorphism. -/
theorem epi_map_iso_hom_comp {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {X Y Z : C}
    (θ : X ≅ Y) (m : Y ⟶ Z) (h : Epi (F.map m)) : Epi (F.map (θ.hom ≫ m)) := by
  rw [F.map_comp]
  exact epi_comp _ _

/-- If a functor carries `m` to an isomorphism, it carries an isomorphism followed by `m` to an
isomorphism. -/
theorem isIso_map_iso_hom_comp {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {X Y Z : C}
    (θ : X ≅ Y) (m : Y ⟶ Z) (h : IsIso (F.map m)) : IsIso (F.map (θ.hom ≫ m)) := by
  rw [F.map_comp]
  exact IsIso.comp_isIso

/-- A functor preserving zero morphisms, applied to each term, keeps a complex in degrees between
`-1` and `0`. -/
theorem isStrictly_bounds_mapHomologicalComplex {C D : Type*} [Category C] [Category D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (K : CochainComplex C ℤ) (hge : K.IsStrictlyGE (-1)) (hle : K.IsStrictlyLE 0) :
    CochainComplex.IsStrictlyGE ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) (-1) ∧
      CochainComplex.IsStrictlyLE ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) 0 :=
  ⟨(CochainComplex.isStrictlyGE_iff _ _).mpr fun i hi =>
      F.map_isZero ((CochainComplex.isStrictlyGE_iff K (-1)).mp hge i hi),
    (CochainComplex.isStrictlyLE_iff _ _).mpr fun i hi =>
      F.map_isZero ((CochainComplex.isStrictlyLE_iff K 0).mp hle i hi)⟩

end HodgeAtoms
