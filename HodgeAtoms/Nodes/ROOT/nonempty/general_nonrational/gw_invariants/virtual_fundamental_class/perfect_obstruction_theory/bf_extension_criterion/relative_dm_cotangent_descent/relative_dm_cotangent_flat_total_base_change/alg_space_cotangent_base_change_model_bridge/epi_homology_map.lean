module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits HomologicalComplex

/-- Isomorphic maps of complexes: if one is an epimorphism on homology in a degree, so is the
other. -/
theorem epi_homologyMap_of_arrowIso {C ι : Type*} [Category* C] [Abelian C] {c : ComplexShape ι}
    {K L K' L' : HomologicalComplex C c} {f : K ⟶ L} {f' : K' ⟶ L'}
    (e : Arrow.mk f ≅ Arrow.mk f') (i : ι) (h : Epi (homologyMap f i)) :
    Epi (homologyMap f' i) := by
  let l : K' ≅ K := Arrow.leftFunc.mapIso e.symm
  let r : L ≅ L' := Arrow.rightFunc.mapIso e
  have h1 : l.inv ≫ f' = f ≫ r.hom := e.hom.w
  have hf' : f' = l.hom ≫ f ≫ r.hom := by rw [← h1, Iso.hom_inv_id_assoc]
  have h3 : IsIso (homologyMap l.hom i) :=
    inferInstanceAs (IsIso ((homologyFunctor C c i).map l.hom))
  have h4 : IsIso (homologyMap r.hom i) :=
    inferInstanceAs (IsIso ((homologyFunctor C c i).map r.hom))
  rw [hf', homologyMap_comp, homologyMap_comp]
  exact epi_comp' inferInstance (epi_comp' h inferInstance)

/-- An exact functor keeps a map of complexes an epimorphism on homology in a degree. -/
theorem epi_homologyMap_map {C D ι : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
    {c : ComplexShape ι} (F : C ⥤ D) [F.Additive] [F.PreservesHomology]
    [F.PreservesEpimorphisms] {K L : HomologicalComplex C c} (f : K ⟶ L) (i : ι)
    (h : Epi (homologyMap f i)) :
    Epi (homologyMap ((F.mapHomologicalComplex c).map f) i) := by
  let ψ := (shortComplexFunctor C c i).map f
  have hn := ShortComplex.mapHomologyIso_hom_naturality ψ F
  have hF : Epi (F.map (ShortComplex.homologyMap ψ)) := by
    have : Epi (ShortComplex.homologyMap ψ) := h
    infer_instance
  have he : ShortComplex.homologyMap (F.mapShortComplex.map ψ) =
      (ShortComplex.mapHomologyIso _ F).hom ≫ F.map (ShortComplex.homologyMap ψ) ≫
        (ShortComplex.mapHomologyIso _ F).inv := by
    rw [← Category.assoc, ← hn, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  change Epi (ShortComplex.homologyMap (F.mapShortComplex.map ψ))
  rw [he]
  exact epi_comp' inferInstance (epi_comp' hF inferInstance)

/-- An exact functor carries the homology map of a map of complexes to an epimorphism if the image
of the map of complexes is an epimorphism on homology. -/
theorem epi_map_homologyMap {C D ι : Type*} [Category* C] [Abelian C] [Category* D]
    [Abelian D] {c : ComplexShape ι} (F : C ⥤ D) [F.Additive] [F.PreservesHomology]
    {K L : HomologicalComplex C c} (f : K ⟶ L) (i : ι)
    (h : Epi (homologyMap ((F.mapHomologicalComplex c).map f) i)) :
    Epi (F.map (homologyMap f i)) := by
  let ψ := (shortComplexFunctor C c i).map f
  have hn := ShortComplex.mapHomologyIso_hom_naturality ψ F
  have h' : Epi (ShortComplex.homologyMap (F.mapShortComplex.map ψ)) := h
  have he : F.map (ShortComplex.homologyMap ψ) = (ShortComplex.mapHomologyIso _ F).inv ≫
      ShortComplex.homologyMap (F.mapShortComplex.map ψ) ≫
        (ShortComplex.mapHomologyIso _ F).hom := by
    rw [hn, Iso.inv_hom_id_assoc]
  change Epi (F.map (ShortComplex.homologyMap ψ))
  rw [he]
  exact epi_comp' inferInstance (epi_comp' h' inferInstance)

/-- An exact functor that reflects epimorphisms detects epimorphisms on homology. -/
theorem epi_homologyMap_of_map {C D ι : Type*} [Category* C] [Abelian C] [Category* D]
    [Abelian D] {c : ComplexShape ι} (F : C ⥤ D) [F.Additive] [F.PreservesHomology]
    [F.ReflectsEpimorphisms] {K L : HomologicalComplex C c} (f : K ⟶ L) (i : ι)
    (h : Epi (homologyMap ((F.mapHomologicalComplex c).map f) i)) :
    Epi (homologyMap f i) :=
  F.epi_of_epi_map (epi_map_homologyMap F f i h)

/-- In the derived category, the image of a map of complexes is an epimorphism on homology in a
degree exactly if the map of complexes is. -/
theorem epi_homologyFunctor_map_Q_iff {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] {K L : CochainComplex C ℤ} (f : K ⟶ L) (i : ℤ) :
    Epi ((DerivedCategory.homologyFunctor C i).map (DerivedCategory.Q.map f)) ↔
      Epi (homologyMap f i) := by
  have hn := (DerivedCategory.homologyFunctorFactors C i).hom.naturality f
  constructor
  · intro h
    have he : (homologyFunctor C (ComplexShape.up ℤ) i).map f =
        (DerivedCategory.homologyFunctorFactors C i).inv.app K ≫
          (DerivedCategory.homologyFunctor C i).map (DerivedCategory.Q.map f) ≫
            (DerivedCategory.homologyFunctorFactors C i).hom.app L := by
      rw [← Functor.comp_map, hn, Iso.inv_hom_id_app_assoc]
    change Epi ((homologyFunctor C (ComplexShape.up ℤ) i).map f)
    rw [he]
    exact epi_comp' inferInstance (epi_comp' h inferInstance)
  · intro h
    have h' : Epi ((homologyFunctor C (ComplexShape.up ℤ) i).map f) := h
    have he : (DerivedCategory.homologyFunctor C i).map (DerivedCategory.Q.map f) =
        (DerivedCategory.homologyFunctorFactors C i).hom.app K ≫
          (homologyFunctor C (ComplexShape.up ℤ) i).map f ≫
            (DerivedCategory.homologyFunctorFactors C i).inv.app L := by
      rw [← Category.assoc, ← hn, Category.assoc, Iso.hom_inv_id_app]
      exact (Category.comp_id _).symm
    rw [he]
    exact epi_comp' inferInstance (epi_comp' h' inferInstance)

end HodgeAtoms.Stack
