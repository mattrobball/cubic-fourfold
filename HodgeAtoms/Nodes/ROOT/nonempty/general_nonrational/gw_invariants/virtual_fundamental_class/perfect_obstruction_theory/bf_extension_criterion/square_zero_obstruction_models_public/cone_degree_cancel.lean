module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Maps in a derived category that are onto on homology in one degree and bijective above it
-/

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasDerivedCategory.{w₁} C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [HasDerivedCategory.{w₂} D]

/-- If the first map of a distinguished triangle is an epimorphism on homology in the degrees above
`n` and a monomorphism on homology in the degrees above `n + 1`, then the third object has homology
only in degrees at most `n`. -/
theorem isLE_obj₃_of_homology_epi_mono {T : Triangle (DerivedCategory C)}
    (hT : T ∈ distTriang (DerivedCategory C)) (n : ℤ)
    (he : ∀ i, n < i → Epi ((DerivedCategory.homologyFunctor C i).map T.mor₁))
    (hm : ∀ i, n + 1 < i → Mono ((DerivedCategory.homologyFunctor C i).map T.mor₁)) :
    T.obj₃.IsLE n := by
  rw [DerivedCategory.isLE_iff]
  intro i hi
  exact (DerivedCategory.HomologySequence.exact₃ T hT i (i + 1) rfl).isZero_of_both_zeros
    ((DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff T hT i).mp (he i hi))
    ((DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff T hT i (i + 1) rfl).mp
      (hm (i + 1) (by lia)))

/-- A triangulated functor between derived categories that keeps homology in degrees at most `n`
preserves the maps that are epimorphisms on homology above degree `n` and monomorphisms on homology
above degree `n + 1`. -/
theorem homology_epi_mono_map_of_isLE
    (F : DerivedCategory C ⥤ DerivedCategory D) [F.CommShift ℤ] [F.IsTriangulated] (n : ℤ)
    (hF : ∀ K : DerivedCategory C, K.IsLE n → (F.obj K).IsLE n)
    {A B : DerivedCategory C} (f : A ⟶ B)
    (he : ∀ i, n < i → Epi ((DerivedCategory.homologyFunctor C i).map f))
    (hm : ∀ i, n + 1 < i → Mono ((DerivedCategory.homologyFunctor C i).map f)) :
    (∀ i, n < i → Epi ((DerivedCategory.homologyFunctor D i).map (F.map f))) ∧
      (∀ i, n + 1 < i → Mono ((DerivedCategory.homologyFunctor D i).map (F.map f))) := by
  obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle f
  have hZ : ∀ i, n < i → IsZero ((DerivedCategory.homologyFunctor D i).obj (F.obj Z)) :=
    (DerivedCategory.isLE_iff _ n).mp (hF Z (isLE_obj₃_of_homology_epi_mono hT n he hm))
  have hT' := F.map_distinguished _ hT
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · exact (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff _ hT' i).mpr
      ((hZ i hi).eq_of_tgt _ _)
  · exact (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff _ hT' (i - 1) i (by lia)).mpr
      ((hZ (i - 1) (by lia)).eq_of_src _ _)

/-- Let `F` be a triangulated functor between derived categories that keeps homology in degrees at
most `n`. Let `f` be an epimorphism on homology above degree `n` and a monomorphism on homology above
degree `n + 1`. Then a map out of the image under `F` of the target of `f`, into an object with
homology only above degree `n`, is zero if its composite with `F f` is zero. -/
@[blueprint "cone_degree_cancel"]
theorem eq_zero_of_map_comp_eq_zero_of_homology_epi_mono
    (F : DerivedCategory C ⥤ DerivedCategory D) [F.CommShift ℤ] [F.IsTriangulated] (n : ℤ)
    (hF : ∀ K : DerivedCategory C, K.IsLE n → (F.obj K).IsLE n)
    {A B : DerivedCategory C} (f : A ⟶ B)
    (he : ∀ i, n < i → Epi ((DerivedCategory.homologyFunctor C i).map f))
    (hm : ∀ i, n + 1 < i → Mono ((DerivedCategory.homologyFunctor C i).map f))
    {K : DerivedCategory D} (hK : K.IsGE (n + 1)) (a : F.obj B ⟶ K) (ha : F.map f ≫ a = 0) :
    a = 0 := by
  obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle f
  have hZ : (F.obj Z).IsLE n := hF Z (isLE_obj₃_of_homology_epi_mono hT n he hm)
  obtain ⟨b, hb⟩ := Triangle.yoneda_exact₂ _ (F.map_distinguished _ hT) a ha
  have hb0 : b = 0 := DerivedCategory.TStructure.t.zero_of_isLE_of_isGE b n (n + 1) (by lia) hZ hK
  rw [hb, hb0, comp_zero]

/-- Let `L ⊣ G` be an adjunction between derived categories whose counit is an isomorphism at the two
ends of `κ`, and let homology in degree `i` of `L` be a functor `Φ` of homology in degree `i`. If `Φ`
reflects epimorphisms and `κ` is an epimorphism on homology in degree `i`, so is `G κ`; the same
holds for monomorphisms. -/
theorem homology_epi_mono_of_adjunction_counit
    {L : DerivedCategory D ⥤ DerivedCategory C} {G : DerivedCategory C ⥤ DerivedCategory D}
    (adj : L ⊣ G) (i : ℤ) {Φ : D ⥤ C}
    (e : L ⋙ DerivedCategory.homologyFunctor C i ≅ DerivedCategory.homologyFunctor D i ⋙ Φ)
    {A B : DerivedCategory C} (κ : A ⟶ B)
    (hA : IsIso (adj.counit.app A)) (hB : IsIso (adj.counit.app B)) :
    (Φ.ReflectsEpimorphisms → Epi ((DerivedCategory.homologyFunctor C i).map κ) →
      Epi ((DerivedCategory.homologyFunctor D i).map (G.map κ))) ∧
    (Φ.ReflectsMonomorphisms → Mono ((DerivedCategory.homologyFunctor C i).map κ) →
      Mono ((DerivedCategory.homologyFunctor D i).map (G.map κ))) := by
  let H := DerivedCategory.homologyFunctor C i
  let sq : Arrow.mk (H.map κ) ≅ Arrow.mk (Φ.map ((DerivedCategory.homologyFunctor D i).map (G.map κ))) :=
    (H.mapArrow.mapIso (Arrow.isoMk (f := Arrow.mk (L.map (G.map κ))) (g := Arrow.mk κ)
      (asIso (adj.counit.app A)) (asIso (adj.counit.app B))
      (adj.counit.naturality κ).symm)).symm ≪≫
    Arrow.isoMk (e.app (G.obj A)) (e.app (G.obj B)) (e.hom.naturality (G.map κ)).symm
  refine ⟨fun hΦ h => ?_, fun hΦ h => ?_⟩
  · exact Φ.epi_of_epi_map (((MorphismProperty.epimorphisms C).arrow_mk_iso_iff sq).mp h)
  · exact Φ.mono_of_mono_map (((MorphismProperty.monomorphisms C).arrow_mk_iso_iff sq).mp h)

/-- Let `L ⊣ G` be an adjunction between derived categories whose counit is an isomorphism at `A`, and
let homology in degree `i` of `L` be a faithful functor `Φ` of homology in degree `i`, for every `i`.
If `A` has homology only in degrees at most `n`, so has `G A`. -/
theorem isLE_of_adjunction_counit
    {L : DerivedCategory D ⥤ DerivedCategory C} {G : DerivedCategory C ⥤ DerivedCategory D}
    (adj : L ⊣ G) (n : ℤ) {Φ : D ⥤ C} [Φ.Faithful] [Φ.PreservesZeroMorphisms]
    (e : ∀ i : ℤ,
      L ⋙ DerivedCategory.homologyFunctor C i ≅ DerivedCategory.homologyFunctor D i ⋙ Φ)
    {A : DerivedCategory C} (hA : IsIso (adj.counit.app A)) (hn : A.IsLE n) :
    (G.obj A).IsLE n := by
  rw [DerivedCategory.isLE_iff] at hn ⊢
  intro i hi
  have h1 : IsZero (Φ.obj ((DerivedCategory.homologyFunctor D i).obj (G.obj A))) :=
    (hn i hi).of_iso (((e i).app (G.obj A)).symm ≪≫
      (DerivedCategory.homologyFunctor C i).mapIso (asIso (adj.counit.app A)))
  rw [IsZero.iff_id_eq_zero]
  apply Φ.map_injective
  rw [Φ.map_id, Φ.map_zero]
  exact h1.eq_of_src _ _

end HodgeAtoms.Stack
