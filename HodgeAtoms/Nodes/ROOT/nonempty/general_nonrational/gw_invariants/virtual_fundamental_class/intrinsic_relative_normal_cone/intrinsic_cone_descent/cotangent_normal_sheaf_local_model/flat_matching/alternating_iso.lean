module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Mathlib.Algebra.Homology.MapExtend
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex

public section
open CategoryTheory Opposite AlgebraicTopology HomologicalComplex
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- A simplicial isomorphism after applying an additive functor induces
an isomorphism on extended alternating complexes. It acts degreewise by
the same components and commutes strictly with postcomposition. -/
theorem exists_alternatingChangeIso
    {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    [Limits.HasZeroObject C] [Limits.HasZeroObject D]
    (F : C ⥤ D) [F.Additive] {X : SimplicialObject C} {Y : SimplicialObject D}
    (l : X ⋙ F ⟶ Y) [IsIso l] :
    let K := (alternatingFaceMapComplex _).obj X
    let L := (alternatingFaceMapComplex _).obj Y
    let e := ComplexShape.embeddingDownNat
    let E := alternatingFaceMapComplexCompMapHomologicalComplexIso F
    ∃ i : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (K.extend e) ≅ L.extend e,
      (∀ n : ℕ, let h : e.f n = -(n : ℤ) := rfl
        F.map (K.extendXIso e h).inv ≫ i.hom.f (-(n : ℤ)) =
          l.app (op (SimplexCategory.mk n)) ≫ (L.extendXIso e h).inv) ∧
      ∀ {Z : SimplicialObject D} (j : Y ⟶ Z),
        (mapExtendCanonicalIso F K e).hom ≫ (e.extendFunctor _).map
          ((E.app X).hom ≫ (alternatingFaceMapComplex _).map (l ≫ j)) =
        i.hom ≫ (e.extendFunctor _).map ((alternatingFaceMapComplex _).map j) := by
  intro K L e E
  let m := (E.app X).hom ≫ (alternatingFaceMapComplex _).map l
  let i := mapExtendCanonicalIso F K e ≪≫ (e.extendFunctor _).mapIso (asIso m)
  refine ⟨i, ?_, ?_⟩
  · intro n h
    change F.map _ ≫ ((mapExtendCanonicalIso F K e).hom ≫ extendMap m e).f _ = _
    rw [comp_f, mapExtendCanonicalIso_hom_f F K e h, extendMap_f _ _ h,
      Category.assoc, ← F.map_comp_assoc, Iso.inv_hom_id, F.map_id, Category.id_comp]
    refine (Iso.inv_hom_id_assoc (((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K).extendXIso e h) (m.f n ≫ (L.extendXIso e h).inv)).trans ?_
    change ((𝟙 _) ≫ l.app _) ≫ _ = _
    rw [Category.id_comp]
  · intro Z j
    change _ = ((mapExtendCanonicalIso F K e).hom ≫ (e.extendFunctor _).map m) ≫ _
    simp only [m, Functor.map_comp, Category.assoc]

end HodgeAtoms.Stack
