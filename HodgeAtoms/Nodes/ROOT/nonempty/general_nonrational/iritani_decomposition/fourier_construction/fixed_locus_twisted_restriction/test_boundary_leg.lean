module
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
public section
namespace HodgeAtoms.Stack
open CategoryTheory Limits Pretriangulated
local notation "D[" X "]" => DerivedCategory X

/-- Complete the two identity comparisons to an isomorphism on the third object.
This keeps both squares without a choice of shift coherence for the comparison. -/
theorem bigJFixed_test_boundary_leg {C D : Type*}
    [Category* C] [Category* D] [Abelian C] [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D]
    (F : D[C] ⥤ D[D]) (H : D[D] ⥤ D[C])
    [F.CommShift ℤ] [F.IsTriangulated] [H.CommShift ℤ] [H.IsTriangulated]
    (i : F ⋙ H ≅ 𝟭 _)
    {A B X L Z R : D[C]} {M N S : D[D]}
    {a : A ⟶ B} {b : B ⟶ X} {d : X ⟶ A⟦(1 : ℤ)⟧}
    (ht : Triangle.mk a b d ∈ distTriang _)
    (c : L ⟶ Z) (z : Z ⟶ R⟦(1 : ℤ)⟧)
    (m : M ⟶ N) (n : N ⟶ S⟦(1 : ℤ)⟧)
    (p : F.obj B ⟶ M) (r : H.obj M ⟶ L) (u : B ⟶ L)
    (q : F.obj A ⟶ S) (s : H.obj S ⟶ R) (v : A ⟶ R)
    (e : F.obj X ⟶ N) (f : H.obj N ≅ Z)
    (he : F.map b ≫ e = p ≫ m)
    (he' : e ≫ n = (F.map d ≫ (F.commShiftIso 1).hom.app _) ≫ q⟦(1 : ℤ)⟧')
    (hf : H.map m ≫ f.hom = r ≫ c)
    (hf' : f.hom ≫ z = (H.map n ≫ (H.commShiftIso 1).hom.app _) ≫ s⟦(1 : ℤ)⟧')
    (hp : H.map p ≫ r = i.hom.app B ≫ u)
    (hq : H.map q ≫ s = i.hom.app A ≫ v) :
    ∃ j : X ≅ H.obj (F.obj X),
      b ≫ j.hom ≫ H.map e ≫ f.hom = u ≫ c ∧
      j.hom ≫ H.map e ≫ f.hom ≫ z = d ≫ v⟦(1 : ℤ)⟧' := by
  have ht' := H.map_distinguished _ (F.map_distinguished _ ht)
  have ha : a ≫ i.inv.app B = i.inv.app A ≫ H.map (F.map a) := i.inv.naturality a
  obtain ⟨j,hj,hj'⟩ := complete_distinguished_triangle_morphism _ _ ht ht'
    (i.inv.app A) (i.inv.app B) ha
  have hj₀ : IsIso j := isIso₃_of_isIso₁₂ ⟨_,_,j,ha,hj,hj'⟩ ht ht'
    (show IsIso (i.inv.app A) by infer_instance) (show IsIso (i.inv.app B) by infer_instance)
  dsimp only [Functor.mapTriangle,Triangle.mk] at hj hj'
  refine ⟨asIso j, ?_, ?_⟩
  · change b ≫ j ≫ _ = _
    rw [reassoc_of% hj, ← Functor.map_comp_assoc, he, Functor.map_comp, Category.assoc,
      hf, reassoc_of% hp, Iso.inv_hom_id_app_assoc]
  · change j ≫ _ = _
    rw [hf', ← Category.assoc (H.map e), ← Category.assoc (H.map e),
      ← Functor.map_comp, he', Functor.map_comp, Category.assoc, Category.assoc,
      reassoc_of% ((H.commShiftIso 1).hom.naturality q)]
    erw [← Functor.map_comp (shiftFunctor _ (1 : ℤ)), hq, Functor.map_comp (shiftFunctor _ (1 : ℤ)), ← Category.assoc (H.map _),
      ← Category.assoc j, ← hj', Category.assoc, ← Category.assoc ((i.inv.app A)⟦(1 : ℤ)⟧'), ← Functor.map_comp (shiftFunctor _ (1 : ℤ)) (i.inv.app A), Iso.inv_hom_id_app,
      CategoryTheory.Functor.map_id, Category.id_comp]

end HodgeAtoms.Stack
