module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.CategoryTheory.Preadditive.Biproducts

public section

open CategoryTheory Limits Pretriangulated

namespace HodgeAtoms

/-- Isomorphisms intertwining the arrows to a common target lift to an isomorphism
of the fibres. No uniqueness of this lift is required. -/
theorem stableMapFibreComparison {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [HasZeroObject C] [HasZeroObject D]
    [HasShift C ℤ] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated C] [Pretriangulated D]
    (P A : C ⥤ D) [P.CommShift ℤ] [P.IsTriangulated] [A.CommShift ℤ] [A.IsTriangulated]
    {K E L B : C} [HasBinaryBiproduct E L]
    (i : K ⟶ E) (u : K ⟶ L) (φ : E ⟶ B) (r : L ⟶ B)
    (δ : B ⟶ K⟦(1 : ℤ)⟧)
    (ht : Triangle.mk (biprod.lift i u) (biprod.desc φ (-r)) δ ∈ distTriang _)
    (e : P.obj E ≅ A.obj E) (l : P.obj L ≅ A.obj L) (b : P.obj B ≅ A.obj B)
    (he : P.map φ ≫ b.hom = e.hom ≫ A.map φ) (hl : P.map r ≫ b.hom = l.hom ≫ A.map r) :
    ∃ k : P.obj K ≅ A.obj K,
      P.map i ≫ e.hom = k.hom ≫ A.map i ∧ P.map u ≫ l.hom = k.hom ≫ A.map u := by
  have : P.Additive := inferInstance
  have : A.Additive := inferInstance
  let w : P.obj (E ⊞ L) ≅ A.obj (E ⊞ L) :=
    { hom := P.map biprod.fst ≫ e.hom ≫ A.map biprod.inl + P.map biprod.snd ≫ l.hom ≫ A.map biprod.inr
      inv := A.map biprod.fst ≫ e.inv ≫ P.map biprod.inl + A.map biprod.snd ≫ l.inv ≫ P.map biprod.inr
      hom_inv_id := by
        simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
        simp only [← A.map_comp_assoc, biprod.inl_fst, biprod.inl_snd, biprod.inr_fst, biprod.inr_snd,
          A.map_zero, A.map_id, zero_comp, comp_zero, Category.id_comp, Iso.hom_inv_id_assoc,
          add_zero, zero_add]
        rw [← P.map_comp, ← P.map_comp, ← P.map_add, biprod.total, P.map_id]
      inv_hom_id := by
        simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
        simp only [← P.map_comp_assoc, biprod.inl_fst, biprod.inl_snd, biprod.inr_fst, biprod.inr_snd,
          P.map_zero, P.map_id, zero_comp, comp_zero, Category.id_comp, Iso.inv_hom_id_assoc,
          add_zero, zero_add]
        rw [← A.map_comp, ← A.map_comp, ← A.map_add, biprod.total, A.map_id] }
  have hw : P.map (biprod.desc φ (-r)) ≫ b.hom = w.hom ≫ A.map (biprod.desc φ (-r)) := by
    have h1 : (biprod.desc φ (-r) : E ⊞ L ⟶ B) = biprod.fst ≫ φ - biprod.snd ≫ r := by
      ext <;> simp
    have h2 : (biprod.inl : E ⟶ E ⊞ L) ≫ biprod.desc φ (-r) = φ := by simp
    have h3 : (biprod.inr : L ⟶ E ⊞ L) ≫ biprod.desc φ (-r) = -r := by simp
    dsimp only [w]
    rw [Preadditive.add_comp]
    simp only [Category.assoc, ← A.map_comp, h2, h3]
    rw [h1, P.map_sub, Preadditive.sub_comp, P.map_comp, P.map_comp, Category.assoc, Category.assoc,
      he, hl, A.map_neg]
    simp only [Preadditive.comp_neg, sub_eq_add_neg]
  obtain ⟨k, hk, hk'⟩ := complete_distinguished_triangle_morphism₁ _ _
    (P.map_distinguished _ ht) (A.map_distinguished _ ht) w.hom b.hom hw
  change P.map (biprod.lift i u) ≫ w.hom = k ≫ A.map (biprod.lift i u) at hk
  have hiso : IsIso k := by
    refine isIso₁_of_isIso₂₃ (Triangle.homMk _ _ k w.hom b.hom hk hw hk')
      (P.map_distinguished _ ht) (A.map_distinguished _ ht) ?_ ?_
    · exact w.isIso_hom
    · exact b.isIso_hom
  refine ⟨asIso k, ?_, ?_⟩
  · have h := congrArg (fun z => z ≫ A.map (biprod.fst : E ⊞ L ⟶ E)) hk
    simpa [w, Preadditive.add_comp, Preadditive.comp_add, ← A.map_comp, ← P.map_comp_assoc] using h
  · have h := congrArg (fun z => z ≫ A.map (biprod.snd : E ⊞ L ⟶ L)) hk
    simpa [w, Preadditive.add_comp, Preadditive.comp_add, ← A.map_comp, ← P.map_comp_assoc] using h

end HodgeAtoms
