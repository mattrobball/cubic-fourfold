module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Functor.FullyFaithful

public section

open CategoryTheory Opposite
open scoped MonoidalCategory

namespace HodgeAtoms

/-- The dual of `D r` followed by the inverse biduality map is `r` followed by the biduality
map. -/
theorem dual_map_comp_inv {C : Type*} [Category C] (D : Cᵒᵖ ⥤ C)
    (κ : ∀ X : C, X ≅ D.obj (op (D.obj (op X))))
    (hκ : ∀ {X Y : C} (f : X ⟶ Y), f ≫ (κ Y).hom = (κ X).hom ≫ D.map (D.map f.op).op)
    (tri : ∀ X : C, (κ (D.obj (op X))).hom ≫ D.map (κ X).hom.op = 𝟙 _)
    {A M : C} (r : D.obj (op A) ⟶ M) :
    D.map (D.map r.op ≫ (κ A).inv).op = r ≫ (κ M).hom := by
  have h1 : D.map (κ A).inv.op = (κ (D.obj (op A))).hom := by
    rw [← cancel_mono (D.map (κ A).hom.op), tri, ← D.map_comp, ← op_comp, Iso.hom_inv_id,
      op_id, D.map_id]
  rw [op_comp, D.map_comp, h1, hκ r]

/-- Dualizing a quotient twisted by `L'` gives a subobject twisted by `L`. -/
theorem exists_dual_twist_iso {C : Type*} [Category C] [MonoidalCategory C]
    (D : Cᵒᵖ ⥤ C) [D.Full] [D.Faithful]
    (κ : ∀ X : C, X ≅ D.obj (op (D.obj (op X))))
    (hκ : ∀ {X Y : C} (f : X ⟶ Y), f ≫ (κ Y).hom = (κ X).hom ≫ D.map (D.map f.op).op)
    (tri : ∀ X : C, (κ (D.obj (op X))).hom ≫ D.map (κ X).hom.op = 𝟙 _)
    {L L' : C} (dt : ∀ A : C, D.obj (op (A ⊗ L)) ≅ D.obj (op A) ⊗ L')
    (hdt : ∀ {A B : C} (f : A ⟶ B),
      D.map (f ▷ L).op ≫ (dt A).hom = (dt B).hom ≫ D.map f.op ▷ L')
    {E Λ Λ' : C} (q : D.obj (op E) ⟶ Λ) (q' : D.obj (op (E ⊗ L)) ⟶ Λ') (ψ : Λ' ≅ Λ ⊗ L')
    (h : q' ≫ ψ.hom = (dt E).hom ≫ q ▷ L') :
    ∃ j : D.obj (op Λ') ≅ D.obj (op Λ) ⊗ L,
      D.map q'.op ≫ (κ (E ⊗ L)).inv = j.hom ≫ (D.map q.op ≫ (κ E).inv) ▷ L := by
  let θ : D.obj (op (D.obj (op Λ'))) ≅ D.obj (op (D.obj (op Λ) ⊗ L)) :=
    (κ Λ').symm ≪≫ ψ ≪≫ MonoidalCategory.whiskerRightIso (κ Λ) L' ≪≫ (dt (D.obj (op Λ))).symm
  refine ⟨(D.preimageIso θ).unop.symm, ?_⟩
  rw [Iso.symm_hom, Iso.eq_inv_comp]
  apply Quiver.Hom.op_inj
  apply D.map_injective
  rw [op_comp, D.map_comp, dual_map_comp_inv D κ hκ tri]
  have h2 : D.map ((D.preimageIso θ).unop.hom).op = θ.hom := by simp
  rw [h2]
  have h3 := hdt (D.map q.op ≫ (κ E).inv)
  rw [dual_map_comp_inv D κ hκ tri, MonoidalCategory.comp_whiskerRight q (κ Λ).hom L', ← Category.assoc, ← h] at h3
  rw [← cancel_mono (dt (D.obj (op Λ))).hom, h3]
  simp [θ]

/-- Let `i : L ⟶ V` be dual to a quotient `Q : V^∨ ⟶ O`, and let `F` be a functor compatible with
the dualities. If `F V ≅ E` and `F (V^∨) ≅ E^∨` are compatible, then `F i` is dual to `F Q`. -/
theorem map_comp_eq_dual_quotient {C B : Type*} [Category C] [Category B] (DC : Cᵒᵖ ⥤ C)
    (DB : Bᵒᵖ ⥤ B) [DB.Faithful] (κC : ∀ X : C, X ≅ DC.obj (op (DC.obj (op X))))
    (κB : ∀ X : B, X ≅ DB.obj (op (DB.obj (op X))))
    (hκB : ∀ {X Y : B} (f : X ⟶ Y), f ≫ (κB Y).hom = (κB X).hom ≫ DB.map (DB.map f.op).op)
    (triB : ∀ X : B, (κB (DB.obj (op X))).hom ≫ DB.map (κB X).hom.op = 𝟙 _)
    (F : C ⥤ B) (φ : ∀ X : C, F.obj (DC.obj (op X)) ≅ DB.obj (op (F.obj X)))
    (hφ : ∀ {X Y : C} (f : X ⟶ Y),
      F.map (DC.map f.op) ≫ (φ X).hom = (φ Y).hom ≫ DB.map (F.map f).op)
    (hκ : ∀ X : C, F.map (κC X).hom ≫ (φ (DC.obj (op X))).hom =
      (κB (F.obj X)).hom ≫ DB.map (φ X).hom.op)
    {V Vd L O : C} {E : B} (p : Vd ≅ DC.obj (op V)) (N : F.obj V ≅ E)
    (Nd : F.obj Vd ≅ DB.obj (op E))
    (hN : F.map p.hom ≫ (φ V).hom = Nd.hom ≫ DB.map N.hom.op)
    (i : L ⟶ V) (Q : Vd ⟶ O) (l : L ≅ DC.obj (op O))
    (h : p.hom ≫ DC.map i.op = Q ≫ (κC O).hom ≫ DC.map l.hom.op) :
    F.map i ≫ N.hom =
      (F.mapIso l ≪≫ φ O).hom ≫ DB.map (Nd.inv ≫ F.map Q).op ≫ (κB E).inv := by
  apply Quiver.Hom.op_inj
  apply DB.map_injective
  rw [op_comp, op_comp, DB.map_comp, DB.map_comp, dual_map_comp_inv DB κB hκB triB,
    ← cancel_epi Nd.hom]
  have h1 := congrArg F.map h
  simp only [Functor.map_comp] at h1
  have h2 := congrArg (· ≫ (φ L).hom) h1
  simp only [Category.assoc, hφ] at h2
  rw [reassoc_of% hN, reassoc_of% hκ] at h2
  rw [h2]
  simp

end HodgeAtoms
