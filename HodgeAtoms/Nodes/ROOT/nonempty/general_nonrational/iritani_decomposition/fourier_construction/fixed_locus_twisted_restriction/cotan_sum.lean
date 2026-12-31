module
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public section
open CategoryTheory CategoryTheory.Limits
namespace HodgeAtoms
variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryProducts

/-- An invertible binary comparison still presents a coproduct after an additive functor. -/
theorem bigJFixed_cotan_sum {A B L : C} [HasBinaryBiproduct A B]
    (x : A ⟶ L) (y : B ⟶ L) (h : IsIso (biprod.desc x y)) (F : C ⥤ D) [F.Additive]
    {G : D} (u : F.obj A ⟶ G) (v : F.obj B ⟶ G) :
    ∃! w : F.obj L ⟶ G, F.map x ≫ w = u ∧ F.map y ≫ w = v := by
  let e := (F.mapBiprod A B).symm ≪≫ F.mapIso (asIso (biprod.desc x y))
  have hx : biprod.inl ≫ e.hom = F.map x := by
    simp only [e, Iso.trans_hom, Iso.symm_hom, Functor.mapBiprod_inv,
      Functor.mapIso_hom, asIso_hom, biprod.inl_desc_assoc, ← F.map_comp, biprod.inl_desc]
  have hy : biprod.inr ≫ e.hom = F.map y := by
    simp only [e, Iso.trans_hom, Iso.symm_hom, Functor.mapBiprod_inv,
      Functor.mapIso_hom, asIso_hom, biprod.inr_desc_assoc, ← F.map_comp, biprod.inr_desc]
  refine ⟨e.inv ≫ biprod.desc u v, ?_, ?_⟩
  · rw [← hx,← hy]
    simp
  · rintro w ⟨a,b⟩
    apply (cancel_epi e.hom).mp
    rw [Iso.hom_inv_id_assoc]
    apply biprod.hom_ext'
    · rw [← Category.assoc,hx,a,biprod.inl_desc]
    · rw [← Category.assoc,hy,b,biprod.inr_desc]

/-- A coproduct of two identical arrows has zero vertex. -/
theorem bigJFixed_cotan_null {A B : C} [HasBinaryBiproduct A A]
    (f : A ⟶ B) (h : IsIso (biprod.desc f f)) : IsZero B := by
  have hi : (biprod.inl : A ⟶ A ⊞ A) = biprod.inr :=
    (cancel_mono (biprod.desc f f)).mp (by simp)
  have ha : 𝟙 A = 0 := by
    rw [← biprod.inl_fst (X := A) (Y := A), hi, biprod.inr_fst]
  have hf : f = 0 := by rw [← Category.id_comp f, ha, zero_comp]
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (cancel_epi (biprod.desc f f)).mp
  apply biprod.hom_ext' <;> simp [hf]

end HodgeAtoms
