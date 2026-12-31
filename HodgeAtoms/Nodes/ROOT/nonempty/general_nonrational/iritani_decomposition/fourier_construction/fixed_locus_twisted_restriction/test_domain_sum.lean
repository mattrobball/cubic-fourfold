module
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
public section
namespace HodgeAtoms.Stack
open CategoryTheory Limits

/-- A splitting compatible with two arrows restricts along a functor
that preserves sums and retracts the two projection functors. -/
theorem bigJFixed_test_domain_sum {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [HasBinaryBiproducts C] [HasBinaryBiproducts D]
    (F G : C ⥤ D) (H : D ⥤ C) [H.Additive]
    (i : F ⋙ H ≅ 𝟭 C) (j : G ⋙ H ≅ 𝟭 C)
    {A B X Y L Z : C} {M N : D}
    (a : A ⟶ X) (b : B ⟶ Y) (c : L ⟶ Z) (d : M ⟶ N)
    (p : F.obj A ⟶ M) (q : G.obj B ⟶ M) (r : H.obj M ⟶ L)
    (u : A ⟶ L) (v : B ⟶ L)
    (e : F.obj X ⊞ G.obj Y ≅ N) (f : H.obj N ≅ Z)
    (he : biprod.map (F.map a) (G.map b) ≫ e.hom = biprod.desc p q ≫ d)
    (hf : H.map d ≫ f.hom = r ≫ c)
    (hp : H.map p ≫ r = i.hom.app A ≫ u) (hq : H.map q ≫ r = j.hom.app B ≫ v) :
    ∃ t : X ⊞ Y ≅ Z, biprod.map a b ≫ t.hom = biprod.desc u v ≫ c := by
  have := preservesBinaryBiproducts_of_preservesBiproducts H
  have hl := congrArg (fun w => biprod.inl ≫ w) he
  have hr := congrArg (fun w => biprod.inr ≫ w) he
  simp only [biprod.inl_map_assoc,biprod.inr_map_assoc,biprod.inl_desc_assoc,
    biprod.inr_desc_assoc] at hl hr
  refine ⟨biprod.mapIso (i.symm.app X) (j.symm.app Y) ≪≫
    (H.mapBiprod (F.obj X) (G.obj Y)).symm ≪≫ H.mapIso e ≪≫ f,?_⟩
  have ha := i.inv.naturality a
  have hb := j.inv.naturality b
  simp only [Functor.id_map,Functor.comp_map] at ha hb
  apply biprod.hom_ext'
  · simp only [Iso.trans_hom,biprod.mapIso_hom,Iso.symm_hom,Iso.app_hom,
      Functor.mapBiprod_inv,Functor.mapIso_hom,biprod.inl_map_assoc,biprod.inl_desc_assoc]
    rw [reassoc_of% ha,← Functor.map_comp_assoc,← Functor.map_comp_assoc,
      Category.assoc,hl,Functor.map_comp,Category.assoc,hf,reassoc_of% hp,Iso.inv_hom_id_app_assoc]
  · simp only [Iso.trans_hom,biprod.mapIso_hom,Iso.symm_hom,Iso.app_hom,
      Functor.mapBiprod_inv,Functor.mapIso_hom,biprod.inr_map_assoc,biprod.inr_desc_assoc]
    rw [reassoc_of% hb,← Functor.map_comp_assoc,← Functor.map_comp_assoc,
      Category.assoc,hr,Functor.map_comp,Category.assoc,hf,reassoc_of% hq,Iso.inv_hom_id_app_assoc]
end HodgeAtoms.Stack
