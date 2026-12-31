module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

public section

open CategoryTheory Limits

namespace HodgeAtoms

/-- Two arrows give a direct sum after an additive functor if they become the marked
inclusions of a direct sum. -/
theorem isIso_of_marked_biprod
    {C D P : Type*} [Category* C] [Category* D] [Category* P]
    [Preadditive C] [Preadditive D] [Preadditive P]
    [HasBinaryBiproducts C] [HasBinaryBiproducts D] [HasBinaryBiproducts P]
    (L : C ⥤ P) (G : D ⥤ P) [L.Additive] [G.Additive]
    {U V X : C} {F M K : D}
    (i : F ⟶ K) (j : M ⟶ K) (sum : IsIso (biprod.desc i j))
    (u : L.obj U ≅ G.obj F) (v : L.obj V ≅ G.obj M) (x : L.obj X ≅ G.obj K)
    (f : U ⟶ X) (g : V ⟶ X)
    (hf : L.map f = u.hom ≫ G.map i ≫ x.inv)
    (hg : L.map g = v.hom ≫ G.map j ≫ x.inv) :
    IsIso (L.map (biprod.desc f g)) := by
  have := preservesBinaryBiproducts_of_preservesBinaryProducts L
  have := preservesBinaryBiproducts_of_preservesBinaryProducts G
  have h : (L.mapBiprod U V).inv ≫ L.map (biprod.desc f g) =
      biprod.map u.hom v.hom ≫ (G.mapBiprod F M).inv ≫ G.map (biprod.desc i j) ≫ x.inv := by
    rw [Functor.mapBiprod_inv, Functor.mapBiprod_inv]
    apply biprod.hom_ext'
    · simp only [biprod.inl_desc_assoc, biprod.inl_map_assoc,
        ← L.map_comp, ← G.map_comp_assoc, biprod.inl_desc, hf]
    · simp only [biprod.inr_desc_assoc, biprod.inr_map_assoc,
        ← L.map_comp, ← G.map_comp_assoc, biprod.inr_desc, hg]
  have h' := (Iso.inv_comp_eq (L.mapBiprod U V)).mp h
  rw [h']
  exact Iso.isIso_hom (L.mapBiprod U V ≪≫ biprod.mapIso u v ≪≫ (G.mapBiprod F M).symm ≪≫
    G.mapIso (asIso (biprod.desc i j)) ≪≫ x.symm)

end HodgeAtoms
