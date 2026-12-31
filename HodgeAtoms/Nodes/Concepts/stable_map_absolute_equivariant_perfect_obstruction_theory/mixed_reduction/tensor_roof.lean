module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace HodgeAtoms

/-- Transport a tensor comparison between two different source categories
to a common category. The second factors are identified via chosen line maps. -/
theorem monoidalRoofFaceTensor
    {C C' D E : Type*} [Category* C] [Category* C'] [Category* D] [Category* E]
    [MonoidalCategory C] [MonoidalCategory C'] [MonoidalCategory D] [MonoidalCategory E]
    {F : C ⥤ D} {G : C' ⥤ D} {K : D ⥤ E} {P : C ⥤ E} {A : C' ⥤ E}
    [F.Monoidal] [G.Monoidal] [K.Monoidal] [P.Monoidal] [A.Monoidal]
    (p : F ⋙ K ≅ P) (a : G ⋙ K ≅ A)
    [NatTrans.IsMonoidal p.hom] [NatTrans.IsMonoidal a.hom]
    {X Y : C} {X' Y' : C'} {V W : D}
    (x : F.obj X ⟶ G.obj X') (y : V ⟶ W)
    (l : F.obj Y ⟶ V) (r : G.obj Y' ⟶ W) [IsIso r]
    (z : F.obj (X ⊗ Y) ⟶ G.obj (X' ⊗ Y'))
    (hz : z ≫ δ G X' Y' ≫ (G.obj X' ◁ r) =
      (δ F X Y ≫ (F.obj X ◁ l)) ≫ (x ⊗ₘ y)) :
    μ P X Y ≫ p.inv.app (X ⊗ Y) ≫ K.map z ≫ a.hom.app (X' ⊗ Y') =
      ((p.inv.app X ≫ K.map x ≫ a.hom.app X') ⊗ₘ
       (p.inv.app Y ≫ K.map (l ≫ y ≫ inv r) ≫ a.hom.app Y')) ≫ μ A X' Y' := by
  have hw : μ F X Y ≫ z = (x ⊗ₘ (l ≫ y ≫ inv r)) ≫ μ G X' Y' := by
    apply (cancel_mono (δ G X' Y' ≫ (G.obj X' ◁ r))).mp
    rw [Category.assoc, hz]
    simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc, ← id_tensorHom,
      tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id, IsIso.inv_hom_id]
  have h : μ (F ⋙ K) X Y ≫ K.map z =
      (K.map x ⊗ₘ K.map (l ≫ y ≫ inv r)) ≫ μ (G ⋙ K) X' Y' := by
    change (μ K _ _ ≫ K.map (μ F X Y)) ≫ K.map z =
      (K.map x ⊗ₘ K.map (l ≫ y ≫ inv r)) ≫ μ K _ _ ≫ K.map (μ G X' Y')
    rw [Category.assoc, ← K.map_comp, hw, μ_natural_assoc, K.map_comp]
  rw [NatTrans.IsMonoidal.tensor_assoc, ← Category.assoc (μ (F ⋙ K) X Y),
    h, Category.assoc, NatTrans.IsMonoidal.tensor]
  simp only [tensorHom_comp_tensorHom_assoc]

/-- The tensor comparisons compose on the overlap if the first factors
compose and the line factors agree after transport to a common line. -/
theorem tensorOverlapOfLineFaces {D : Type*} [Category* D] [MonoidalCategory D]
    {A B C L M N U V W H : D}
    (p : A ⊗ L ⟶ U) [Epi p] (q : B ⊗ M ⟶ V) (r : C ⊗ N ⟶ W)
    (x : A ⟶ B) (y : A ⟶ C) (z : B ⟶ C)
    (i : L ⟶ M) (j : L ⟶ N) (k : M ⟶ N)
    (a : L ⟶ H) (b : M ⟶ H) (c : N ⟶ H) [Mono c]
    (f : U ⟶ V) (g : U ⟶ W) (h : V ⟶ W)
    (hf : p ≫ f = (x ⊗ₘ i) ≫ q) (hg : p ≫ g = (y ⊗ₘ j) ≫ r)
    (hh : q ≫ h = (z ⊗ₘ k) ≫ r) (ht : x ≫ z = y)
    (hi : i ≫ b = a) (hj : j ≫ c = a) (hk : k ≫ c = b) :
    f ≫ h = g := by
  have eq : i ≫ k = j := by rw [← cancel_mono c, Category.assoc, hk, hi, hj]
  rw [← cancel_epi p, ← Category.assoc, hf, hg, Category.assoc, hh,
    tensorHom_comp_tensorHom_assoc, ht, eq]

end HodgeAtoms
