module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.bridge_overlap
public import Mathlib.CategoryTheory.Monoidal.Functor
public section
open CategoryTheory
namespace HodgeAtoms.Stack

open MonoidalCategory Functor.Monoidal
/-- Transport a frame through the common conormal comparison on an overlap. -/
theorem bigJFixed_frame_square {A B C D : Type*}
    [Category A] [Category B] [Category C] [Category D]
    [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory C] [MonoidalCategory D]
    (L : A ⥤ B) (H : A ⥤ C) (P : B ⥤ D) (Q : C ⥤ D)
    [L.Monoidal] [H.Monoidal] [P.Monoidal] [Q.Monoidal]
    (χ : H ⋙ Q ≅ L ⋙ P)
    (hunit : (εIso Q).hom ≫ Q.map (εIso H).hom ≫ χ.hom.app (𝟙_ _) =
      (εIso P).hom ≫ P.map (εIso L).hom)
    {I M : A} {I' M' : C} {N J : B} {J' : D}
    (E : N ⟶ J) (F : L.obj I ⟶ J) [IsIso E] [IsIso F]
    (F' : Q.obj I' ⟶ J') [IsIso F']
    (k : N ≅ L.obj M) (a : I ⟶ M) (a' : I' ⟶ M') [IsIso a']
    (hk : F ≫ inv E ≫ k.hom = L.map a)
    (r : H.obj I ⟶ I') (c : H.obj M ⟶ M')
    (hr : r ≫ a' = H.map a ≫ c)
    (v : P.obj J ⟶ J')
    (hF : Q.map r ≫ F' = χ.hom.app I ≫ P.map F ≫ v)
    (f : 𝟙_ A ≅ M) (f' : 𝟙_ C ≅ M') (d : 𝟙_ C ⟶ 𝟙_ C)
    (hf : (εIso H).hom ≫ H.map f.hom ≫ c = d ≫ f'.hom) :
    (εIso P).hom ≫ P.map ((εIso L).hom ≫ L.map f.hom ≫ k.inv) ≫
      P.map E ≫ v ≫ inv F' ≫ Q.map a' =
    ((εIso Q).hom ≫ Q.map d ≫ (εIso Q).inv) ≫ (εIso Q).hom ≫ Q.map f'.hom := by
  have hc := bigJFixed_bridge_overlap L H P Q χ E F F' k a a' hk r c hr v hF
  have hn : Q.map (H.map f.hom) ≫ χ.hom.app M = χ.hom.app (𝟙_ A) ≫ P.map (L.map f.hom) :=
    χ.hom.naturality f.hom
  simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, ← hunit]
  simp only [Category.assoc]
  rw [← Category.assoc (χ.hom.app _), ← hn, Category.assoc, hc, ← Functor.map_comp,
    ← Functor.map_comp, hf, Functor.map_comp]

end HodgeAtoms.Stack
