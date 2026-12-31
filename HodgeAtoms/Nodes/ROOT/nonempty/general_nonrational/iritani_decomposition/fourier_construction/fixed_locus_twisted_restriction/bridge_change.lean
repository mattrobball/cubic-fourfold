module
public import Mathlib.CategoryTheory.Functor.Category
public import Mathlib.CategoryTheory.Iso
import Mathlib.CategoryTheory.NatIso

public section
open CategoryTheory
namespace HodgeAtoms.Stack

/-- Given compatible comparisons from two charts to the smoothing
complex, passage to the conormal frames respects refinement. -/
theorem bigJFixed_bridge_change {A B C D : Type*}
    [Category A] [Category B] [Category C] [Category D]
    (L : A ⥤ B) (H : A ⥤ C) (P : B ⥤ D) (Q : C ⥤ D)
    (χ : H ⋙ Q ≅ L ⋙ P)
    {I M : A} {I' M' : C} {N J : B} {N' J' : D}
    (E : N ⟶ J) (F : L.obj I ⟶ J) [IsIso E] [IsIso F]
    (E' : N' ⟶ J') (F' : Q.obj I' ⟶ J') [IsIso E']
    (k : N ≅ L.obj M) (k' : N' ≅ Q.obj M')
    (a : I ⟶ M) (a' : I' ⟶ M')
    (hk : F ≫ inv E ≫ k.hom = L.map a)
    (hk' : F' ≫ inv E' ≫ k'.hom = Q.map a')
    (r : H.obj I ⟶ I') (c : H.obj M ⟶ M')
    (hr : r ≫ a' = H.map a ≫ c)
    (u : P.obj N ⟶ N') (v : P.obj J ⟶ J')
    (hE : u ≫ E' = P.map E ≫ v)
    (hF : Q.map r ≫ F' = χ.hom.app I ≫ P.map F ≫ v) :
    χ.hom.app M ≫ P.map k.inv ≫ u = Q.map c ≫ k'.inv := by
  have h : IsIso (L.map a) := by rw [← hk]; infer_instance
  have hn : χ.hom.app I ≫ P.map (L.map a) = Q.map (H.map a) ≫ χ.hom.app M :=
    (χ.hom.naturality a).symm
  have hi : IsIso (Q.map (H.map a)) := by
    have he : Q.map (H.map a) = (χ.hom.app I ≫ P.map (L.map a)) ≫ χ.inv.app M := by
      erw [hn,Category.assoc,Iso.hom_inv_id_app,Category.comp_id]
    rw [he]
    infer_instance
  apply (cancel_epi (Q.map (H.map a))).mp
  apply (cancel_mono k'.hom).mp
  simp only [Category.assoc, Iso.inv_hom_id,Category.comp_id]
  rw [← Category.assoc,← hn,← Functor.map_comp,← hr,Functor.map_comp,
    ← hk',← Category.assoc (Q.map r), hF]
  rw [← hk,Functor.map_comp,Functor.map_comp]
  have ht : P.map (inv E) ≫ u = v ≫ inv E' := by
    rw [IsIso.eq_comp_inv,Category.assoc,hE,← Category.assoc,
      ← Functor.map_comp,IsIso.inv_hom_id,Functor.map_id,Category.id_comp]
  simp only [Category.assoc]
  rw [← Category.assoc (P.map k.hom),← Functor.map_comp,Iso.hom_inv_id,
    Functor.map_id,Category.id_comp,← Category.assoc (P.map (inv E)),ht,Category.assoc]
end HodgeAtoms.Stack
