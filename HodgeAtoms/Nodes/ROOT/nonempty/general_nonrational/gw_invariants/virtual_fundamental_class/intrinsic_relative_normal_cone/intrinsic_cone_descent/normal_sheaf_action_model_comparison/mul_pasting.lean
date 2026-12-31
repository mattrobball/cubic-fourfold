module

public import Mathlib.CategoryTheory.Whiskering

public noncomputable section
open CategoryTheory
namespace HodgeAtoms.Stack

theorem normalPostMulPasting {D E D' E' : Type*}
    [Category* D] [Category* E] [Category* D'] [Category* E']
    (P A : D ⥤ E) (P' A' : D' ⥤ E') (S : D ⥤ D') (T : E ⥤ E')
    (σ : P ⋙ T ≅ S ⋙ P') (β : A ⋙ T ≅ S ⋙ A')
    {x y z w : E} {a b c u v : D} {u' v' : D'}
    (pi : x ≅ P.obj a) (pp : x ≅ P.obj b) (pt : y ≅ P.obj c)
    (ai : y ≅ A.obj a) (ap : z ≅ A.obj b) (at' : w ≅ A.obj c)
    (f : z ⟶ w) (g : A.obj u ⟶ A.obj v) (g' : A'.obj u' ⟶ A'.obj v')
    (l : P.obj a ⟶ P.obj u) (r : A.obj a ⟶ P.obj v)
    (l' : P'.obj (S.obj a) ⟶ P'.obj u') (r' : A'.obj (S.obj a) ⟶ P'.obj v')
    (j : S.obj u ≅ u') (k : S.obj v ≅ v')
    (hj : T.map l ≫ σ.hom.app u ≫ P'.map j.hom = σ.hom.app a ≫ l')
    (hk : T.map r ≫ σ.hom.app v ≫ P'.map k.hom = β.hom.app a ≫ r')
    (hcell : T.map g ≫ β.hom.app v ≫ A'.map k.hom =
      β.hom.app u ≫ A'.map j.hom ≫ g')
    (i : b ≅ u) (o : c ≅ v)
    (hi : P.map i.hom = pp.inv ≫ pi.hom ≫ l)
    (ho : P.map o.hom = pt.inv ≫ ai.hom ≫ r)
    (h : f ≫ at'.hom ≫ A.map o.hom = ap.hom ≫ A.map i.hom ≫ g) :
    ∃ (i' : S.obj b ≅ u') (o' : S.obj c ≅ v'),
      P'.map i'.hom = (σ.inv.app b ≫ T.map pp.inv) ≫ (T.map pi.hom ≫ σ.hom.app a) ≫ l' ∧
      P'.map o'.hom = (σ.inv.app c ≫ T.map pt.inv) ≫ (T.map ai.hom ≫ β.hom.app a) ≫ r' ∧
      T.map f ≫ (T.map at'.hom ≫ β.hom.app c) ≫ A'.map o'.hom =
        (T.map ap.hom ≫ β.hom.app b) ≫ A'.map i'.hom ≫ g' := by
  refine ⟨S.mapIso i ≪≫ j, S.mapIso o ≪≫ k, ?_, ?_, ?_⟩
  · have n := σ.inv.naturality i.hom
    simp only [Functor.comp_map] at n
    have n' : P'.map (S.map i.hom) = σ.inv.app b ≫ T.map (P.map i.hom) ≫ σ.hom.app u := by
      rw [← Category.assoc, ← n, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp, n', hi, Category.assoc, hj]
  · have n := σ.inv.naturality o.hom
    simp only [Functor.comp_map] at n
    have n' : P'.map (S.map o.hom) = σ.inv.app c ≫ T.map (P.map o.hom) ≫ σ.hom.app v := by
      rw [← Category.assoc, ← n, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp, n', ho, Category.assoc, hk]
  · have ni := β.hom.naturality i.hom
    have no := β.hom.naturality o.hom
    simp only [Functor.comp_map] at ni no
    have hh := congrArg (fun q => T.map q ≫ β.hom.app v ≫ A'.map k.hom) h
    simp only [Functor.map_comp, Category.assoc, hcell] at hh
    simpa only [Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc,
      ← reassoc_of% ni, ← reassoc_of% no] using hh

end HodgeAtoms.Stack
