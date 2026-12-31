module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.EpiMono
public import Mathlib.CategoryTheory.Functor.Basic

public section

open CategoryTheory

namespace HodgeAtoms

/-- The two inverse comparison formulas give the forward action formula. -/
theorem mixedCotangentTriangle {C D : Type*} [Category* C] [Category* D]
    (T : C ⥤ D) {a b c : C} {d e f g h : D}
    (m : a ≅ b) (p : a ⟶ c) (q : b ⟶ c) (hm : m.hom ≫ q = p)
    (m₀ : a ≅ b) (he : m₀ = m)
    (i : d ≅ T.obj a) (j : e ≅ T.obj b) (t : T.obj c ⟶ h)
    (u : d ⟶ f) (v : e ⟶ g) (l : f ⟶ h) (n : g ⟶ h)
    (hi : T.map p ≫ t = (i.inv ≫ u) ≫ l)
    (hj : T.map q ≫ t = (j.inv ≫ v) ≫ n) :
    u ≫ l = (i ≪≫ T.mapIso m₀ ≪≫ j.symm).hom ≫ v ≫ n := by
  subst m₀
  rw [← cancel_epi i.inv]
  simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom, Category.assoc,
    Iso.inv_hom_id_assoc] at hi hj ⊢
  rw [← hi, ← hj, ← T.map_comp_assoc, hm]

end HodgeAtoms
