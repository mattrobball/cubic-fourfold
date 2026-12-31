module

public import Mathlib.CategoryTheory.Whiskering

public section
open CategoryTheory
namespace HodgeAtoms.Stack.CotangentLocal

/-- Paste the derived pullback triangle with the chart comparisons on a
cochain representative. Here r and s compare the two slice restrictions
with their cochain models, while i and j identify ordinary pullbacks
with the two chart models. -/
theorem chartRestriction_paste {A B C E : Type*}
    [Category* A] [Category* B] [Category* C] [Category* E]
    (F : A ⥤ B) (T : A ⥤ C) (L : C ⥤ E) (S : B ⥤ E)
    (σ : T ⋙ L ≅ F ⋙ S)
    {X X₀ : A} {Y Y₀ Y₁ : B} {P P₀ P₁ : C} {Q Q₀ Q₁ Q₂ Q₃ : E}
    (a : P ≅ T.obj X) (b : Q ≅ S.obj Y) (g : Q ≅ L.obj P) (δ : F.obj X ≅ Y)
    (r : X ≅ X₀) (s : Y ≅ Y₀) (t : T.obj X₀ ≅ P₁) (v : S.obj Y₀ ≅ Q₁)
    (f : F.obj X₀ ≅ Y₁) (w : S.obj Y₁ ≅ Q₂) (u : Y₁ ⟶ Y₀)
    (d : P ⟶ P₀) (i : P₀ ⟶ P₁) (d' : Q ⟶ Q₀) (j : Q₀ ⟶ Q₁)
    (l : L.obj P₁ ⟶ Q₃) (k : Q₃ ⟶ Q₂) (m : L.obj P₀ ⟶ Q₀)
    (ha : a.hom ≫ T.map r.hom ≫ t.hom = d ≫ i)
    (hb : b.hom ≫ S.map s.hom ≫ v.hom = d' ≫ j)
    (hδ : δ.hom ≫ s.hom = F.map r.hom ≫ f.hom ≫ u)
    (hσ : L.map t.hom ≫ l ≫ k = σ.hom.app X₀ ≫ S.map f.hom ≫ w.hom)
    (hg : g.hom ≫ L.map d ≫ m = d')
    (ho : L.map i ≫ l ≫ k ≫ w.inv ≫ S.map u ≫ v.hom = m ≫ j) :
    g.hom ≫ L.map a.hom ≫ σ.hom.app X ≫ S.map δ.hom = b.hom := by
  have hn := σ.hom.naturality r.hom
  simp only [Functor.comp_map] at hn
  apply (cancel_mono (S.map s.hom ≫ v.hom)).mp
  simp only [Category.assoc]
  rw [hb, ← S.map_comp_assoc, hδ, S.map_comp, S.map_comp, Category.assoc,
    Category.assoc, ← reassoc_of% hn, ← w.hom_inv_id_assoc (S.map u ≫ v.hom), ← reassoc_of% hσ, ← L.map_comp_assoc,
    ← L.map_comp_assoc, Category.assoc a.hom, ha,
    L.map_comp, Category.assoc, ho, ← reassoc_of% hg]

end HodgeAtoms.Stack.CotangentLocal
