module
public import Mathlib.CategoryTheory.NatIso
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic
public section
namespace HodgeAtoms.Stack.CotangentLocal
open CategoryTheory

/-- Cancellation of the atlas coherence equations on a square of points.
The represented source and base fibres are thin. -/
theorem cartesianAtlasCancelAt
    {X U Y V A B C D S : Type*}
    [Category* X] [Category* U] [Category* Y] [Category* V]
    [Category* A] [Category* B] [Category* C] [Category* D] [Category* S]
    [Quiver.IsThin X] [Quiver.IsThin A]
    (f : X ⥤ S) (u : U ⥤ S) (y : Y ⥤ S) (v : V ⥤ S)
    (a : A ⥤ S) (b : B ⥤ S) (c : C ⥤ S) (d : D ⥤ S)
    (i : U ⥤ X) (j : V ⥤ Y) (g : Y ⥤ X) (h : V ⥤ U)
    (I : B ⥤ A) (J : D ⥤ C) (G : C ⥤ A) (H : D ⥤ B)
    (ei : i ⋙ f ≅ u) (ej : j ⋙ y ≅ v) (eg : g ⋙ f ≅ y) (eh : h ⋙ u ≅ v)
    (eI : b ≅ I ⋙ a) (eJ : d ≅ J ⋙ c) (eG : c ≅ G ⋙ a) (eH : d ≅ H ⋙ b)
    {x₀ x₁ : X} {w₀ w₁ : A} {r : U} {s : Y} {t : V} {l : B} {m : C} {n : D}
    (sx : x₀ ⟶ x₁) (sw : w₀ ⟶ w₁)
    (si : x₀ ⟶ i.obj r) (sj : s ⟶ j.obj t) (sg : x₁ ⟶ g.obj s) (sh : r ⟶ h.obj t)
    (di : I.obj l ⟶ w₀) (dj : J.obj n ⟶ m) (dg : G.obj m ⟶ w₁) (dh : H.obj n ⟶ l)
    (rx : i.obj (h.obj t) ⟶ g.obj (j.obj t)) (rw : I.obj (H.obj n) ⟶ G.obj (J.obj n))
    (ax : f.obj x₀ ⟶ a.obj w₀) (ax' : f.obj x₁ ⟶ a.obj w₁)
    (ar : u.obj r ⟶ b.obj l) (as' : y.obj s ⟶ c.obj m) (at' : v.obj t ⟶ d.obj n)
    [IsIso si] [IsIso di] [IsIso sw]
    (hx : ax ≫ a.map sw = f.map sx ≫ ax')
    (he : ei.hom.app (h.obj t) ≫ eh.hom.app t =
      f.map rx ≫ eg.hom.app (j.obj t) ≫ ej.hom.app t)
    (hb : eH.hom.app n ≫ eI.hom.app (H.obj n) ≫ a.map rw =
      eJ.hom.app n ≫ eG.hom.app (J.obj n))
    (hi : f.map si ≫ ei.hom.app r ≫ ar ≫ eI.hom.app l ≫ a.map di = ax)
    (hj : y.map sj ≫ ej.hom.app t ≫ at' ≫ eJ.hom.app n ≫ c.map dj = as')
    (hg : f.map sg ≫ eg.hom.app s ≫ as' ≫ eG.hom.app m ≫ a.map dg = ax') :
    u.map sh ≫ eh.hom.app t ≫ at' ≫ eH.hom.app n ≫ b.map dh = ar := by
  have he₁ := ei.hom.naturality sh
  have he₂ := eg.hom.naturality sj
  have hb₁ := eI.hom.naturality dh
  have hb₂ := eG.hom.naturality dj
  simp only [Functor.comp_map] at he₁ he₂ hb₁ hb₂
  apply (cancel_epi (f.map si ≫ ei.hom.app r)).mp
  apply (cancel_mono (eI.hom.app l ≫ a.map di ≫ a.map sw)).mp
  simp only [Category.assoc]
  rw [reassoc_of% hi, hx, ← hg, ← hj]
  simp only [Category.assoc]
  rw [← reassoc_of% he₁, reassoc_of% he, reassoc_of% hb₁, ← reassoc_of% he₂,
    reassoc_of% hb₂]
  have hs : si ≫ i.map sh ≫ rx = sx ≫ sg ≫ g.map sj := Subsingleton.elim _ _
  have hw : I.map dh ≫ di ≫ sw = rw ≫ G.map dj ≫ dg := Subsingleton.elim _ _
  simp only [← Functor.map_comp, ← Functor.map_comp_assoc, hs, hw]
  simp only [Functor.map_comp, Category.assoc, reassoc_of% hb]

end HodgeAtoms.Stack.CotangentLocal
