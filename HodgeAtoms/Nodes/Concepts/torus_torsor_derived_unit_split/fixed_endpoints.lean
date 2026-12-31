module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.Discrete.Basic
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.chart_change

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

/-- Transport a square of section-pair comparisons to the two given chart points. -/
theorem chart_lift_fixed_endpoints
    {P Z S B U V : Type*} [Category* P] [Category* Z] [Category* S] [Category* B]
    [Category* U] [Category* V] [IsDiscrete S]
    (z : Z ⥤ B) (e : S ⥤ B) (q : P ⥤ Z) (v : U ⥤ Z) (v' : V ⥤ Z)
    (L : P ⥤ CategoricalPullback z e) (θ : q ≅ L ⋙ CategoricalPullback.π₁ z e)
    (y : CategoricalPullback q v) (y' : CategoricalPullback q v')
    {p p' : P} {u : U} {u' : V}
    (hp : y.fst = p) (hp' : y'.fst = p') (hu : y.snd = u) (hu' : y'.snd = u')
    (c : v.obj u ≅ q.obj p) (c' : v'.obj u' ≅ q.obj p')
    (hc : c.hom = v.map (eqToHom hu.symm) ≫ y.iso.inv ≫ q.map (eqToHom hp))
    (hc' : c'.hom = v'.map (eqToHom hu'.symm) ≫ y'.iso.inv ≫ q.map (eqToHom hp'))
    (f : p ⟶ p') {d : Z} (b₀ : v.obj u ⟶ d)
    (h : HEq (q.map f ≫ c'.inv) (c.inv ≫ b₀))
    {s : S} {t : U} {t' : V} (b : v.obj t ⟶ v'.obj t')
    (hd : d = v'.obj t') (hb : HEq b₀ b)
    (i : e.obj s ≅ z.obj (v.obj t)) (i' : e.obj s ≅ z.obj (v'.obj t'))
    (hi : (⟨(L.obj y.fst).snd, y.snd,
      (z.mapIso (y.iso.symm ≪≫ θ.app y.fst) ≪≫ (L.obj y.fst).iso).symm⟩ :
      CategoricalPullback e (v ⋙ z)) = ⟨s, t, i⟩)
    (hi' : (⟨(L.obj y'.fst).snd, y'.snd,
      (z.mapIso (y'.iso.symm ≪≫ θ.app y'.fst) ≪≫ (L.obj y'.fst).iso).symm⟩ :
      CategoricalPullback e (v' ⋙ z)) = ⟨s, t', i'⟩) :
    i'.hom = i.hom ≫ z.map b := by
  subst p p' u u' d
  obtain ⟨hs, ht, he⟩ := CategoricalPullback.mk.inj hi
  obtain ⟨hs', ht', he'⟩ := CategoricalPullback.mk.inj hi'
  subst t t'
  have eb := eq_of_heq hb
  subst b₀
  simp only [eqToHom_refl, Functor.map_id, Category.id_comp, Category.comp_id] at hc hc'
  have ec : c = y.iso.symm := Iso.ext hc
  have ec' : c' = y'.iso.symm := Iso.ext hc'
  subst c c'
  have square := chart_point_of_lift_change z e q L θ y.iso y'.iso f b (eq_of_heq h)
  have transport {a a' : S} (ha : a = s) (ha' : a' = s) (g : a ⟶ a')
      (m : e.obj a ≅ z.obj (v.obj y.snd)) (m' : e.obj a' ≅ z.obj (v'.obj y'.snd))
      (hm : HEq m i) (hm' : HEq m' i')
      (hsq : e.map g ≫ m'.hom = m.hom ≫ z.map b) :
      i'.hom = i.hom ≫ z.map b := by
    subst a a'
    rw [eq_of_heq hm, eq_of_heq hm', Subsingleton.elim g (𝟙 s),
      Functor.map_id, Category.id_comp] at hsq
    exact hsq
  exact transport hs hs' (L.map f).snd _ _ he he' square

end HodgeAtoms.Stack
