module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.Discrete.Basic
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.fixed_endpoints

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

/-- Apply the section-pair comparison before identifying the represented
points, so no dependent rewrite of their images is needed. -/
theorem chart_change_of_section_points
    {P Z S B U V : Type*} [Category* P] [Category* Z] [Category* S] [Category* B]
    [Category* U] [Category* V] [IsDiscrete S]
    (z : Z ⥤ B) (e : S ⥤ B) (q : P ⥤ Z) (v : U ⥤ Z) (v' : V ⥤ Z)
    (L : P ⥤ CategoricalPullback z e) (θ : q ≅ L ⋙ CategoricalPullback.π₁ z e)
    {X X' : Type*} (y : X → CategoricalPullback q v) (y' : X' → CategoricalPullback q v')
    (p : X → P) (p' : X' → P) (u : X → U) (u' : X' → V)
    (c : ∀ x, v.obj (u x) ≅ q.obj (p x)) (c' : ∀ x, v'.obj (u' x) ≅ q.obj (p' x))
    (hc : ∀ x, ∃ (h : (y x).snd = u x) (k : (y x).fst = p x),
      (c x).hom = v.map (eqToHom h.symm) ≫ (y x).iso.inv ≫ q.map (eqToHom k))
    (hc' : ∀ x, ∃ (h : (y' x).snd = u' x) (k : (y' x).fst = p' x),
      (c' x).hom = v'.map (eqToHom h.symm) ≫ (y' x).iso.inv ≫ q.map (eqToHom k))
    (g : U → V) (a : ∀ t, v.obj t ≅ v'.obj (g t))
    {x : X} {x' x'' : X'} (hx : x' = x'') (f : p x ⟶ p' x'')
    (h : HEq (q.map f ≫ (c' x'').inv) ((c x).inv ≫ (a (u x)).hom))
    {s : S} {t : U} {t' : V} (ht : u x = t) (ht' : g t = t')
    (i : e.obj s ≅ z.obj (v.obj t)) (i' : e.obj s ≅ z.obj (v'.obj t'))
    (hi : (⟨(L.obj (y x).fst).snd, (y x).snd,
      (z.mapIso ((y x).iso.symm ≪≫ θ.app (y x).fst) ≪≫ (L.obj (y x).fst).iso).symm⟩ :
      CategoricalPullback e (v ⋙ z)) = ⟨s, t, i⟩)
    (hi' : (⟨(L.obj (y' x').fst).snd, (y' x').snd,
      (z.mapIso ((y' x').iso.symm ≪≫ θ.app (y' x').fst) ≪≫ (L.obj (y' x').fst).iso).symm⟩ :
      CategoricalPullback e (v' ⋙ z)) = ⟨s, t', i'⟩) :
    i'.hom = i.hom ≫ z.map ((a t).hom ≫ v'.map (eqToHom ht')) := by
  subst x'' t' t
  obtain ⟨hu, hp, he⟩ := hc x
  obtain ⟨hu', hp', he'⟩ := hc' x'
  rw [eqToHom_refl, Functor.map_id, Category.comp_id]
  exact chart_lift_fixed_endpoints z e q v v' L θ (y x) (y' x') hp hp' hu hu'
    (c x) (c' x') he he' f (a (u x)).hom h (a (u x)).hom rfl (HEq.refl _) i i' hi hi'

end HodgeAtoms.Stack
