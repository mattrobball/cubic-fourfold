module
public import Mathlib.CategoryTheory.Groupoid.Basic

public section
open CategoryTheory
namespace HodgeAtoms.Stack

/-- A pointwise criterion for a Cartesian square of families of sections. -/
theorem bigJFixed_point_square {U V Q M C : Type*}
    [Category* U] [Category* V] [Category* Q] [Category* M] [Category* C] [IsGroupoid M]
    (l : U ⥤ V) (p : U ⥤ Q) (q : V ⥤ M) (x : Q ⥤ M) (e : l ⋙ q ≅ p ⋙ x)
    (K : M ⥤ C) (S : C)
    (a : ∀ u, S ⟶ K.obj (x.obj (p.obj u))) (b : ∀ v, S ⟶ K.obj (q.obj v))
    (ha : ∀ u u' (g : p.obj u ⟶ p.obj u'), a u ≫ K.map (x.map g) = a u' →
      ∃! f : u ⟶ u', p.map f = g)
    (hb : ∀ v v' (g : q.obj v ⟶ q.obj v'), b v ≫ K.map g = b v' →
      ∃! f : v ⟶ v', q.map f = g)
    (na : ∀ {u u'} (f : u ⟶ u'), a u ≫ K.map (x.map (p.map f)) = a u')
    (nb : ∀ {v v'} (f : v ⟶ v'), b v ≫ K.map (q.map f) = b v')
    (he : ∀ u, b (l.obj u) ≫ K.map (e.hom.app u) = a u)
    (hs : ∀ v z (t : q.obj v ⟶ x.obj z), ∃ (u : U) (g : p.obj u ⟶ z),
      a u ≫ K.map (x.map g) = b v ≫ K.map t) :
    (∀ u u' (f g : u ⟶ u'), l.map f = l.map g → p.map f = p.map g → f = g) ∧
    (∀ u u' (i : l.obj u ⟶ l.obj u') (j : p.obj u ⟶ p.obj u'),
      q.map i ≫ e.hom.app u' = e.hom.app u ≫ x.map j →
      ∃ f : u ⟶ u', l.map f = i ∧ p.map f = j) ∧
    (∀ v z (t : q.obj v ⟶ x.obj z), ∃ (u : U) (f : l.obj u ⟶ v) (g : p.obj u ⟶ z),
      q.map f ≫ t = e.hom.app u ≫ x.map g) := by
  refine ⟨fun u u' f g _ h => (ha u u' _ (na g)).unique h rfl, ?_, ?_⟩
  · intro u u' i j hij
    have hj : a u ≫ K.map (x.map j) = a u' := by
      rw [← he, Category.assoc, ← K.map_comp, ← hij, K.map_comp, ← Category.assoc, nb, he]
    obtain ⟨f, hf, _⟩ := ha u u' j hj
    refine ⟨f, (hb _ _ _ (nb i)).unique ?_ rfl, hf⟩
    apply (cancel_mono (e.hom.app u')).mp
    exact (e.hom.naturality f).trans ((congrArg (fun k => e.hom.app u ≫ x.map k) hf).trans hij.symm)
  · intro v z t
    obtain ⟨u, g, hg⟩ := hs v z t
    have h : b (l.obj u) ≫ K.map (e.hom.app u ≫ x.map g ≫ inv t) = b v := by
      rw [K.map_comp, ← Category.assoc, he, K.map_comp, ← Category.assoc, hg,
        Category.assoc, ← K.map_comp, IsIso.hom_inv_id, K.map_id, Category.comp_id]
    obtain ⟨f, hf, _⟩ := hb _ _ _ h
    exact ⟨u, f, g, by simp [hf]⟩
end HodgeAtoms.Stack
