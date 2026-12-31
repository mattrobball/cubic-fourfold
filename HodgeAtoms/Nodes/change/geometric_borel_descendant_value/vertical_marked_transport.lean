module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Grothendieck

public section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v w z
set_option backward.isDefEq.respectTransparency false

/-- Transfer unique lifts to a pointwise marked family when the
pointwise comparison can be made natural over the base. -/
theorem markedDiagramLiftTransport {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (B : D ⥤ C) (π : E ⥤ C) (L R : D ⥤ E) (X : D → E)
    (h : ∀ x, L.obj x = X x) (χ : ∀ x, π.obj (X x) ≅ B.obj x)
    (hb : ∀ {x y} (f : x ⟶ y),
      π.map (eqToHom (h x).symm ≫ L.map f ≫ eqToHom (h y)) ≫ (χ y).hom =
        (χ x).hom ≫ B.map f)
    (r : ∀ x, π.obj (R.obj x) = B.obj x)
    (hp : ∀ x, ∃ e : X x ≅ R.obj x, π.map e.hom = (χ x).hom ≫ eqToHom (r x).symm)
    (hn : ∀ p : L ⋙ π ≅ B,
      (∀ x, ∃ e : L.obj x ≅ R.obj x, π.map e.hom = p.hom.app x ≫ eqToHom (r x).symm) →
      ∃ e : L ≅ R, ∀ x, π.map (e.hom.app x) = p.hom.app x ≫ eqToHom (r x).symm)
    {x y : D} {I : Type*} (f : I → (x ⟶ y)) (b : B.obj x ⟶ B.obj y)
    (hl : ∀ g : X x ⟶ X y, π.map g ≫ (χ y).hom = (χ x).hom ≫ b →
      ∃! i, eqToHom (h x).symm ≫ L.map (f i) ≫ eqToHom (h y) = g)
    (g : R.obj x ⟶ R.obj y) (hg : π.map g ≫ eqToHom (r y) = eqToHom (r x) ≫ b) :
    ∃! i, R.map (f i) = g := by
  have hx : X = L.obj := funext fun a => (h a).symm
  subst X
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hb hl
  let p : L ⋙ π ≅ B := NatIso.ofComponents χ (fun f => hb f)
  obtain ⟨e,he⟩ := hn p hp
  have hv (a : D) : π.map (e.hom.app a) ≫ eqToHom (r a) = (χ a).hom := by
    rw [he, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rfl
  let k := e.hom.app x ≫ g ≫ e.inv.app y
  have hk : π.map k ≫ (χ y).hom = (χ x).hom ≫ b := by
    unfold k
    rw [Functor.map_comp, Functor.map_comp, ← hv y, ← hv x, Category.assoc,
      Category.assoc, ← Category.assoc (π.map (e.inv.app y)), ← π.map_comp,
      e.inv_hom_id_app, π.map_id, Category.id_comp, hg, Category.assoc]
  have hh (i : I) : L.map (f i) = k ↔ R.map (f i) = g := by
    unfold k
    rw [← cancel_mono (e.hom.app y), e.hom.naturality, Category.assoc, Category.assoc,
      e.inv_hom_id_app, Category.comp_id, cancel_epi]
  obtain ⟨i,hi,hu⟩ := hl k hk
  exact ⟨i,(hh i).mp hi,fun j hj => hu j ((hh j).mpr hj)⟩

end HodgeAtoms
