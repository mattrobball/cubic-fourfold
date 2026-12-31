module

public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Mathlib.CategoryTheory.Equivalence

public noncomputable section
open CategoryTheory
namespace HodgeAtoms.Stack.CotangentLocal

/-- Identify the total category of a chart pullback with a costructured
arrow category, retaining both the first leg and the actual chart arrow. -/
theorem chartCostructuredEquivalence
    {A N U X : Type*} [Category* A] [Category* N] [Category* U] [Category* X]
    (L : A ⥤ N) (R : A ⥤ U) (p : N ⥤ X) (u : U ⥤ X)
    (γ : L ⋙ p ≅ R ⋙ u)
    (inj : ∀ {x y} (f g : x ⟶ y), L.map f = L.map g → R.map f = R.map g → f = g)
    (full : ∀ x y (g : L.obj x ⟶ L.obj y) (k : R.obj x ⟶ R.obj y),
      p.map g ≫ γ.hom.app y = γ.hom.app x ≫ u.map k →
      ∃ h : x ⟶ y, L.map h = g ∧ R.map h = k)
    (ess : ∀ c t (e : u.obj t ≅ p.obj c), ∃ x, ∃ (a : L.obj x ≅ c) (b : R.obj x ≅ t),
      γ.hom.app x ≫ u.map b.hom ≫ e.hom = p.map a.hom)
    (W : X) (w : ∀ t, u.obj t ⟶ W)
    (nat : ∀ {t s} (f : t ⟶ s), u.map f ≫ w s = w t)
    (faith : ∀ {t s} (f g : t ⟶ s), u.map f = u.map g → f = g)
    (lift : ∀ t s (g : u.obj t ⟶ u.obj s), g ≫ w s = w t → ∃ k : t ⟶ s, u.map k = g)
    (cover : ∀ x (g : x ⟶ W), ∃ t, ∃ (e : u.obj t ≅ x), e.hom ≫ g = w t) :
    ∃ E : A ⥤ CostructuredArrow p W, E.IsEquivalence ∧
      E ⋙ CostructuredArrow.proj p W = L ∧
      ∀ x, E.obj x = CostructuredArrow.mk (γ.hom.app x ≫ w (R.obj x) :
        p.obj (L.obj x) ⟶ W) := by
  have sq {x y} (f : x ⟶ y) :
      p.map (L.map f) ≫ γ.hom.app y = γ.hom.app x ≫ u.map (R.map f) :=
    γ.hom.naturality f
  let E : A ⥤ CostructuredArrow p W :=
    { obj := fun x => CostructuredArrow.mk (γ.hom.app x ≫ w (R.obj x) :
        p.obj (L.obj x) ⟶ W)
      map := fun {x y} f => CostructuredArrow.homMk (L.map f) (by
        change p.map (L.map f) ≫ γ.hom.app y ≫ w _ = γ.hom.app x ≫ w _
        rw [← Category.assoc, sq, Category.assoc, nat])
      map_id := fun x => CostructuredArrow.hom_ext _ _ (L.map_id x)
      map_comp := fun f g => CostructuredArrow.hom_ext _ _ (L.map_comp f g) }
  refine ⟨E, ?_, rfl, fun _ => rfl⟩
  have : E.Faithful := ⟨by
    intro x y f g e
    have h : L.map f = L.map g := congrArg (fun z => z.left) e
    apply inj f g h
    apply faith
    rw [← cancel_epi (γ.hom.app x), ← sq, ← sq, h]⟩
  have : E.Full := ⟨by
    intro x y f
    have h : p.map f.left ≫ γ.hom.app y ≫ w (R.obj y) =
        γ.hom.app x ≫ w (R.obj x) := CostructuredArrow.w f
    obtain ⟨k, hk⟩ := lift (R.obj x) (R.obj y)
      (γ.inv.app x ≫ p.map f.left ≫ γ.hom.app y) (by
        rw [Category.assoc, Category.assoc, h, Iso.inv_hom_id_app_assoc])
    obtain ⟨m, hm, _⟩ := full x y f.left k (by rw [hk, Iso.hom_inv_id_app_assoc])
    exact ⟨m, CostructuredArrow.hom_ext _ _ hm⟩⟩
  have : E.EssSurj := ⟨by
    intro z
    obtain ⟨t, e, he⟩ := cover _ z.hom
    obtain ⟨x, a, b, ha⟩ := ess z.left t e
    refine ⟨x, ⟨CostructuredArrow.isoMk a ?_⟩⟩
    change p.map a.hom ≫ z.hom = γ.hom.app x ≫ w (R.obj x)
    rw [← ha, Category.assoc, Category.assoc, he, nat]⟩
  exact { }

end HodgeAtoms.Stack.CotangentLocal
