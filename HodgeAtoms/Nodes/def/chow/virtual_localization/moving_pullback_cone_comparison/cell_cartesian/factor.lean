module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.Functor.FullyFaithful

public section

open CategoryTheory

namespace HodgeAtoms

universe v₁ v₂ v₃ v₄ v₅ u₁ u₂ u₃ u₄ u₅ w

variable {Z : Type u₁} [Category.{v₁} Z] {P : Type u₂} [Category.{v₂} P]
  {Q : Type u₃} [Category.{v₃} Q] {R : Type u₄} [Category.{v₄} R] {B : Type u₅} [Category.{v₅} B]

/-- Let `J` be a functor which, through a fully faithful functor `E`, is isomorphic to a functor
`Φ` lying over the functor `τ` from the base to a category of torsors. Suppose that arrows between
values of `Φ` over arrows from the base have unique lifts, and that a family `t` of automorphisms
of `J z` has torsor components which correct every map to a torsor of the base to one coming from
the base, in a unique way. Then every arrow from `J z` to `J z'` is uniquely the composite of one
automorphism of the family and the image of an arrow. -/
theorem existsUnique_label_comp (J : Z ⥤ P) (E : P ⥤ Q) [E.Full] [E.Faithful] (W : Q ⥤ R)
    (r : R ⥤ B) (b : P ⥤ B) (hE : E ⋙ W ⋙ r = b) (τ : B ⥤ R) (hτ : τ ⋙ r = 𝟭 B)
    (Φ : Z ⥤ Q) (hΦ : Φ ⋙ W = (J ⋙ b) ⋙ τ) (θ : J ⋙ E ≅ Φ)
    (hθ : ∀ x, ∃ h, r.map (W.map (θ.hom.app x)) = eqToHom h)
    (lift : ∀ {z z' : Z} (n : Φ.obj z ⟶ Φ.obj z') (g : b.obj (J.obj z) ⟶ b.obj (J.obj z')),
      W.map n ≫ eqToHom (Functor.congr_obj hΦ z') = eqToHom (Functor.congr_obj hΦ z) ≫ τ.map g →
        ∃! h : z ⟶ z', b.map (J.map h) = g ∧ Φ.map h = n)
    {z z' : Z} {Γ : Type w} (t : Γ → (J.obj z ⟶ J.obj z)) (ht : ∀ g, IsIso (t g))
    (hbt : ∀ g, b.map (t g) = 𝟙 _)
    (torsor : ∀ a c : W.obj (E.obj (J.obj z)) ⟶ τ.obj (b.obj (J.obj z')), r.map a = r.map c →
      ∃! g, W.map (E.map (t g)) ≫ a = c)
    (K : J.obj z ⟶ J.obj z') :
    ∃! v : Γ × (z ⟶ z'), t v.1 ≫ J.map v.2 = K := by
  let i (x : Z) : W.obj (E.obj (J.obj x)) ⟶ τ.obj (b.obj (J.obj x)) :=
    W.map (θ.hom.app x) ≫ eqToHom (Functor.congr_obj hΦ x)
  have hi (x : Z) : ∃ h, r.map (i x) = eqToHom h := by
    obtain ⟨h, hh⟩ := hθ x
    refine ⟨h.trans (congrArg r.obj (Functor.congr_obj hΦ x)), ?_⟩
    simp only [i, Functor.map_comp, hh, eqToHom_map, eqToHom_trans]
  have hr {x y : P} (k : x ⟶ y) : r.map (W.map (E.map k)) =
      eqToHom (Functor.congr_obj hE x) ≫ b.map k ≫ eqToHom (Functor.congr_obj hE y).symm :=
    Functor.congr_hom hE k
  have hrτ {x y : B} (k : x ⟶ y) : r.map (τ.map k) =
      eqToHom (Functor.congr_obj hτ x) ≫ k ≫ eqToHom (Functor.congr_obj hτ y).symm :=
    Functor.congr_hom hτ k
  have base : r.map (i z ≫ τ.map (b.map K)) = r.map (W.map (E.map K) ≫ i z') := by
    obtain ⟨h, hh⟩ := hi z
    obtain ⟨h', hh'⟩ := hi z'
    have e₁ : r.map (i z ≫ τ.map (b.map K)) = r.map (i z) ≫ r.map (τ.map (b.map K)) :=
      r.map_comp (i z) (τ.map (b.map K))
    have e₂ : r.map (W.map (E.map K) ≫ i z') = r.map (W.map (E.map K)) ≫ r.map (i z') :=
      r.map_comp (W.map (E.map K)) (i z')
    rw [e₁, e₂, hh, hh', hr, hrτ]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  have nat {x y : Z} (h : x ⟶ y) :
      W.map (E.map (J.map h)) ≫ i y = i x ≫ τ.map (b.map (J.map h)) := by
    have h₁ : W.map (Φ.map h) ≫ eqToHom (Functor.congr_obj hΦ y) =
        eqToHom (Functor.congr_obj hΦ x) ≫ τ.map (b.map (J.map h)) := by
      have h₂ : W.map (Φ.map h) = eqToHom (Functor.congr_obj hΦ x) ≫
          τ.map (b.map (J.map h)) ≫ eqToHom (Functor.congr_obj hΦ y).symm :=
        Functor.congr_hom hΦ h
      rw [h₂]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    have h₃ : E.map (J.map h) ≫ θ.hom.app y = θ.hom.app x ≫ Φ.map h := θ.hom.naturality h
    simp only [i, Category.assoc]
    rw [← h₁, ← Category.assoc, ← Functor.map_comp, h₃, Functor.map_comp, Category.assoc]
  obtain ⟨g, hg, hg'⟩ := torsor _ _ base
  let n : Φ.obj z ⟶ Φ.obj z' := θ.inv.app z ≫ E.map (inv (t g) ≫ K) ≫ θ.hom.app z'
  have cancel : W.map (θ.inv.app z) ≫ W.map (θ.hom.app z) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  have ht' : W.map (E.map (inv (t g))) ≫ W.map (E.map (t g)) = 𝟙 _ := by
    rw [← Functor.map_comp, ← Functor.map_comp, IsIso.inv_hom_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  have hn : W.map n ≫ eqToHom (Functor.congr_obj hΦ z') =
      eqToHom (Functor.congr_obj hΦ z) ≫ τ.map (b.map K) := by
    have h₁ : W.map n ≫ eqToHom (Functor.congr_obj hΦ z') =
        W.map (θ.inv.app z) ≫ W.map (E.map (inv (t g))) ≫ W.map (E.map K) ≫ i z' := by
      simp only [n, i, Functor.map_comp, Category.assoc]
    rw [h₁, ← hg, ← Category.assoc (W.map (E.map (inv (t g)))), ht', Category.id_comp]
    simp only [i, ← Category.assoc]
    rw [cancel, Category.id_comp]
  obtain ⟨h, ⟨hb, hh⟩, huniq⟩ := lift n (b.map K) hn
  refine ⟨(g, h), ?_, ?_⟩
  · have h₁ : E.map (J.map h) = E.map (inv (t g) ≫ K) := by
      have h₂ : E.map (J.map h) ≫ θ.hom.app z' = θ.hom.app z ≫ Φ.map h := θ.hom.naturality h
      rw [← cancel_mono (θ.hom.app z'), h₂, hh]
      exact (θ.hom_inv_id_app_assoc z _)
    change t g ≫ J.map h = K
    rw [E.map_injective h₁, IsIso.hom_inv_id_assoc]
  · rintro ⟨g', h'⟩ hv
    change t g' ≫ J.map h' = K at hv
    have hk : b.map K = b.map (J.map h') := by
      rw [← hv, Functor.map_comp, hbt, Category.id_comp]
    have eg : g' = g := by
      refine hg' g' ?_
      change _ ≫ i z ≫ _ = _
      rw [hk, ← nat h', ← hv, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
    subst eg
    have eh : h' = h := by
      refine huniq h' ⟨hk.symm, ?_⟩
      have h₂ : E.map (J.map h') ≫ θ.hom.app z' = θ.hom.app z ≫ Φ.map h' := θ.hom.naturality h'
      have h₃ : inv (t g') ≫ K = J.map h' := by rw [← hv, IsIso.inv_hom_id_assoc]
      simp only [n]
      rw [h₃, h₂]
      exact (θ.inv_hom_id_app_assoc z _).symm
    rw [eh]

end HodgeAtoms
