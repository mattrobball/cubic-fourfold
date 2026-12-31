module

public import Mathlib.CategoryTheory.Retract
public import Mathlib.CategoryTheory.Abelian.Basic

/-!
# Endomorphisms read through an isomorphism of functors

Diagram chases for the pullback of an idempotent that commutes with an endomorphism.
-/

public section

open CategoryTheory Limits

namespace HodgeAtoms

/-- If the family `W (Q (e i))` detects equality of endomorphisms of `W (Q M)`, then the family
`J (e i)` detects equality of endomorphisms of `J M`, when `J` followed by a faithful functor is `Q`
followed by `W`. -/
theorem endomorphism_eq_of_detection {A B C D I : Type*} [Category* A] [Category* B] [Category* C]
    [Category* D] {J : A ⥤ B} (P : B ⥤ C) [P.Faithful] {Q : A ⥤ D} {W : D ⥤ C}
    (σ : J ⋙ P ≅ Q ⋙ W) {M : A} (e : I → (M ⟶ M))
    (hd : ∀ f g : W.obj (Q.obj M) ⟶ W.obj (Q.obj M),
      (∀ i, f ≫ W.map (Q.map (e i)) = g ≫ W.map (Q.map (e i))) → f = g)
    {f g : J.obj M ⟶ J.obj M} (h : ∀ i, f ≫ J.map (e i) = g ≫ J.map (e i)) : f = g := by
  apply P.map_injective
  have hn (i : I) : σ.hom.app M ≫ W.map (Q.map (e i)) = P.map (J.map (e i)) ≫ σ.hom.app M :=
    (σ.hom.naturality (e i)).symm
  have h' := hd (σ.inv.app M ≫ P.map f ≫ σ.hom.app M) (σ.inv.app M ≫ P.map g ≫ σ.hom.app M)
    fun i => by
      rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, hn i,
        ← P.map_comp_assoc, ← P.map_comp_assoc, h i]
  have h'' := (cancel_epi (σ.inv.app M)).mp h'
  exact (cancel_mono (σ.hom.app M)).mp h''

/-- An endomorphism commuting with `v` still commutes with the transport of `v`. -/
theorem restricted_endomorphism_comm {A B : Type*} [Category* A] [Category* B] {G₁ G₂ : A ⥤ B}
    (e : G₁ ≅ G₂) {M : A} (f : M ⟶ M) (v : G₂.obj M ⟶ G₂.obj M)
    (h : G₂.map f ≫ v = v ≫ G₂.map f) :
    G₁.map f ≫ e.hom.app M ≫ v ≫ e.inv.app M = (e.hom.app M ≫ v ≫ e.inv.app M) ≫ G₁.map f := by
  rw [Category.assoc, Category.assoc, ← e.inv.naturality f, ← reassoc_of% h,
    e.hom.naturality_assoc f]

/-- Transport along `ε` of an endomorphism `b` that commutes with `v` and on which `v` acts as `m`. -/
theorem conjugate_comm_and_action {B C : Type*} [Category* B] [Category* C] (P : B ⥤ C) {M N : B}
    (ε : M ≅ N) (b : N ⟶ N) (α m' : P.obj M ⟶ P.obj M) (v m : P.obj N ⟶ P.obj N)
    (hα : α ≫ P.map ε.hom = P.map ε.hom ≫ v) (hm : m' ≫ P.map ε.hom = P.map ε.hom ≫ m)
    (hc : P.map b ≫ v = v ≫ P.map b) (hb : P.map b ≫ v = P.map b ≫ m) :
    P.map (ε.hom ≫ b ≫ ε.inv) ≫ α = α ≫ P.map (ε.hom ≫ b ≫ ε.inv) ∧
      P.map (ε.hom ≫ b ≫ ε.inv) ≫ α = P.map (ε.hom ≫ b ≫ ε.inv) ≫ m' := by
  have hi : P.map ε.hom ≫ P.map ε.inv = 𝟙 _ := by rw [← P.map_comp, ε.hom_inv_id, P.map_id]
  have hi' : P.map ε.inv ≫ P.map ε.hom = 𝟙 _ := by rw [← P.map_comp, ε.inv_hom_id, P.map_id]
  have key (x : P.obj M ⟶ P.obj M) (y : P.obj N ⟶ P.obj N)
      (h : x ≫ P.map ε.hom = P.map ε.hom ≫ y) : P.map ε.inv ≫ x = y ≫ P.map ε.inv := by
    rw [← Category.comp_id x, ← hi, reassoc_of% h, reassoc_of% hi']
  simp only [P.map_comp, Category.assoc]
  refine ⟨?_, ?_⟩
  · rw [key α v hα, reassoc_of% hc, reassoc_of% hα]
  · rw [key α v hα, key m' m hm, reassoc_of% hb]

/-- The image of an idempotent is a retract. -/
theorem exists_imageRetract {A : Type*} [Category* A] [Abelian A] {M : A} (e : M ⟶ M)
    (h : e ≫ e = e) : ∃ s : Retract (image e) M, s.i = image.ι e ∧ s.r ≫ s.i = e := by
  refine ⟨⟨image.ι e, factorThruImage e, ?_⟩, rfl, image.fac e⟩
  rw [← cancel_mono (image.ι e), ← cancel_epi (factorThruImage e), Category.assoc, image.fac,
    image.fac_assoc, Category.id_comp, image.fac, h]

end HodgeAtoms
