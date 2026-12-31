module

public import Mathlib.CategoryTheory.Retract
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Direct summands under a left adjoint functor
-/

public section

open CategoryTheory Limits

namespace HodgeAtoms

/-- Two maps out of the image of a direct sum under a left adjoint functor agree when they agree on
the images of the summands. -/
theorem map_hom_ext_of_sigma_desc {A B J : Type*} [Category* A] [Category* B] (F : A ⥤ B)
    [F.IsLeftAdjoint] {V : J → A} {_ : HasCoproduct V} {K : A} (i : ∀ x, V x ⟶ K)
    (hi : IsIso (Sigma.desc i)) {M : B} {g g' : F.obj K ⟶ M}
    (h : ∀ x, F.map (i x) ≫ g = F.map (i x) ≫ g') : g = g' := by
  apply ((Adjunction.ofIsLeftAdjoint F).homEquiv K M).injective
  rw [← cancel_epi (Sigma.desc i)]
  refine Sigma.hom_ext _ _ fun x => ?_
  rw [Sigma.ι_desc_assoc, Sigma.ι_desc_assoc, ← Adjunction.homEquiv_naturality_left,
    ← Adjunction.homEquiv_naturality_left, h x]

/-- If a functor and an isomorphism `K' ≅ F K` match the idempotents of two retracts, the retract of
`K'` is the image of the retract of `K`, compatibly with the inclusions. -/
theorem exists_retract_iso_of_idempotent {A B : Type*} [Category* A] [Category* B] (F : A ⥤ B)
    {V K : A} {M K' : B} (s : Retract V K) (t : Retract M K') (ε : K' ≅ F.obj K)
    (h : (t.r ≫ t.i) ≫ ε.hom = ε.hom ≫ F.map (s.r ≫ s.i)) :
    ∃ κ : M ≅ F.obj V, κ.hom ≫ F.map s.i = t.i ≫ ε.hom := by
  have h₁ : t.i ≫ ε.hom ≫ F.map s.r ≫ F.map s.i = t.i ≫ ε.hom := by
    rw [← F.map_comp, ← h, Category.assoc, t.retract_assoc]
  have hs : F.map s.i ≫ F.map s.r = 𝟙 _ := by rw [← F.map_comp, s.retract, F.map_id]
  have h₂ : F.map s.i ≫ ε.inv ≫ t.r ≫ t.i = F.map s.i ≫ ε.inv := by
    have h' : ε.inv ≫ t.r ≫ t.i = F.map (s.r ≫ s.i) ≫ ε.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, h]
    rw [h', F.map_comp, Category.assoc, reassoc_of% hs]
  refine ⟨⟨t.i ≫ ε.hom ≫ F.map s.r, F.map s.i ≫ ε.inv ≫ t.r, ?_, ?_⟩, ?_⟩
  · have h₃ := congrArg (· ≫ ε.inv ≫ t.r) h₁
    simp only [Category.assoc] at h₃ ⊢
    rw [h₃, Iso.hom_inv_id_assoc, t.retract]
  · have h₃ := congrArg (· ≫ ε.hom ≫ F.map s.r) h₂
    simp only [Category.assoc] at h₃ ⊢
    rw [h₃, Iso.inv_hom_id_assoc, hs]
  · simp only [Category.assoc]
    exact h₁

/-- Let `ε : N ≅ M` carry the endomorphism `α` of `P N` to `v`, and `t'` to `t`. If `v` and `t` agree
on the image of a map to `M`, then `α` and `t'` agree on the image of the map followed by the inverse
of `ε`. -/
theorem comp_eq_of_conjugate {A B : Type*} [Category* A] [Category* B] (P : A ⥤ B) {J M N : A}
    (ε : N ≅ M) (g : J ⟶ M) (α t' : P.obj N ⟶ P.obj N) (v t : P.obj M ⟶ P.obj M)
    (hα : α ≫ P.map ε.hom = P.map ε.hom ≫ v) (ht : t' ≫ P.map ε.hom = P.map ε.hom ≫ t)
    (hg : P.map g ≫ v = P.map g ≫ t) :
    P.map (g ≫ ε.inv) ≫ α = P.map (g ≫ ε.inv) ≫ t' := by
  have hi : P.map ε.hom ≫ P.map ε.inv = 𝟙 _ := by rw [← P.map_comp, ε.hom_inv_id, P.map_id]
  have hi' : P.map ε.inv ≫ P.map ε.hom = 𝟙 _ := by rw [← P.map_comp, ε.inv_hom_id, P.map_id]
  have key (x : P.obj N ⟶ P.obj N) (y : P.obj M ⟶ P.obj M)
      (h : x ≫ P.map ε.hom = P.map ε.hom ≫ y) : P.map ε.inv ≫ x = y ≫ P.map ε.inv := by
    rw [← Category.comp_id x, ← hi, reassoc_of% h, reassoc_of% hi']
  rw [P.map_comp, Category.assoc, Category.assoc, key α v hα, key t' t ht, reassoc_of% hg]

/-- If two endomorphisms agree on the image of an endomorphism `e`, they agree on the image of every
map that `e` fixes. -/
theorem comp_eq_of_absorb {A B : Type*} [Category* A] [Category* B] (P : A ⥤ B) {J K : A}
    (i : J ⟶ K) (e : K ⟶ K) (α m : P.obj K ⟶ P.obj K) (h : P.map e ≫ α = P.map e ≫ m)
    (he : i ≫ e = i) : P.map i ≫ α = P.map i ≫ m := by
  rw [← he, P.map_comp, Category.assoc, Category.assoc, h]

/-- If an endomorphism `e` of `K` and one `e'` of `N ≅ L K` are both the identity, or both zero, on a
map `i` and on its image, then `e'` read on `L K` agrees with the image of `e` on the image of `i`. -/
theorem conjugate_projector_on_summand {A B : Type*} [Category* A] [Category* B]
    [HasZeroMorphisms A] [HasZeroMorphisms B] (L : A ⥤ B) {J K : A} {N : B} (ε : N ≅ L.obj K)
    (i : J ⟶ K) (e : K ⟶ K) (e' : N ⟶ N) {p : Prop} [Decidable p]
    (hV : i ≫ e = if p then i else 0)
    (hW : (L.map i ≫ ε.inv) ≫ e' = if p then L.map i ≫ ε.inv else 0)
    (h0 : L.map (0 : J ⟶ K) = 0) :
    L.map i ≫ (ε.inv ≫ e' ≫ ε.hom) = L.map i ≫ L.map e := by
  have h := congrArg (· ≫ ε.hom) hW
  rw [← L.map_comp, hV]
  by_cases hp : p
  · simpa [hp] using h
  · simpa [hp, h0] using h

end HodgeAtoms
