module

public import Mathlib.AlgebraicGeometry.Scheme

public noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- Lift an isomorphism of projected functors when it is vertical on tests
and both coordinates agree on those tests. -/
theorem iso_of_section_coordinates {A B Y : Type*} [Category* A] [Category* B] [Category* Y]
    (Q : B ⥤ Y) [Q.Faithful] (U : Y ⥤ Scheme.{0})
    (d : ∀ b, Γ(U.obj (Q.obj b), ⊤))
    (hd : ∀ {b b'} (f : Q.obj b ⟶ Q.obj b'),
      (U.map f).appTop (d b') = d b ↔ ∃ g : b ⟶ b', Q.map g = f)
    (L R : A ⥤ B) (i : L ⋙ Q ≅ R ⋙ Q)
    (T : A ⥤ Scheme.{0}) (c : ∀ a, Γ(T.obj a, ⊤))
    (l : ∀ a, U.obj (Q.obj (L.obj a)) = T.obj a)
    (r : ∀ a, U.obj (Q.obj (R.obj a)) = T.obj a)
    (hl : ∀ a, l a ▸ d (L.obj a) = c a)
    (hr : ∀ a, r a ▸ d (R.obj a) = c a)
    (hi : ∀ a, U.map (i.hom.app a) = eqToHom ((l a).trans (r a).symm)) :
    ∃ j : L ≅ R, ∀ a, Q.map (j.hom.app a) = i.hom.app a := by
  have aux : ∀ {X Y Z : Scheme.{0}} (e : X = Z) (f : Y = Z)
      (x : Γ(X, ⊤)) (y : Γ(Y, ⊤)) (z : Γ(Z, ⊤)),
      e ▸ x = z → f ▸ y = z → (eqToHom (e.trans f.symm)).appTop y = x := by
    intro X Y Z e f x y z
    subst X Y
    intro hx hy
    rw [eqToHom_refl, Scheme.Hom.id_appTop, ConcreteCategory.id_apply]
    exact hy.trans hx.symm
  have lift (a : A) : ∃ e : L.obj a ≅ R.obj a, Q.map e.hom = i.hom.app a := by
    obtain ⟨f,hf⟩ := (hd (b := L.obj a) (b' := R.obj a) (i.hom.app a)).mp
      (by rw [hi]; exact aux _ _ _ _ _ (hl a) (hr a))
    obtain ⟨g,hg⟩ := (hd (b := R.obj a) (b' := L.obj a) (i.inv.app a)).mp (by
      have hinv : U.map (i.inv.app a) = eqToHom ((r a).trans (l a).symm) := by
        apply (cancel_epi (U.map (i.hom.app a))).mp
        rw [← U.map_comp, i.hom_inv_id_app, U.map_id, hi, eqToHom_trans, eqToHom_refl]
      rw [hinv]
      exact aux _ _ _ _ _ (hr a) (hl a)
      )
    refine ⟨⟨f,g,Q.map_injective ?_,Q.map_injective ?_⟩,hf⟩
    · rw [Q.map_comp, hf, hg, Q.map_id, i.hom_inv_id_app]; rfl
    · rw [Q.map_comp, hg, hf, Q.map_id, i.inv_hom_id_app]; rfl
  choose e he using lift
  refine ⟨NatIso.ofComponents e ?_, he⟩
  intro a b f
  apply Q.map_injective
  rw [Q.map_comp,Q.map_comp,he,he]
  exact i.hom.naturality f

end HodgeAtoms.Stack
