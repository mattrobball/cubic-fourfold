module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Preadditive.Basic

public section
open CategoryTheory CategoryTheory.Preadditive
namespace HodgeAtoms

/-- An intertwining isomorphism transports both an invariant section
and a factorization of its complementary projector. -/
theorem bigJFixed_conjugate_factor {C : Type*} [Category C] [Preadditive C] {X Y Z : C}
    (E : X ≅ Y) (d : X ⟶ Z) [Epi d] (φ : X ⟶ X) (Φ : Y ⟶ Y)
    (hE : φ ≫ E.hom = E.hom ≫ Φ) (hd : φ ≫ d = d)
    (lift : ∀ D : Y ⟶ Z, Epi D → Φ ≫ D = D → ∃ s : Z ⟶ Y, s ≫ D = 𝟙 _ ∧ s ≫ Φ = s)
    (fac : ∀ D : Y ⟶ Z, Epi D → Φ ≫ D = D → ∀ s : Z ⟶ Y, s ≫ D = 𝟙 _ → s ≫ Φ = s →
      ∃ k, 𝟙 _ - D ≫ s = k ≫ (Φ - 𝟙 _)) :
    ∃ l : Z ⟶ X, l ≫ d = 𝟙 _ ∧ l ≫ φ = l ∧ ∃ k, 𝟙 _ - d ≫ l = k ≫ (φ - 𝟙 _) := by
  have hv : Φ ≫ E.inv = E.inv ≫ φ := by
    rw [← cancel_epi E.hom, E.hom_inv_id_assoc, ← Category.assoc, ← hE, Category.assoc,
      E.hom_inv_id, Category.comp_id]
  have hD : Φ ≫ E.inv ≫ d = E.inv ≫ d := by rw [← Category.assoc, hv, Category.assoc, hd]
  obtain ⟨s,hs,h⟩ := lift (E.inv ≫ d) inferInstance hD
  obtain ⟨k,hk⟩ := fac (E.inv ≫ d) inferInstance hD s hs h
  refine ⟨s ≫ E.inv, by rw [Category.assoc,hs], by rw [Category.assoc, ← hv, ← Category.assoc, h],
    E.hom ≫ k ≫ E.inv, ?_⟩
  have eq := congrArg (fun a => E.hom ≫ a ≫ E.inv) hk
  simpa only [comp_sub, sub_comp, Category.assoc, Category.id_comp, Category.comp_id,
    E.hom_inv_id_assoc, E.hom_inv_id, hv] using eq

end HodgeAtoms
