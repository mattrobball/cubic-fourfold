module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Adjunction.Mates
import StacksFrontier.CategoryTheory.Adjunction.TransposeConjugate
import StacksFrontier.CategoryTheory.Sites.Modules.Localization.InverseImageComparison

public section
open CategoryTheory
namespace HodgeAtoms.Stack

/-- Transpose a factorization after identifying the two direct images.
The extra maps allow degree identifications on both target complexes. -/
theorem affineObstruction_pullback_restrict
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {F : C ⥤ D} {G : D ⥤ E} {L : C ⥤ E}
    {R : D ⥤ C} {S : E ⥤ D} {T : E ⥤ C}
    (a : F ⊣ R) (b : G ⊣ S) (c : L ⊣ T) (e : T ≅ S ⋙ R) :
    ∃ i : L ≅ F ⋙ G, ∀ {X : C} {Y Z : D} {V W : E}
      (k : X ⟶ T.obj V) (u : X ⟶ R.obj Y) (v : Z ⟶ S.obj W) (p : V ⟶ W) (q : Y ⟶ Z),
      k ≫ T.map p ≫ e.hom.app W = u ≫ R.map (q ≫ v) →
      (c.homEquiv X V).symm k ≫ p =
        i.hom.app X ≫ G.map ((a.homEquiv X Y).symm u ≫ q) ≫ (b.homEquiv Z W).symm v := by
  let i := (conjugateIsoEquiv (a.comp b) c).symm e.symm
  have hi : conjugateEquiv (a.comp b) c i.hom = e.inv := by
    dsimp only [i]
    rw [conjugateIsoEquiv_symm_apply_hom, Equiv.apply_symm_apply]
    rfl
  refine ⟨i, ?_⟩
  intro X Y Z V W k u v p q h
  have hk : k ≫ T.map p = (u ≫ R.map (q ≫ v)) ≫ e.inv.app W := by
    rw [← h, Category.assoc, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  rw [← c.homEquiv_naturality_right_symm, hk, ← hi,
    Stacks.CategoryTheory.homEquiv_symm_conjugateEquiv (a.comp b) c i.hom (X := X) (Y := W) (u ≫ R.map (q ≫ v)),
    Stacks.CategoryTheory.Adjunction.comp_homEquiv_symm_comp a b u (q ≫ v),
    b.homEquiv_naturality_left_symm, G.map_comp, Category.assoc]

end HodgeAtoms.Stack
