module
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
public import Mathlib.CategoryTheory.Functor.Basic

public section
open CategoryTheory
namespace HodgeAtoms

/-- Transport orthogonality, detection of equality and the eigenvalue
identities to a chart. Only faithfulness on one endomorphism set is needed. -/
theorem bigJFixed_eigen_chart {D E : Type*} [Category* D] [Category* E]
    [Limits.HasZeroMorphisms D] [Limits.HasZeroMorphisms E] {B : Type*}
    (G : D ⥤ E) [G.PreservesZeroMorphisms] {W : D} {X : E}
    (hg : Function.Injective (G.map : (W ⟶ W) → (G.obj W ⟶ G.obj W)))
    (e : X ≅ G.obj W) (P : B → (X ⟶ X)) (Q : B → (W ⟶ W))
    (hp : ∀ b, P b ≫ e.hom = e.hom ≫ G.map (Q b))
    (ho : ∀ b c, b ≠ c → P b ≫ P c = 0)
    (hd : ∀ f g : X ⟶ X, (∀ b, f ≫ P b = g ≫ P b) → f = g)
    (α : X ⟶ X) (L : W ⟶ W) (hL : α ≫ e.hom = e.hom ≫ G.map L)
    (m : B → (X ⟶ X)) (s : B → (W ⟶ W))
    (hm : ∀ b, m b ≫ e.hom = e.hom ≫ G.map (s b))
    (he : ∀ b, P b ≫ α = P b ≫ m b) :
    (∀ b c, b ≠ c → Q b ≫ Q c = 0) ∧
    (∀ f g : W ⟶ W, (∀ b, f ≫ Q b = g ≫ Q b) → f = g) ∧
    (∀ b, Q b ≫ L = Q b ≫ s b) := by
  have comm (b) : e.inv ≫ P b = G.map (Q b) ≫ e.inv := by
    apply (cancel_mono e.hom).mp
    rw [Category.assoc, hp, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine ⟨?_, ?_, ?_⟩
  · intro b c h
    apply hg
    apply (cancel_epi e.hom).mp
    rw [G.map_comp, ← Category.assoc, ← hp, Category.assoc, ← hp,
      ← Category.assoc, ho b c h, G.map_zero, Limits.zero_comp, Limits.comp_zero]
  · intro f g h
    have eq : e.hom ≫ G.map f ≫ e.inv = e.hom ≫ G.map g ≫ e.inv := by
      apply hd
      intro b
      simp only [Category.assoc, comm]
      rw [← Category.assoc (G.map f), ← Category.assoc (G.map g),
        ← G.map_comp, ← G.map_comp, h]
    exact hg ((cancel_mono e.inv).mp ((cancel_epi e.hom).mp eq))
  · intro b
    apply hg
    apply (cancel_epi e.hom).mp
    rw [G.map_comp, G.map_comp, ← Category.assoc, ← hp, Category.assoc, ← hL,
      ← Category.assoc, he, Category.assoc, hm, ← Category.assoc, hp, Category.assoc]

end HodgeAtoms
