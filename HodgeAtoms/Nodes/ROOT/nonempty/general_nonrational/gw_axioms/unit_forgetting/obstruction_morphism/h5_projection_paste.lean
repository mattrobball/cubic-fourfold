module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import TauCeti.CategoryTheory.Monoidal.NaturalTransformation
import StacksFrontier.CategoryTheory.Adjunction.ProjectionFormulaMapComp
import StacksFrontier.CategoryTheory.Adjunction.ConjugateCompTransfer

public section

open CategoryTheory MonoidalCategory Functor.OplaxMonoidal

namespace HodgeAtoms.Stack

/-- The projection formula along a monoidal triangle, with an arbitrary map
to the intermediate direct image in the first factor. -/
theorem contractionProjection_paste
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    {L₁ : C ⥤ D} {L₂ : D ⥤ E} {L : C ⥤ E}
    [L₁.Monoidal] [L₂.Monoidal] [L.Monoidal]
    {q : D ⥤ C} {R : E ⥤ D} {p : E ⥤ C}
    (aq : L₁ ⊣ q) (a : L₂ ⊣ R) (ap : L ⊣ p)
    (m : L₁ ⋙ L₂ ≅ L) [m.hom.IsMonoidal]
    {H : D} {K : E} (b : H ⟶ R.obj K) (B : C) :
    let c := Adjunction.rightAdjointUniq ((aq.comp a).ofNatIsoLeft m) ap
    let γ := fun (X : D) => aq.homEquiv (q.obj X ⊗ B) (X ⊗ L₁.obj B)
      (δ L₁ (q.obj X) B ≫ (aq.counit.app X ⊗ₘ 𝟙 (L₁.obj B)))
    let γ' := ap.homEquiv (p.obj K ⊗ B) (K ⊗ L.obj B)
      (δ L (p.obj K) B ≫ (ap.counit.app K ⊗ₘ 𝟙 (L.obj B)))
    let π := fun (Z : D) => a.homEquiv (R.obj K ⊗ Z) (K ⊗ L₂.obj Z)
      (δ L₂ (R.obj K) Z ≫ (a.counit.app K ⊗ₘ 𝟙 (L₂.obj Z)))
    let t := fun (Z : D) => q.map (b ▷ Z) ≫ q.map (π Z) ≫ c.hom.app (K ⊗ L₂.obj Z)
    (∀ {Z Z' : D} (f : Z ⟶ Z'),
      q.map (H ◁ f) ≫ t Z' = t Z ≫ p.map (K ◁ L₂.map f)) ∧
    γ H ≫ t (L₁.obj B) ≫ p.map (K ◁ m.hom.app B) =
      ((q.map b ≫ c.hom.app K) ▷ B) ≫ γ' := by
  intro c γ γ' π t
  let α₁ : tensor C ⋙ L₁ ⟶ L₁.prod L₁ ⋙ tensor D :=
    { app := fun X => δ L₁ X.1 X.2
      naturality := fun _ _ f => (δ_natural L₁ f.1 f.2).symm }
  let α₂ : tensor D ⋙ L₂ ⟶ L₂.prod L₂ ⋙ tensor E :=
    { app := fun X => δ L₂ X.1 X.2
      naturality := fun _ _ f => (δ_natural L₂ f.1 f.2).symm }
  let α : tensor C ⋙ L ⟶ L.prod L ⋙ tensor E :=
    { app := fun X => δ L X.1 X.2
      naturality := fun _ _ f => (δ_natural L f.1 f.2).symm }
  constructor
  · intro Z Z' f
    have n := Stacks.CategoryTheory.adjunctionTensorMap_natural a (tensor D) (tensor E)
      α₂ (𝟙 K) f
    change (R.map (𝟙 K) ⊗ₘ f) ≫ π Z' = π Z ≫ R.map (𝟙 K ⊗ₘ L₂.map f) at n
    rw [R.map_id, id_tensorHom, id_tensorHom] at n
    have nc : q.map (R.map (K ◁ L₂.map f)) ≫ c.hom.app _ =
        c.hom.app _ ≫ p.map (K ◁ L₂.map f) := c.hom.naturality _
    dsimp only [t]
    rw [← q.map_comp_assoc, whisker_exchange, q.map_comp_assoc,
      ← q.map_comp_assoc (R.obj K ◁ f), n, q.map_comp_assoc, nc, Category.assoc, Category.assoc]
  · have n := Stacks.CategoryTheory.adjunctionTensorMap_natural aq (tensor C) (tensor D)
      α₁ b (𝟙 B)
    change (q.map b ⊗ₘ 𝟙 B) ≫ γ (R.obj K) = γ H ≫ q.map (b ⊗ₘ L₁.map (𝟙 B)) at n
    rw [L₁.map_id, tensorHom_id, tensorHom_id] at n
    have r := Stacks.CategoryTheory.adjunctionTensorMap_comp_ofNatIso aq a ap m c
      (tensor C) (tensor D) (tensor E) α₁ α₂ α
      (Stacks.CategoryTheory.eq_ofNatIsoRight_rightAdjointUniq _ ap).symm
      (fun P Q => by
        have h := (NatTrans.IsMonoidal.δ_comp_tensorHom_app m.hom P Q).symm
        rw [comp_δ, Category.assoc] at h
        exact h) K B
    change γ (R.obj K) ≫ q.map (π (L₁.obj B)) ≫ c.hom.app _ ≫
      p.map (𝟙 K ⊗ₘ m.hom.app B) = (c.hom.app K ⊗ₘ 𝟙 B) ≫ γ' at r
    rw [id_tensorHom, tensorHom_id] at r
    dsimp only [t]
    rw [Category.assoc, Category.assoc, comp_whiskerRight_assoc, ← r,
      ← Category.assoc (q.map b ▷ B), n, Category.assoc]

end HodgeAtoms.Stack
