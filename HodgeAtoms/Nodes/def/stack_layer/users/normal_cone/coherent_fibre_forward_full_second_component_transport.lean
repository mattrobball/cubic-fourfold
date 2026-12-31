module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Functor.Category
public import Mathlib.CategoryTheory.Iso

public section

open CategoryTheory

namespace HodgeAtoms.Stack

/-- A pointwise transport lemma for the second-component square. -/
@[blueprint "coherent_fibre_forward_full_second_component_transport"]
theorem coherentFibreForwardFullSecondComponentTransport
    {V T Z : Type*} [Category V] [Category T] [Category Z]
    (b : V ⥤ Z) (t : T ⥤ Z)
    {C₁ C₂ : Z} {W₁ W₂ V₁ V₂ : V} {T₁ T₂ B₁ B₂ : T}
    (e₁ : C₁ ⟶ b.obj W₁) (e₁Inv : b.obj W₁ ⟶ C₁) (e₂ : C₂ ⟶ b.obj W₂)
    (i₁ : W₁ ⟶ V₁) (i₁Inv : V₁ ⟶ W₁) (m : W₁ ⟶ W₂) (i₂ : W₂ ⟶ V₂)
    (σ₁ : T₁ ≅ B₁) (σ₂ : T₂ ≅ B₂)
    (iso₁ : b.obj V₁ ⟶ t.obj B₁) (iso₂ : b.obj V₂ ⟶ t.obj B₂)
    (u : C₁ ⟶ C₂) (v : T₁ ⟶ T₂)
    (hE₁ : e₁Inv ≫ e₁ = 𝟙 (b.obj W₁))
    (hInv : i₁Inv ≫ i₁ = 𝟙 V₁)
    (hNat : u ≫ e₂ = e₁ ≫ b.map m)
    (hCompat :
      u ≫ (e₂ ≫ b.map i₂) ≫ iso₂ ≫ t.map σ₂.inv =
        ((e₁ ≫ b.map i₁) ≫ iso₁ ≫ t.map σ₁.inv) ≫ t.map v) :
    b.map (i₁Inv ≫ m ≫ i₂) ≫ iso₂ =
      iso₁ ≫ t.map (σ₁.inv ≫ v ≫ σ₂.hom) := by
  have hu : u ≫ (e₂ ≫ b.map i₂) = e₁ ≫ b.map (m ≫ i₂) := by
    rw [← Category.assoc, hNat, Category.assoc, ← b.map_comp]
  have hA : e₁ ≫ b.map (m ≫ i₂) ≫ iso₂ ≫ t.map σ₂.inv
      = ((e₁ ≫ b.map i₁) ≫ iso₁ ≫ t.map σ₁.inv) ≫ t.map v := by
    have h2 := hCompat
    simp only [Category.assoc] at h2
    have h3 := congrArg (fun X => X ≫ (iso₂ ≫ t.map σ₂.inv)) hu
    simp only [Category.assoc] at h3
    simpa only [Category.assoc] using h3.symm.trans h2
  have hB : b.map (m ≫ i₂) ≫ iso₂ ≫ t.map σ₂.inv
      = b.map i₁ ≫ iso₁ ≫ t.map σ₁.inv ≫ t.map v := by
    have hpre := congrArg (fun X => e₁Inv ≫ X) hA
    simp only [← Category.assoc, hE₁, Category.id_comp] at hpre
    simpa only [Category.assoc] using hpre
  have hC : b.map (i₁Inv ≫ (m ≫ i₂)) ≫ iso₂ ≫ t.map σ₂.inv
      = iso₁ ≫ t.map σ₁.inv ≫ t.map v := by
    have hpre := congrArg (fun X => b.map i₁Inv ≫ X) hB
    simp only [← Category.assoc] at hpre
    rw [← b.map_comp, ← b.map_comp, hInv, b.map_id, Category.id_comp] at hpre
    simpa only [Category.assoc] using hpre
  have hD : b.map (i₁Inv ≫ (m ≫ i₂)) ≫ iso₂
      = iso₁ ≫ t.map (σ₁.inv ≫ v ≫ σ₂.hom) := by
    have hpost := congrArg (fun X => X ≫ t.map σ₂.hom) hC
    simp only [Category.assoc, ← t.map_comp] at hpost
    rw [σ₂.inv_hom_id, t.map_id, Category.comp_id] at hpost
    simpa only [Category.assoc] using hpost
  simpa only [Category.assoc] using hD

end HodgeAtoms.Stack
