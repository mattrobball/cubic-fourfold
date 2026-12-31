module

public import HodgeAtoms.Nodes.«def».stack_layer.bicategorical_colimit
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-! # Uniqueness of bicolimits -/

public section

open CategoryTheory
open scoped Bicategory

namespace HodgeAtoms

/-- Any two cocone-compatible 1-morphisms from a bicolimit cocone to a target cocone are
related by a unique cocone-compatible 2-isomorphism. -/
theorem bicolimit_iso_unique {J : Type*} [Category J] {B : Type*} [Bicategory B]
    {D : LocallyDiscrete J ⥤ᵖ B} {X Y : B}
    {p : BicategoricalCocone D X} (hp : p.IsBicolimit)
    (q : BicategoricalCocone D Y) {f g : X ⟶ Y}
    (ef : ∀ i, p.leg i ≫ f ≅ q.leg i)
    (hef : ∀ (i j : J) (a : i ⟶ j),
      (p.compare a).hom ▷ f ≫ (ef i).hom =
        (α_ (D.map ⟨a⟩) (p.leg j) f).hom ≫
          D.map ⟨a⟩ ◁ (ef j).hom ≫ (q.compare a).hom)
    (eg : ∀ i, p.leg i ≫ g ≅ q.leg i)
    (heg : ∀ (i j : J) (a : i ⟶ j),
      (p.compare a).hom ▷ g ≫ (eg i).hom =
        (α_ (D.map ⟨a⟩) (p.leg j) g).hom ≫
          D.map ⟨a⟩ ◁ (eg j).hom ≫ (q.compare a).hom) :
    ∃! θ : f ≅ g, ∀ i, p.leg i ◁ θ.hom = (ef i).hom ≫ (eg i).inv := by
  have hcompat :
      ∀ {f₁ f₂ : X ⟶ Y}
        (e₁ : ∀ i, p.leg i ≫ f₁ ≅ q.leg i)
        (he₁ : ∀ (i j : J) (a : i ⟶ j),
          (p.compare a).hom ▷ f₁ ≫ (e₁ i).hom =
            (α_ (D.map ⟨a⟩) (p.leg j) f₁).hom ≫
              D.map ⟨a⟩ ◁ (e₁ j).hom ≫ (q.compare a).hom)
        (e₂ : ∀ i, p.leg i ≫ f₂ ≅ q.leg i)
        (he₂ : ∀ (i j : J) (a : i ⟶ j),
          (p.compare a).hom ▷ f₂ ≫ (e₂ i).hom =
            (α_ (D.map ⟨a⟩) (p.leg j) f₂).hom ≫
              D.map ⟨a⟩ ◁ (e₂ j).hom ≫ (q.compare a).hom)
        (i j : J) (a : i ⟶ j),
        (p.compare a).hom ▷ f₁ ≫ ((e₁ i).hom ≫ (e₂ i).inv) =
          (α_ (D.map ⟨a⟩) (p.leg j) f₁).hom ≫ D.map ⟨a⟩ ◁ ((e₁ j).hom ≫ (e₂ j).inv) ≫
            (α_ (D.map ⟨a⟩) (p.leg j) f₂).inv ≫ (p.compare a).hom ▷ f₂ := by
    intro f₁ f₂ e₁ he₁ e₂ he₂ i j a
    have hinv : (q.compare a).hom ≫ (e₂ i).inv =
        D.map ⟨a⟩ ◁ (e₂ j).inv ≫ (α_ (D.map ⟨a⟩) (p.leg j) f₂).inv ≫
          (p.compare a).hom ▷ f₂ := by
      rw [Iso.comp_inv_eq]
      have hstep := congrArg
        (fun t => D.map ⟨a⟩ ◁ (e₂ j).inv ≫ (α_ (D.map ⟨a⟩) (p.leg j) f₂).inv ≫ t)
        (he₂ i j a)
      simpa [Category.assoc, ← Bicategory.whiskerLeft_comp] using hstep.symm
    calc
      (p.compare a).hom ▷ f₁ ≫ ((e₁ i).hom ≫ (e₂ i).inv)
          = ((p.compare a).hom ▷ f₁ ≫ (e₁ i).hom) ≫ (e₂ i).inv := by rw [Category.assoc]
      _ = ((α_ (D.map ⟨a⟩) (p.leg j) f₁).hom ≫
            D.map ⟨a⟩ ◁ (e₁ j).hom ≫ (q.compare a).hom) ≫ (e₂ i).inv := by rw [he₁]
      _ = (α_ (D.map ⟨a⟩) (p.leg j) f₁).hom ≫ D.map ⟨a⟩ ◁ (e₁ j).hom ≫
            ((q.compare a).hom ≫ (e₂ i).inv) := by simp only [Category.assoc]
      _ = (α_ (D.map ⟨a⟩) (p.leg j) f₁).hom ≫ D.map ⟨a⟩ ◁ (e₁ j).hom ≫
            D.map ⟨a⟩ ◁ (e₂ j).inv ≫ (α_ (D.map ⟨a⟩) (p.leg j) f₂).inv ≫
              (p.compare a).hom ▷ f₂ := by rw [hinv]
      _ = (α_ (D.map ⟨a⟩) (p.leg j) f₁).hom ≫ D.map ⟨a⟩ ◁ ((e₁ j).hom ≫ (e₂ j).inv) ≫
            (α_ (D.map ⟨a⟩) (p.leg j) f₂).inv ≫ (p.compare a).hom ▷ f₂ := by
          simp only [Bicategory.whiskerLeft_comp, Category.assoc]
  obtain ⟨θhom, hθhom, hθhom_uniq⟩ :=
    hp.2 Y f g (fun i => (ef i).hom ≫ (eg i).inv) (hcompat ef hef eg heg)
  obtain ⟨θinv, hθinv, _⟩ :=
    hp.2 Y g f (fun i => (eg i).hom ≫ (ef i).inv) (hcompat eg heg ef hef)
  have hid_hom : ∀ (h : X ⟶ Y),
      ∀ (i j : J) (a : i ⟶ j),
        (p.compare a).hom ▷ h ≫ 𝟙 (p.leg i ≫ h) =
          (α_ (D.map ⟨a⟩) (p.leg j) h).hom ≫ D.map ⟨a⟩ ◁ 𝟙 (p.leg j ≫ h) ≫
            (α_ (D.map ⟨a⟩) (p.leg j) h).inv ≫ (p.compare a).hom ▷ h := by
    intro h i j a
    simp
  have hhom_inv : θhom ≫ θinv = 𝟙 f := by
    obtain ⟨_, _, huniq⟩ := hp.2 Y f f (fun i => 𝟙 (p.leg i ≫ f)) (hid_hom f)
    have h1 : θhom ≫ θinv = _ := huniq (θhom ≫ θinv) (fun i => by
      rw [Bicategory.whiskerLeft_comp, hθhom, hθinv]
      simp)
    have h2 : 𝟙 f = _ := huniq (𝟙 f) (fun i => by simp)
    exact h1.trans h2.symm
  have hinv_hom : θinv ≫ θhom = 𝟙 g := by
    obtain ⟨_, _, huniq⟩ := hp.2 Y g g (fun i => 𝟙 (p.leg i ≫ g)) (hid_hom g)
    have h1 : θinv ≫ θhom = _ := huniq (θinv ≫ θhom) (fun i => by
      rw [Bicategory.whiskerLeft_comp, hθinv, hθhom]
      simp)
    have h2 : 𝟙 g = _ := huniq (𝟙 g) (fun i => by simp)
    exact h1.trans h2.symm
  refine ⟨⟨θhom, θinv, hhom_inv, hinv_hom⟩, hθhom, ?_⟩
  intro θ' hθ'
  exact Iso.ext (hθhom_uniq θ'.hom hθ')

/-- Composition of two cocone-compatible 1-morphisms is cocone-compatible. -/
theorem bicolimit_comp_compat {J : Type*} [Category J] {B : Type*} [Bicategory B]
    {D : LocallyDiscrete J ⥤ᵖ B} {X₁ X₂ Y : B}
    (p₁ : BicategoricalCocone D X₁) (p₂ : BicategoricalCocone D X₂)
    (q : BicategoricalCocone D Y) {φ : X₁ ⟶ X₂} {ψ : X₂ ⟶ Y}
    (eφ : ∀ i, p₁.leg i ≫ φ ≅ p₂.leg i)
    (heφ : ∀ (i j : J) (a : i ⟶ j),
      (p₁.compare a).hom ▷ φ ≫ (eφ i).hom =
        (α_ (D.map ⟨a⟩) (p₁.leg j) φ).hom ≫
          D.map ⟨a⟩ ◁ (eφ j).hom ≫ (p₂.compare a).hom)
    (eψ : ∀ i, p₂.leg i ≫ ψ ≅ q.leg i)
    (heψ : ∀ (i j : J) (a : i ⟶ j),
      (p₂.compare a).hom ▷ ψ ≫ (eψ i).hom =
        (α_ (D.map ⟨a⟩) (p₂.leg j) ψ).hom ≫
          D.map ⟨a⟩ ◁ (eψ j).hom ≫ (q.compare a).hom) :
    ∀ (i j : J) (a : i ⟶ j),
      (p₁.compare a).hom ▷ (φ ≫ ψ) ≫
          ((α_ (p₁.leg i) φ ψ).symm ≪≫ Bicategory.whiskerRightIso (eφ i) ψ ≪≫ eψ i).hom =
        (α_ (D.map ⟨a⟩) (p₁.leg j) (φ ≫ ψ)).hom ≫
          D.map ⟨a⟩ ◁
            ((α_ (p₁.leg j) φ ψ).symm ≪≫ Bicategory.whiskerRightIso (eφ j) ψ ≪≫ eψ j).hom ≫
          (q.compare a).hom := by
  intro i j a
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  rw [← Category.assoc ((p₁.compare a).hom ▷ (φ ≫ ψ)),
    Bicategory.associator_inv_naturality_left, Category.assoc]
  rw [← Category.assoc (((p₁.compare a).hom ▷ φ) ▷ ψ), ← Bicategory.comp_whiskerRight, heφ i j a]
  simp only [Bicategory.comp_whiskerRight, Category.assoc]
  rw [heψ i j a]
  simp only [Bicategory.whiskerLeft_comp, Category.assoc]
  rw [← Category.assoc ((D.map ⟨a⟩ ◁ (eφ j).hom) ▷ ψ),
    Bicategory.associator_naturality_middle, Category.assoc]
  have hpent :
      (α_ (D.map ⟨a⟩ ≫ p₁.leg j) φ ψ).inv ≫
        (α_ (D.map ⟨a⟩) (p₁.leg j) φ).hom ▷ ψ ≫
          (α_ (D.map ⟨a⟩) (p₁.leg j ≫ φ) ψ).hom =
      (α_ (D.map ⟨a⟩) (p₁.leg j) (φ ≫ ψ)).hom ≫ D.map ⟨a⟩ ◁ (α_ (p₁.leg j) φ ψ).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc]
    have hp := Bicategory.pentagon (D.map ⟨a⟩) (p₁.leg j) φ ψ
    calc
      (α_ (D.map ⟨a⟩) (p₁.leg j) φ).hom ▷ ψ ≫ (α_ (D.map ⟨a⟩) (p₁.leg j ≫ φ) ψ).hom
          = ((α_ (D.map ⟨a⟩) (p₁.leg j) φ).hom ▷ ψ ≫
              (α_ (D.map ⟨a⟩) (p₁.leg j ≫ φ) ψ).hom ≫
              D.map ⟨a⟩ ◁ (α_ (p₁.leg j) φ ψ).hom) ≫
              D.map ⟨a⟩ ◁ (α_ (p₁.leg j) φ ψ).inv := by
            simp
      _ = ((α_ (D.map ⟨a⟩ ≫ p₁.leg j) φ ψ).hom ≫
            (α_ (D.map ⟨a⟩) (p₁.leg j) (φ ≫ ψ)).hom) ≫
            D.map ⟨a⟩ ◁ (α_ (p₁.leg j) φ ψ).inv := by rw [hp]
      _ = (α_ (D.map ⟨a⟩ ≫ p₁.leg j) φ ψ).hom ≫
            (α_ (D.map ⟨a⟩) (p₁.leg j) (φ ≫ ψ)).hom ≫
            D.map ⟨a⟩ ◁ (α_ (p₁.leg j) φ ψ).inv := by rw [Category.assoc]
    rw [Category.assoc]
  simp only [← Category.assoc]
  congr 3
  simpa only [Category.assoc] using hpent

/-- Any two bicolimit cocones on the same diagram have adjoint-equivalent apices via a
cocone-compatible equivalence. -/
theorem bicolimit_equiv_of_isBicolimit {J : Type*} [Category J]
    {B : Type*} [Bicategory B] {D : LocallyDiscrete J ⥤ᵖ B} {X₁ X₂ : B}
    {p₁ : BicategoricalCocone D X₁} {p₂ : BicategoricalCocone D X₂}
    (hp₁ : p₁.IsBicolimit) (hp₂ : p₂.IsBicolimit) :
    ∃ (E : Bicategory.Equivalence X₁ X₂) (e : ∀ i, p₁.leg i ≫ E.hom ≅ p₂.leg i),
      ∀ (i j : J) (a : i ⟶ j),
        (p₁.compare a).hom ▷ E.hom ≫ (e i).hom =
          (α_ (D.map ⟨a⟩) (p₁.leg j) E.hom).hom ≫
            D.map ⟨a⟩ ◁ (e j).hom ≫ (p₂.compare a).hom := by
  obtain ⟨φ, eφ, heφ⟩ := hp₁.1 X₂ p₂
  obtain ⟨ψ, eψ, heψ⟩ := hp₂.1 X₁ p₁
  have hid₁ : ∀ (i j : J) (a : i ⟶ j),
      (p₁.compare a).hom ▷ 𝟙 X₁ ≫ (ρ_ (p₁.leg i)).hom =
        (α_ (D.map ⟨a⟩) (p₁.leg j) (𝟙 X₁)).hom ≫
          D.map ⟨a⟩ ◁ (ρ_ (p₁.leg j)).hom ≫ (p₁.compare a).hom := by
    intro i j a
    rw [Bicategory.rightUnitor_naturality, Bicategory.rightUnitor_comp, Category.assoc]
  have hid₂ : ∀ (i j : J) (a : i ⟶ j),
      (p₂.compare a).hom ▷ 𝟙 X₂ ≫ (ρ_ (p₂.leg i)).hom =
        (α_ (D.map ⟨a⟩) (p₂.leg j) (𝟙 X₂)).hom ≫
          D.map ⟨a⟩ ◁ (ρ_ (p₂.leg j)).hom ≫ (p₂.compare a).hom := by
    intro i j a
    rw [Bicategory.rightUnitor_naturality, Bicategory.rightUnitor_comp, Category.assoc]
  obtain ⟨unit, _, _⟩ := bicolimit_iso_unique hp₁ p₁
    (fun i => ρ_ (p₁.leg i)) hid₁
    (fun i => (α_ (p₁.leg i) φ ψ).symm ≪≫ Bicategory.whiskerRightIso (eφ i) ψ ≪≫ eψ i)
    (bicolimit_comp_compat p₁ p₂ p₁ eφ heφ eψ heψ)
  obtain ⟨counit, _, _⟩ := bicolimit_iso_unique hp₂ p₂
    (fun i => (α_ (p₂.leg i) ψ φ).symm ≪≫ Bicategory.whiskerRightIso (eψ i) φ ≪≫ eφ i)
    (bicolimit_comp_compat p₂ p₁ p₂ eψ heψ eφ heφ)
    (fun i => ρ_ (p₂.leg i)) hid₂
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit unit counit, eφ, heφ⟩

end HodgeAtoms
