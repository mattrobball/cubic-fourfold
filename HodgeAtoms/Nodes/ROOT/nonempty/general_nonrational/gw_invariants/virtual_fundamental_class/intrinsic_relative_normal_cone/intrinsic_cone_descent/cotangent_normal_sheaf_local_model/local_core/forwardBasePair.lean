module

public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.NatIso

public section
open CategoryTheory
namespace HodgeAtoms.Stack.CotangentLocal

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

/-- An arrow transported along an equality of composite functors commutes with
the corresponding natural isomorphism. -/
theorem forwardBase_transport {N : Type u₁} [Category.{v₁} N] {X : Type u₂} [Category.{v₂} X]
    {D : Type u₃} [Category.{v₃} D] {P : Type u₄} [Category.{v₄} P]
    {n : N ⥤ P} {r : P ⥤ D} {π : N ⥤ X} {b : X ⥤ D} (h : n ⋙ r = π ⋙ b)
    {a a' : N} (δ : π.obj a ⟶ π.obj a') :
    (eqToHom (Functor.congr_obj h a) ≫ b.map δ ≫ eqToHom (Functor.congr_obj h a').symm) ≫
      (eqToIso h).hom.app a' = (eqToIso h).hom.app a ≫ b.map δ := by
  simp [eqToHom_app]

/-- Naturality of the comparison with the chart point under a change of chart. -/
theorem forwardBase_point {X : Type u₁} [Category.{v₁} X] {D : Type u₂} [Category.{v₂} D]
    {b C : X ⥤ D} (j : b ≅ C) {l l' wv wu : X} {A A' : D}
    (E : A ⟶ b.obj l) (E' : A' ⟶ b.obj l') (δ : l ⟶ l') (Δ : A ⟶ A')
    (hΔ : Δ ≫ E' = E ≫ b.map δ) (r : wv ⟶ wu) (p : l ⟶ wu) (p' : l' ⟶ wv)
    (hp : p = δ ≫ p' ≫ r) :
    E ≫ b.map p ≫ j.hom.app wu = Δ ≫ (E' ≫ b.map p' ≫ j.hom.app wv) ≫ C.map r := by
  have hn := j.hom.naturality r
  rw [Category.assoc, Category.assoc, ← hn, reassoc_of% hΔ, hp]
  simp only [Functor.map_comp, Category.assoc]

/-- The underlying maps of two compatible identifications agree when both are
read through the same projection. -/
theorem forwardBase_scheme {X : Type u₁} [Category.{v₁} X] {D : Type u₂} [Category.{v₂} D]
    {S : Type u₃} [Category.{v₃} S] {b : X ⥤ D} {B : D ⥤ S} {p : X ⥤ S} (θ : b ⋙ B ≅ p)
    {l l' : X} {A A' T T' : D} (α : A ⟶ T) (αi : T ⟶ A) (hα : α ≫ αi = 𝟙 A)
    (β : A' ⟶ T') (βi : T' ⟶ A') (hβ : β ≫ βi = 𝟙 A')
    (E : A ⟶ b.obj l) (E' : A' ⟶ b.obj l') (δ : l ⟶ l') (Δ : A ⟶ A')
    (hΔ : Δ ≫ E' = E ≫ b.map δ) (M : B.obj T ⟶ p.obj l) (M' : B.obj T' ⟶ p.obj l') [Mono M']
    (h1 : B.map αi ≫ B.map E ≫ θ.hom.app l = M)
    (h2 : B.map βi ≫ B.map E' ≫ θ.hom.app l' = M')
    (γ : B.obj T ⟶ B.obj T') (hγ : γ ≫ M' = M ≫ p.map δ) :
    B.map α ≫ γ = B.map Δ ≫ B.map β := by
  have hn : B.map (b.map δ) ≫ θ.hom.app l' = θ.hom.app l ≫ p.map δ := θ.hom.naturality δ
  rw [← cancel_mono M', Category.assoc, hγ, ← h1, Category.assoc, ← h2]
  simp only [Category.assoc]
  rw [← B.map_comp_assoc α, hα, B.map_id, Category.id_comp, ← B.map_comp_assoc β, hβ, B.map_id,
    Category.id_comp, ← B.map_comp_assoc Δ, hΔ, B.map_comp, Category.assoc, hn]

end HodgeAtoms.Stack.CotangentLocal
