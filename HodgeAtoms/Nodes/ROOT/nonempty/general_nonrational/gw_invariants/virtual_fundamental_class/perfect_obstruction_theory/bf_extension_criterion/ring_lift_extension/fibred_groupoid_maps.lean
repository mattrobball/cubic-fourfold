module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.CategoryTheory.Sites.InheritedTopology.Stack
import StacksFrontier.CategoryTheory.Sites.Stack.SquareCocone

public section

open CategoryTheory
open Stacks.CategoryTheory

namespace HodgeAtoms

universe v₁ v₂ u₁ u₂

variable {𝒞 : Type u₁} [Category.{v₁} 𝒞] {𝒳 : Type u₂} [Category.{v₂} 𝒳] {p : 𝒳 ⥤ 𝒞}

/-- In a category fibred in groupoids a morphism factors through another one with the same target
as soon as its image in the base does. -/
theorem exists_fill (hg : Functor.IsFiberedInGroupoids p) {x y z : 𝒳} (φ : y ⟶ z)
    (ψ : x ⟶ z) (g : p.obj x ⟶ p.obj y) (h : g ≫ p.map φ = p.map ψ) :
    ∃ χ : x ⟶ y, p.map χ = g ∧ χ ≫ φ = ψ := by
  refine ⟨hg.fill (f := p.map φ) (g := g) (f' := p.map ψ) h.symm φ ψ, ?_, hg.fill_fac _ _ _⟩
  have h1 := hg.fill_isHomLift (f := p.map φ) (g := g) (f' := p.map ψ) h.symm φ ψ
  simpa using CategoryTheory.IsHomLift.fac' p g (hg.fill h.symm φ ψ)

/-- In a category fibred in groupoids two morphisms with the same image in the base agree if they
agree after a further morphism. -/
theorem hom_ext_of_comp (hg : Functor.IsFiberedInGroupoids p) {x y z : 𝒳} (φ : y ⟶ z)
    {χ χ' : x ⟶ y} (h : p.map χ = p.map χ') (h' : χ ≫ φ = χ' ≫ φ) : χ = χ' := by
  have h1 : p.IsHomLift (p.map χ) χ' := by
    rw [h]
    infer_instance
  exact hg.hom_ext (f := p.map φ) (p.map χ) φ h'

/-- A morphism lies over a given morphism if its image is that morphism up to identifying the
source. -/
theorem isHomLift_of_map_eq {x y : 𝒳} (φ : x ⟶ y) {R : 𝒞} (f : R ⟶ p.obj y)
    (h : p.obj x = R) (hm : p.map φ = eqToHom h ≫ f) : p.IsHomLift f φ := by
  subst h
  rw [eqToHom_refl, Category.id_comp] at hm
  rw [← hm]
  infer_instance

end HodgeAtoms
