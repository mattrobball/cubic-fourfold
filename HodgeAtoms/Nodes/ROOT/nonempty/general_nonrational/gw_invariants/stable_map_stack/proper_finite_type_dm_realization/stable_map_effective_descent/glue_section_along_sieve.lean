module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.Descent.IsStack

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite

namespace HodgeAtoms.HilbertGraph

/-- Gluing sections of a morphism along an fppf covering sieve: given, for every arrow
of the sieve, sections of `π : C ⟶ S` over the arrow compatible on overlaps, there is a
section over `S` restricting to each of them. -/
@[blueprint "glue_section_along_sieve"]
theorem glueSectionAlongSieve {S C : Scheme.{0}} (π : C ⟶ S) {n : ℕ}
    (R₀ : Sieve S) (hR₀ : R₀ ∈ Scheme.fppfTopology S)
    (τ : ∀ i : R₀.arrows.category, Fin n → (i.obj.left ⟶ C))
    (hτ : ∀ {i j : R₀.arrows.category} (w : i ⟶ j) (k : Fin n),
      w.hom.left ≫ τ j k = τ i k)
    (hτπ : ∀ (i : R₀.arrows.category) (k : Fin n), τ i k ≫ π = i.obj.hom) :
    ∃ σ : Fin n → (S ⟶ C), (∀ k, σ k ≫ π = 𝟙 S) ∧
      ∀ (i : R₀.arrows.category) (k : Fin n), i.obj.hom ≫ σ k = τ i k := by
  have hs : Presieve.IsSheaf Scheme.fppfTopology (yoneda.obj C) :=
    CategoryTheory.GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  have key : ∀ k : Fin n, ∃ σk : S ⟶ C,
      ∀ i : R₀.arrows.category, i.obj.hom ≫ σk = τ i k := by
    intro k
    have hx : Presieve.FamilyOfElements.Compatible (P := yoneda.obj C)
        (fun {Y} (f : Y ⟶ S) hf => τ ⟨Over.mk f, hf⟩ k) := by
      intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ hg
      have hh : R₀.arrows (g₁ ≫ f₁) := R₀.downward_closed h₁ g₁
      change g₁ ≫ τ ⟨Over.mk f₁, h₁⟩ k = g₂ ≫ τ ⟨Over.mk f₂, h₂⟩ k
      exact (hτ (ObjectProperty.homMk (X := ⟨Over.mk (g₁ ≫ f₁), hh⟩)
          (Y := ⟨Over.mk f₁, h₁⟩)
          (Over.homMk g₁ rfl : Over.mk (g₁ ≫ f₁) ⟶ Over.mk f₁)) k).trans
        (hτ (ObjectProperty.homMk (X := ⟨Over.mk (g₁ ≫ f₁), hh⟩)
          (Y := ⟨Over.mk f₂, h₂⟩)
          (Over.homMk g₂ hg.symm : Over.mk (g₁ ≫ f₁) ⟶ Over.mk f₂)) k).symm
    exact ⟨(hs R₀ hR₀).amalgamate _ hx,
      fun i => (hs R₀ hR₀).isAmalgamation hx i.obj.hom i.property⟩
  choose σ hσ using key
  refine ⟨σ, fun k => ?_, fun i k => hσ k i⟩
  have hsS : Presieve.IsSheaf Scheme.fppfTopology (yoneda.obj S) :=
    CategoryTheory.GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  have hsep := (hsS R₀ hR₀).isSeparatedFor
  apply hsep.ext
  intro Y f hf
  calc (f ≫ σ k) ≫ π = τ ⟨Over.mk f, hf⟩ k ≫ π :=
        congrArg (· ≫ π) (hσ k ⟨Over.mk f, hf⟩)
    _ = f ≫ 𝟙 S := by
        rw [Category.comp_id]
        exact hτπ ⟨Over.mk f, hf⟩ k

end HodgeAtoms.HilbertGraph
