module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_morphism

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory

namespace HodgeAtoms

/-- A composite of toric morphisms is toric. -/
@[blueprint "toric_morphism_comp"]
theorem IsToricMorphism.comp {X X' X'' : ToricVariety} {φ : X.X ⟶ X'.X} {ψ : X'.X ⟶ X''.X}
    (hφ : IsToricMorphism φ) (hψ : IsToricMorphism ψ) : IsToricMorphism (φ ≫ ψ) := by
  obtain ⟨g₁, h₁, h₂⟩ := hφ
  obtain ⟨g₂, k₁, k₂⟩ := hψ
  refine ⟨g₁ ≫ g₂, ?_, ?_⟩
  · refine (Category.assoc _ _ _).symm.trans ((eq_whisker h₁ ψ).trans ?_)
    refine (Category.assoc _ _ _).trans ((whisker_eq _ k₁).trans ?_)
    exact (Category.assoc _ _ _).symm.trans (eq_whisker (Functor.map_comp _ _ _).symm _)
  · have h : (Grp.forget _).map (g₁ ≫ g₂) ⊗ₘ (φ ≫ ψ) =
        ((Grp.forget _).map g₁ ⊗ₘ φ) ≫ ((Grp.forget _).map g₂ ⊗ₘ ψ) := by
      rw [Functor.map_comp, tensorHom_comp_tensorHom]
    refine (eq_whisker h _).trans ((Category.assoc _ _ _).trans ?_)
    refine (whisker_eq _ k₂).trans ((Category.assoc _ _ _).symm.trans ?_)
    exact (eq_whisker h₂ ψ).trans (Category.assoc _ _ _)

end HodgeAtoms
