module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety_over_to_complex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety_over_to_complex.api

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- A morphism of toric varieties over `Spec ℂ` which is compatible with a homomorphism of their
split tori is a toric morphism of the associated complex toric varieties. -/
@[blueprint "toric_morphism_of_over_ring"]
theorem ToricVarietyOver.isToricMorphism_toComplex (Y X : ToricVarietyOver 𝐒) (φ : Y.X ⟶ X.X)
    (g : splitTorusOver 𝐒 (ULift (Fin Y.rank)) ⟶ splitTorusOver 𝐒 (ULift (Fin X.rank)))
    (hemb : Y.embedding ≫ φ = (Grp.forget (Over 𝐒)).map g ≫ X.embedding)
    (hact : ((Grp.forget (Over 𝐒)).map g ⊗ₘ φ) ≫ X.action.smul = Y.action.smul ≫ φ) :
    IsToricMorphism (X := Y.toComplex) (X' := X.toComplex) φ := by
  obtain ⟨eY, hY₁, hY₂⟩ := Y.exists_toComplex_torusIso
  obtain ⟨eX, hX₁, hX₂⟩ := X.exists_toComplex_torusIso
  have hg : (Grp.forget (Over 𝐒)).map (eY.hom ≫ g ≫ eX.inv) ≫ (Grp.forget (Over 𝐒)).map eX.hom =
      (Grp.forget (Over 𝐒)).map eY.hom ≫ (Grp.forget (Over 𝐒)).map g := by
    rw [← Functor.map_comp, ← Functor.map_comp, Category.assoc, Category.assoc, eX.inv_hom_id,
      Category.comp_id]
  refine ⟨eY.hom ≫ g ≫ eX.inv, ?_, ?_⟩
  · refine (eq_whisker hY₁ φ).trans ((Category.assoc _ _ _).trans ?_)
    refine (whisker_eq _ hemb).trans ((Category.assoc _ _ _).symm.trans ?_)
    refine (eq_whisker hg.symm X.embedding).trans ((Category.assoc _ _ _).trans ?_)
    exact whisker_eq _ hX₁.symm
  · refine (whisker_eq _ hX₂).trans ((Category.assoc _ _ _).symm.trans ?_)
    refine (eq_whisker (tensorHom_comp_whiskerRight _ _ _) _).trans ?_
    refine (congrArg (fun k => (k ⊗ₘ φ) ≫ X.action.smul) hg).trans ?_
    refine (eq_whisker (whiskerRight_comp_tensorHom _ _ _).symm _).trans ?_
    refine (Category.assoc _ _ _).trans ((whisker_eq _ hact).trans ?_)
    exact (Category.assoc _ _ _).symm.trans (eq_whisker hY₂.symm φ)

end HodgeAtoms
