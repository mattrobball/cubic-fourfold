module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety_over_to_complex
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety_over_to_complex.api

/-!
# Pullbacks of invariant ideals along toric morphisms are invariant
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- The pullback of an invariant ideal along an equivariant morphism is invariant. -/
theorem comap_ideal_invariant {TY TX Y X : Over 𝐒} {mY : TY ⊗ Y ⟶ Y} {mX : TX ⊗ X ⟶ X}
    {f : TY ⟶ TX} {ρ : Y ⟶ X} (h : (f ⊗ₘ ρ) ≫ mX = mY ≫ ρ) {J : X.left.IdealSheafData}
    (hJ : J.comap mX.left = J.comap (snd TX X).left) :
    (J.comap ρ.left).comap mY.left = (J.comap ρ.left).comap (snd TY Y).left := by
  have h1 : mY.left ≫ ρ.left = (f ⊗ₘ ρ).left ≫ mX.left := congrArg CommaMorphism.left h.symm
  have h2 : (f ⊗ₘ ρ).left ≫ (snd TX X).left = (snd TY Y).left ≫ ρ.left :=
    congrArg CommaMorphism.left (tensorHom_snd f ρ)
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, h1, ← h2,
    Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp, hJ]

/-- Equivariance of a morphism does not depend on the choice of isomorphic groups. -/
private theorem equivariant_of_iso {TY TY' TX TX' Y X : Over 𝐒} {mY : TY ⊗ Y ⟶ Y}
    {mY' : TY' ⊗ Y ⟶ Y} {mX : TX ⊗ X ⟶ X} {mX' : TX' ⊗ X ⟶ X} {a : TY' ⟶ TY} {b : TY ⟶ TY'}
    (hba : b ≫ a = 𝟙 _) {c : TX' ⟶ TX} {g : TY' ⟶ TX'} {ρ : Y ⟶ X} (h₁ : mY' = a ▷ Y ≫ mY)
    (h₂ : mX' = c ▷ X ≫ mX) (h : (g ⊗ₘ ρ) ≫ mX' = mY' ≫ ρ) :
    ((b ≫ g ≫ c) ⊗ₘ ρ) ≫ mX = mY ≫ ρ := by
  have h3 : ((b ≫ g ≫ c) ⊗ₘ ρ) = b ▷ Y ≫ (g ⊗ₘ ρ) ≫ c ▷ X := by
    rw [tensorHom_comp_whiskerRight, whiskerRight_comp_tensorHom]
  rw [h3, Category.assoc, Category.assoc, ← h₂, h, h₁, Category.assoc, ← Category.assoc,
    ← comp_whiskerRight, hba, id_whiskerRight, Category.id_comp]

/-- Compatibility with orbit maps does not depend on the choice of isomorphic groups. -/
private theorem embedding_of_iso {C : Type*} [Category C] {TY TY' TX TX' Y X : C} {eY : TY ⟶ Y}
    {eY' : TY' ⟶ Y} {eX : TX ⟶ X} {eX' : TX' ⟶ X} {a : TY' ⟶ TY} {b : TY ⟶ TY'}
    (hba : b ≫ a = 𝟙 _) {c : TX' ⟶ TX} {g : TY' ⟶ TX'} {ρ : Y ⟶ X} (h₁ : eY' = a ≫ eY)
    (h₂ : eX' = c ≫ eX) (h : eY' ≫ ρ = g ≫ eX') : eY ≫ ρ = (b ≫ g ≫ c) ≫ eX := by
  rw [Category.assoc, Category.assoc, ← h₂, ← h, h₁, Category.assoc, ← Category.assoc, hba,
    Category.id_comp]

/-- A toric morphism, in terms of the tori of the toric varieties over the base: there is a morphism
of these tori that is compatible with the orbit maps and the actions. -/
theorem ToricVarietyOver.exists_hom_of_isToricMorphism (Y X : ToricVarietyOver 𝐒) (τ : Y.X ⟶ X.X)
    (hτ : IsToricMorphism (X := Y.toComplex) (X' := X.toComplex) τ) :
    ∃ g : splitTorusOver 𝐒 (ULift.{0} (Fin Y.rank)) ⟶ splitTorusOver 𝐒 (ULift.{0} (Fin X.rank)),
      Y.embedding ≫ τ = (Grp.forget (Over 𝐒)).map g ≫ X.embedding ∧
        ((Grp.forget (Over 𝐒)).map g ⊗ₘ τ) ≫ X.action.smul = Y.action.smul ≫ τ := by
  obtain ⟨eY, hY₀, hY⟩ := Y.exists_toComplex_torusIso
  obtain ⟨eX, hX₀, hX⟩ := X.exists_toComplex_torusIso
  obtain ⟨g, hg₀, hg⟩ := hτ
  let g' : TauCeti.SplitTorus.groupScheme ℂ (Fin Y.rank) ⟶
    TauCeti.SplitTorus.groupScheme ℂ (Fin X.rank) := g
  have h : (Grp.forget (Over 𝐒)).map eY.inv ≫ (Grp.forget (Over 𝐒)).map eY.hom = 𝟙 _ := by
    rw [← Functor.map_comp, eY.inv_hom_id, CategoryTheory.Functor.map_id]
  have e : (Grp.forget (Over 𝐒)).map (eY.inv ≫ g' ≫ eX.hom) = (Grp.forget (Over 𝐒)).map eY.inv ≫
      (Grp.forget (Over 𝐒)).map g' ≫ (Grp.forget (Over 𝐒)).map eX.hom := by
    rw [Functor.map_comp, Functor.map_comp]
  exact ⟨eY.inv ≫ g' ≫ eX.hom,
    (embedding_of_iso h hY₀ hX₀ hg₀).trans (congrArg (fun t => t ≫ X.embedding) e.symm),
    (congrArg (fun t => (t ⊗ₘ τ) ≫ X.action.smul) e).trans (equivariant_of_iso h hY hX hg)⟩

/-- The pullback of a torus invariant ideal along a toric morphism is torus invariant. -/
theorem ToricVarietyOver.comap_invariant_of_isToricMorphism (Y X : ToricVarietyOver 𝐒)
    (τ : Y.X ⟶ X.X) (hτ : IsToricMorphism (X := Y.toComplex) (X' := X.toComplex) τ)
    {J : X.X.left.IdealSheafData} (hJ : J.comap X.action.smul.left =
      J.comap (snd (splitTorusOver 𝐒 (ULift.{0} (Fin X.rank))).X X.X).left) :
    (J.comap τ.left).comap Y.action.smul.left = (J.comap τ.left).comap
      (snd (splitTorusOver 𝐒 (ULift.{0} (Fin Y.rank))).X Y.X).left := by
  obtain ⟨g, -, hg⟩ := Y.exists_hom_of_isToricMorphism X τ hτ
  exact comap_ideal_invariant hg hJ

end HodgeAtoms
