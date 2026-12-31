module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_birational_map
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Hironaka.Scheme.ProjectiveBundle.Defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.proper_toroidal_morphism_factorization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.projectivity_refinement.projective_toroidal_domination_pair.toroidal_morphism_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective
import TauCeti.AlgebraicGeometry.Noetherian

public section

open AlgebraicGeometry CategoryTheory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- A complete nonsingular toroidal embedding with two proper toroidal birational morphisms
to complete nonsingular toroidal embeddings is dominated by a toroidal modification whose
composites with both morphisms are toroidal and projective. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.projectivity_refinement.projective_toroidal_domination_pair"]
theorem projectiveToroidalDominationPair
    {Z₀ W₁ W₂ : Over 𝐒}
    [IsIntegral Z₀.left] [IsProper Z₀.hom] [Smooth Z₀.hom]
    [IsIntegral W₁.left] [IsProper W₁.hom] [Smooth W₁.hom]
    [IsIntegral W₂.left] [IsProper W₂.hom] [Smooth W₂.hom]
    (U₀ : Z₀.left.Opens) (U₁ : W₁.left.Opens) (U₂ : W₂.left.Opens)
    (z₁ : Z₀ ⟶ W₁) (z₂ : Z₀ ⟶ W₂)
    (hz₁ : IsToroidalMorphism U₀ U₁ z₁) (hz₂ : IsToroidalMorphism U₀ U₂ z₂) :
    ∃ (Z : Over 𝐒) (hIntegral : IsIntegral Z.left)
      (hProper : IsProper Z.hom) (hSmooth : Smooth Z.hom),
      letI : IsIntegral Z.left := hIntegral
      letI : IsProper Z.hom := hProper
      letI : Smooth Z.hom := hSmooth
      ∃ (U_Z : Z.left.Opens) (g : Z ⟶ Z₀),
        IsToroidalMorphism U_Z U₀ g ∧
        IsToroidalMorphism U_Z U₁ (g ≫ z₁) ∧
        IsToroidalMorphism U_Z U₂ (g ≫ z₂) ∧
        IsGrothendieckProjective (g ≫ z₁).left ∧
        IsGrothendieckProjective (g ≫ z₂).left := by
  -- Dominate z₁ projectively by g₁ : Z₁ ⟶ Z₀, then dominate g₁ ≫ z₂ by g₂ : Z ⟶ Z₁;
  -- g := g₂ ≫ g₁ is toroidal, and both composites are composites of projective morphisms.
  obtain ⟨Z₁, hI₁, hP₁, hS₁, V₁, g₁, hg₁, hg₁z₁, -, hpg₁z₁⟩ :=
    properToroidalMorphism_projectiveDomination U₀ U₁ z₁ hz₁
  letI : IsIntegral Z₁.left := hI₁
  letI : IsProper Z₁.hom := hP₁
  letI : Smooth Z₁.hom := hS₁
  have hh : IsToroidalMorphism V₁ U₂ (g₁ ≫ z₂) := hg₁.comp hz₂
  obtain ⟨Z, hI, hP, hS, U_Z, g₂, hg₂, hg₂h, hpg₂, hpg₂h⟩ :=
    properToroidalMorphism_projectiveDomination V₁ U₂ (g₁ ≫ z₂) hh
  letI : IsIntegral Z.left := hI
  letI : IsProper Z.hom := hP
  letI : Smooth Z.hom := hS
  haveI : IsNoetherian W₁.left := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType W₁.hom
  refine ⟨Z, hI, hP, hS, U_Z, g₂ ≫ g₁, hg₂.comp hg₁, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc]
    exact hg₂.comp hg₁z₁
  · rw [Category.assoc]
    exact hg₂h
  · rw [Category.assoc, Over.comp_left]
    haveI := hpg₂
    haveI := hpg₁z₁
    exact composition_projective _ _ _ g₂.left (g₁ ≫ z₁).left
  · rw [Category.assoc]
    exact hpg₂h

end HodgeAtoms
