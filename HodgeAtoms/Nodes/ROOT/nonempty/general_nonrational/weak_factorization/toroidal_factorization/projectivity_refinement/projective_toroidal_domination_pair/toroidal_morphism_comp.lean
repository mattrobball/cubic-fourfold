module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_morphism
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_of_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.proper_toroidal_morphism_factorization.projective_factorization.toroidal_morphism_preimage_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.proper_toroidal_morphism_factorization.projective_factorization.smooth_boundary
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.projectivity_refinement.projective_toroidal_domination_pair.toroidal_morphism_comp.comp_of_local_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.projectivity_refinement.projective_toroidal_domination_pair.toroidal_morphism_comp.composite_subdivision
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.projectivity_refinement.projective_toroidal_domination_pair.toroidal_morphism_comp.composite_local

public section

open AlgebraicGeometry CategoryTheory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- A composite of toroidal morphisms between complete nonsingular toroidal embeddings over
`Spec ℂ` is toroidal. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.projectivity_refinement.projective_toroidal_domination_pair.toroidal_morphism_comp"]
theorem IsToroidalMorphism.comp {W₁ W₂ W₃ : Over 𝐒}
    [IsIntegral W₁.left] [IsProper W₁.hom] [Smooth W₁.hom]
    [IsIntegral W₂.left] [IsProper W₂.hom] [Smooth W₂.hom]
    [IsIntegral W₃.left] [IsProper W₃.hom] [Smooth W₃.hom]
    {U₁ : W₁.left.Opens} {U₂ : W₂.left.Opens} {U₃ : W₃.left.Opens}
    {f : W₁ ⟶ W₂} {g : W₂ ⟶ W₃}
    (hf : IsToroidalMorphism U₁ U₂ f) (hg : IsToroidalMorphism U₂ U₃ g) :
    IsToroidalMorphism U₁ U₃ (f ≫ g) := by
  have h₁ : IsNonsingularToroidalEmbedding W₁ U₁ := ⟨hf.1, ‹Smooth W₁.hom›⟩
  have h₂ : IsNonsingularToroidalEmbedding W₂ U₂ := ⟨hf.2.1, ‹Smooth W₂.hom›⟩
  have h₃ : IsNonsingularToroidalEmbedding W₃ U₃ := ⟨hg.2.1, ‹Smooth W₃.hom›⟩
  obtain ⟨hK, Δ, hgr, hΔ, -⟩ := subdivisionOfMorphism h₂ h₃
    (fun r => nonsingularToroidalEmbedding_smoothBoundary W₂ U₂ h₂ r)
    (fun r => nonsingularToroidalEmbedding_smoothBoundary W₃ U₃ h₃ r) g hg
  obtain ⟨hK₂, Δf, hfr, hΔf, -⟩ := subdivisionOfMorphism h₁ h₂
    (fun r => nonsingularToroidalEmbedding_smoothBoundary W₁ U₁ h₁ r)
    (fun r => nonsingularToroidalEmbedding_smoothBoundary W₂ U₂ h₂ r) f hf
  have hU₂ : U₂ = g.left ⁻¹ᵁ U₃ := toroidalMorphism_preimage_eq U₂ U₃ g hg
  obtain ⟨D, hsub, hD, hcones⟩ := exists_composite_subdivision hgr hΔ U₂ hU₂ h₂.1 hK₂ Δf hΔf
  have := hK.finite_ray
  let _ : ∀ c : (ConeComplex.mk _ hK).Cell, Fintype ((ConeComplex.mk _ hK).rays c) :=
    fun c => Fintype.ofFinite _
  exact IsToroidalMorphism.comp_of_local_isPullback hf hg hgr hD hsub
    (exists_isPullback_composite_chart hgr hΔ hsub U₂ hU₂ hfr hcones)

end HodgeAtoms
