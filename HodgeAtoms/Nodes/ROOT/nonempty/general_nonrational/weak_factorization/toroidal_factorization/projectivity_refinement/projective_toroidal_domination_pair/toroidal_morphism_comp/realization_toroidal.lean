module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realizes_subdivision
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.proper_toroidal_morphism_factorization.projective_factorization.trivial_subdivision_realization_id
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.regular_projective_refinement.trivial_subdivision

public section

open AlgebraicGeometry CategoryTheory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- A morphism of complete nonsingular varieties over `ℂ` which realizes a subdivision of the
boundary complex is toroidal, for the preimage of the open. -/
@[blueprint "realization_isToroidalMorphism"]
theorem RealizesSubdivision.isToroidalMorphism {W W' : Over 𝐒}
    [IsIntegral W.left] [IsProper W.hom] [Smooth W.hom]
    [IsIntegral W'.left] [IsProper W'.hom]
    {U : W.left.Opens} {hK : (toroidalBoundaryComplex W.left (U : Set W.left)).IsRegular}
    {Δ : (ConeComplex.mk _ hK).Subdivision} {h : W' ⟶ W}
    (hr : RealizesSubdivision W W' U hK Δ h) :
    IsToroidalMorphism (h.left ⁻¹ᵁ U) U h := by
  obtain ⟨Γ, -, -, hΓ⟩ := Δ.exists_trivial_cones
  have hid : RealizesSubdivision W W U hK Γ (𝟙 W) :=
    realizesSubdivision_trivial_id U hK hr.nonsingular hr.smooth_component
      (fun p hp c hc => by
        obtain ⟨η, m, hdim, e, h1, h2, -⟩ := hr.exists_chart p hp c hc
        exact ⟨η, m, hdim, e, h1, h2⟩) Γ hΓ
  have href : ∀ c, (Δ.fan c).IsSubdivision (Γ.fan c) := by
    intro c
    refine ⟨fun σ hσ => ⟨PointedCone.positive ℝ ((ConeComplex.mk _ hK).rays c → ℝ), ?_, ?_⟩, ?_⟩
    · rw [hΓ c]
      exact PointedCone.IsFaceOf.refl _
    · intro x hx
      have h1 : x ∈ (Δ.fan c).support := (Δ.fan c).mem_support.2 ⟨σ, hσ, hx⟩
      rwa [Δ.support_eq c] at h1
    · rw [Δ.support_eq c, Γ.support_eq c]
  obtain ⟨g, ⟨hg, htor, -⟩, -⟩ := realizationUnique U hK Δ Γ h (𝟙 W) hr hid href
  rw [Category.comp_id] at hg
  subst hg
  have hpre : (𝟙 W : W ⟶ W).left ⁻¹ᵁ U = U := by
    rw [Over.id_left, Scheme.Hom.id_preimage]
  rw [hpre] at htor
  exact htor

end HodgeAtoms
