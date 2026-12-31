module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.pullback_twisting_isIso
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

universe u

/-- Let `f : 𝒜 → ℬ` and `fc : 𝒜 → 𝒞` be graded ring homomorphisms and let `α : 𝒞 → ℬ`, `β : ℬ → 𝒞`
be mutually inverse graded ring homomorphisms with `f = α ∘ fc` and `fc = β ∘ f`, all inducing
morphisms on `Proj`. Then `Proj α` and `Proj β` are mutually inverse and commute with the maps to
`Proj 𝒜`. If the comparison maps on `O(n)` for `f` and `fc` are isomorphisms, so are those for
`α` and `β`. -/
@[blueprint "def.cubic_fourfold.fiber_identification.graded_inverse_proj"]
theorem gradedInverse_proj
    {A B C σ τ ρ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
    [CommRing C] [SetLike ρ C] [AddSubgroupClass ρ C]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} {𝒞 : ℕ → ρ} [GradedRing 𝒜] [GradedRing ℬ] [GradedRing 𝒞]
    (f : 𝒜 →+*ᵍ ℬ) (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
    (fc : 𝒜 →+*ᵍ 𝒞) (hfc : HomogeneousIdeal.irrelevant 𝒞 ≤ (HomogeneousIdeal.irrelevant 𝒜).map fc)
    (α : 𝒞 →+*ᵍ ℬ) (hα : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒞).map α)
    (β : ℬ →+*ᵍ 𝒞) (hβ : HomogeneousIdeal.irrelevant 𝒞 ≤ (HomogeneousIdeal.irrelevant ℬ).map β)
    (hαβ : α.comp β = GradedRingHom.id ℬ) (hβα : β.comp α = GradedRingHom.id 𝒞)
    (hαq : f = α.comp fc) (hβq : fc = β.comp f) (n : ℤ)
    (hδf : IsIso (Proj.pullbackTwistingSheafMap f hf n))
    (hδfc : IsIso (Proj.pullbackTwistingSheafMap fc hfc n)) :
    Proj.map β hβ ≫ Proj.map α hα = 𝟙 (Proj 𝒞) ∧
      Proj.map α hα ≫ Proj.map β hβ = 𝟙 (Proj ℬ) ∧
      Proj.map β hβ ≫ Proj.map f hf = Proj.map fc hfc ∧
      Proj.map α hα ≫ Proj.map fc hfc = Proj.map f hf ∧
      IsIso (Proj.pullbackTwistingSheafMap α hα n) ∧
      IsIso (Proj.pullbackTwistingSheafMap β hβ n) := by
  have h₁ : Proj.map β hβ ≫ Proj.map α hα = 𝟙 (Proj 𝒞) := by
    rw [← Proj.map_comp α β hα hβ]
    simp only [hβα]
    exact Proj.map_id
  have h₂ : Proj.map α hα ≫ Proj.map β hβ = 𝟙 (Proj ℬ) := by
    rw [← Proj.map_comp β α hβ hα]
    simp only [hαβ]
    exact Proj.map_id
  have h₃ : Proj.map β hβ ≫ Proj.map f hf = Proj.map fc hfc := by
    rw [← Proj.map_comp f β hf hβ]
    simp only [← hβq]
  have h₄ : Proj.map α hα ≫ Proj.map fc hfc = Proj.map f hf := by
    rw [← Proj.map_comp fc α hfc hα]
    simp only [← hαq]
  exact ⟨h₁, h₂, h₃, h₄,
    isIso_pullbackTwistingSheafMap_of_comp fc hfc α hα f hf hαq h₄ n hδfc hδf,
    isIso_pullbackTwistingSheafMap_of_comp f hf β hβ fc hfc hβq h₃ n hδf hδfc⟩

end HodgeAtoms
