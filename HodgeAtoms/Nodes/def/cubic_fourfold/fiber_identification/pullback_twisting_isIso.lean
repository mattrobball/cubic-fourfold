module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.pullback_twisting_comp
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

universe u

/-- Let `f : 𝒜 → ℬ`, `g : ℬ → 𝒞` and `h = g ∘ f` be graded ring homomorphisms inducing morphisms
on `Proj`. If the comparison maps `(Proj f)^* O(n) ⟶ O(n)` and `(Proj h)^* O(n) ⟶ O(n)` are
isomorphisms, then so is the comparison map `(Proj g)^* O(n) ⟶ O(n)`. -/
@[blueprint "def.cubic_fourfold.fiber_identification.pullback_twisting_isIso"]
theorem isIso_pullbackTwistingSheafMap_of_comp
    {A B C σ τ ρ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
    [CommRing C] [SetLike ρ C] [AddSubgroupClass ρ C]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} {𝒞 : ℕ → ρ} [GradedRing 𝒜] [GradedRing ℬ] [GradedRing 𝒞]
    (f : 𝒜 →+*ᵍ ℬ) (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
    (g : ℬ →+*ᵍ 𝒞) (hg : HomogeneousIdeal.irrelevant 𝒞 ≤ (HomogeneousIdeal.irrelevant ℬ).map g)
    (h : 𝒜 →+*ᵍ 𝒞) (hh : HomogeneousIdeal.irrelevant 𝒞 ≤ (HomogeneousIdeal.irrelevant 𝒜).map h)
    (hfg : h = g.comp f) (hpm : Proj.map g hg ≫ Proj.map f hf = Proj.map h hh) (n : ℤ)
    (hδf : IsIso (Proj.pullbackTwistingSheafMap f hf n))
    (hδh : IsIso (Proj.pullbackTwistingSheafMap h hh n)) :
    IsIso (Proj.pullbackTwistingSheafMap g hg n) := by
  have key := pullbackTwistingSheafMap_eq_of_comp f hf g hg h hh hfg (Proj.map g hg) rfl
    (Proj.map h hh) (Proj.map f hf) rfl rfl hpm n _ _ HEq.rfl HEq.rfl
  have cancel : ∀ {P₀ P₁ P₂ P₃ P₄ Q : (Proj 𝒞).Modules} (a : P₀ ⟶ P₁) (b : P₁ ⟶ P₂)
      (c : P₂ ⟶ P₃) (d : P₃ ⟶ P₄) (e : P₄ ⟶ Q), IsIso a → IsIso b → IsIso c → IsIso d →
      IsIso (a ≫ b ≫ c ≫ d ≫ e) → IsIso e := by
    intro _ _ _ _ _ _ a b c d e _ _ _ _ _
    have h₂ : IsIso (b ≫ c ≫ d ≫ e) := IsIso.of_isIso_comp_left a _
    have h₃ : IsIso (c ≫ d ≫ e) := IsIso.of_isIso_comp_left b _
    have h₄ : IsIso (d ≫ e) := IsIso.of_isIso_comp_left c _
    exact IsIso.of_isIso_comp_left d _
  have hk := hδh
  rw [key] at hk
  exact cancel _ _ _ _ _ inferInstance inferInstance
    (Functor.map_isIso _ _) inferInstance hk

end HodgeAtoms
