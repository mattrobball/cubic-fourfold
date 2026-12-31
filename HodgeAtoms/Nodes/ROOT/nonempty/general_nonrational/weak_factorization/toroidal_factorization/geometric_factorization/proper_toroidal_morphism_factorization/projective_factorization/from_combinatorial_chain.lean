module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_birational_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realizes_subdivision
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.projective_subdivision
public import Hironaka.Scheme.BlowUp.Defs
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Geometry.Convex.Cone.Face.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.projectivity_refinement.projective_stage_factorization.realizing_chain

public section

open AlgebraicGeometry CategoryTheory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

variable {W₁ W₂ : Over 𝐒}
  [IsIntegral W₁.left] [IsProper W₁.hom] [Smooth W₁.hom]
  [IsIntegral W₂.left] [IsProper W₂.hom] [Smooth W₂.hom]

/-- Assemble the geometric factorization chain from a combinatorial weak-factorization
chain of the subdivision realized by a projective toroidal morphism. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.proper_toroidal_morphism_factorization.projective_factorization.from_combinatorial_chain"]
theorem projectiveFactorization_fromCombinatorialChain
    (U₁ : W₁.left.Opens) (U₂ : W₂.left.Opens)
    (f : W₁ ⟶ W₂) (hf : IsToroidalMorphism U₁ U₂ f)
    (hProjective : IsGrothendieckProjective f.left)
    (hK : (toroidalBoundaryComplex W₂.left (U₂ : Set W₂.left)).IsRegular)
    (Δ : (ConeComplex.mk _ hK).Subdivision)
    (hReal : RealizesSubdivision W₂ W₁ U₂ hK Δ f)
    (hReg : ∀ c, (Δ.fan c).IsRegular)
    (hProj : Δ.IsProjective)
    (ℓ₀ : ℕ) (Γ : Fin (ℓ₀ + 1) → (ConeComplex.mk _ hK).Subdivision)
    (hΓ : ∀ j c, ((Γ j).fan c).IsRegular)
    (hΓ0 : Γ 0 = Δ)
    (hTriv : ∀ c, ((Γ (Fin.last ℓ₀)).fan c).cones =
      {σ | σ.IsFaceOf (PointedCone.positive ℝ ((ConeComplex.mk _ hK).rays c → ℝ))})
    (hStar : ∀ j : Fin ℓ₀,
      (Γ j.succ).IsSmoothStarSubdivision (Γ j.castSucc) (hΓ j.castSucc) ∨
      (Γ j.castSucc).IsSmoothStarSubdivision (Γ j.succ) (hΓ j.succ)) :
    ∃ (ℓ : ℕ), 1 ≤ ℓ ∧
      ∃ (V : Fin (ℓ + 1) → Over 𝐒)
        (hIntegral : ∀ j, IsIntegral (V j).left)
        (hProper : ∀ j, IsProper (V j).hom)
        (hSmooth : ∀ j, Smooth (V j).hom),
        letI : ∀ j, IsIntegral (V j).left := hIntegral
        letI : ∀ j, IsProper (V j).hom := hProper
        letI : ∀ j, Smooth (V j).hom := hSmooth
        ∃ (U : ∀ j, (V j).left.Opens)
          (e₀ : V 0 = W₁) (eℓ : V (Fin.last ℓ) = W₂)
          (φ : ∀ j : Fin ℓ, (V j.castSucc).left.PartialIso (V j.succ).left)
          (p : ∀ j, W₁.left.RationalMap (V j).left)
          (hDominant : ∀ j, (p j).IsDominant),
          letI : ∀ j, (p j).IsDominant := hDominant
          (∀ j, IsToroidalEmbedding (V j) (U j)) ∧
          U 0 = (eqToHom e₀).left ⁻¹ᵁ U₁ ∧
          U (Fin.last ℓ) = (eqToHom eℓ).left ⁻¹ᵁ U₂ ∧
          p 0 = (eqToHom e₀.symm).left.toRationalMap ∧
          p (Fin.last ℓ) = (f ≫ eqToHom eℓ.symm).left.toRationalMap ∧
          (∀ j : Fin ℓ,
            p j.succ = (p j.castSucc).comp (φ j).toRationalMap) ∧
          (∀ j : Fin ℓ,
            (φ j).IsOver (V j.castSucc).hom (V j.succ).hom ∧
            (φ j).source = U j.castSucc ∧
            (φ j).target = U j.succ ∧
            IsToroidalBirationalMap (U j.castSucc) (U j.succ) (φ j).toRationalMap ∧
            ((∃ e : V j.castSucc ≅ V j.succ,
                (φ j).toRationalMap = e.hom.left.toRationalMap) ∨
              (∃ (C : (V j.succ).left.IdealSheafData)
                  (b : V j.castSucc ⟶ V j.succ),
                C.support ≠ ⊤ ∧
                Smooth (C.subschemeι ≫ (V j.succ).hom) ∧
                Disjoint (C.support : Set (V j.succ).left)
                  (U j.succ : Set (V j.succ).left) ∧
                (φ j).toRationalMap = b.left.toRationalMap ∧
                ∃ e : (V j.castSucc).left ≅ C.blowUp,
                  e.hom ≫ C.blowUpπ = b.left) ∨
              (∃ (C : (V j.castSucc).left.IdealSheafData)
                  (b : V j.succ ⟶ V j.castSucc),
                C.support ≠ ⊤ ∧
                Smooth (C.subschemeι ≫ (V j.castSucc).hom) ∧
                Disjoint (C.support : Set (V j.castSucc).left)
                  (U j.castSucc : Set (V j.castSucc).left) ∧
                (φ j).symm.toRationalMap = b.left.toRationalMap ∧
                ∃ e : (V j.succ).left ≅ C.blowUp,
                  e.hom ≫ C.blowUpπ = b.left))) := by
  obtain ⟨ℓ, hℓ, V, hI, hP, hS, U, e₀, eℓ, φ, p, hD, h1, h2, h3, h4, h5, h6, h7, -⟩ :=
    projectiveFactorization_fromCombinatorialChain_realizing U₁ U₂ f hf hProjective hK Δ hReal
      hReg hProj ℓ₀ Γ hΓ hΓ0 hTriv hStar
  exact ⟨ℓ, hℓ, V, hI, hP, hS, U, e₀, eℓ, φ, p, hD, h1, h2, h3, h4, h5, h6, h7⟩

end HodgeAtoms
