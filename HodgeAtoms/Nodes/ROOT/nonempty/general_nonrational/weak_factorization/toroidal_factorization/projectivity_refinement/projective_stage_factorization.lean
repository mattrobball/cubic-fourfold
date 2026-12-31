module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_birational_map
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Hironaka.Scheme.BlowUp.Defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_of_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.proper_toroidal_morphism_factorization.projective_factorization.smooth_boundary
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.projective_realization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.projectivity_refinement.projective_stage_factorization.projective_combinatorial_chain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.projectivity_refinement.projective_stage_factorization.realizing_chain

public section

open AlgebraicGeometry CategoryTheory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- A projective toroidal birational morphism of complete nonsingular complex varieties
factors into toroidal isomorphisms and smooth-center blowups or blowdowns such that every
intermediate variety maps to the target by a projective morphism inducing the composite
birational map. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.projectivity_refinement.projective_stage_factorization"]
theorem projectiveStageFactorization
    {W₁ W₂ : Over 𝐒}
    [IsIntegral W₁.left] [IsProper W₁.hom] [Smooth W₁.hom]
    [IsIntegral W₂.left] [IsProper W₂.hom] [Smooth W₂.hom]
    (U₁ : W₁.left.Opens) (U₂ : W₂.left.Opens)
    (f : W₁ ⟶ W₂) (hf : IsToroidalMorphism U₁ U₂ f)
    (hProjective : IsGrothendieckProjective f.left) :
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
                  e.hom ≫ C.blowUpπ = b.left))) ∧
          ∃ r : ∀ j, V j ⟶ W₂,
            (∀ j, IsGrothendieckProjective (r j).left) ∧
            ∀ j, (p j).comp (r j).left.toRationalMap = f.left.toRationalMap := by
  -- f realizes a regular projective subdivision Δ of K(W₂, U₂); factor Δ combinatorially
  -- with every stage projective; build the geometric chain with realizing morphisms; each
  -- realizing morphism is projective because its subdivision is.
  have hNS1 : IsNonsingularToroidalEmbedding W₁ U₁ := ⟨hf.1, ‹Smooth W₁.hom›⟩
  have hNS2 : IsNonsingularToroidalEmbedding W₂ U₂ := ⟨hf.2.1, ‹Smooth W₂.hom›⟩
  have hD1 : ∀ r : (toroidalBoundaryComplex W₁.left (U₁ : Set W₁.left)).Ray,
      Smooth (reducedClosedSubschemeι
        ⟨toroidalBoundaryComplex.component r,
          (toroidalBoundaryComplex.component r).isClosed⟩ ≫ W₁.hom) :=
    fun r => nonsingularToroidalEmbedding_smoothBoundary W₁ U₁ hNS1 r
  have hD2 : ∀ r : (toroidalBoundaryComplex W₂.left (U₂ : Set W₂.left)).Ray,
      Smooth (reducedClosedSubschemeι
        ⟨toroidalBoundaryComplex.component r,
          (toroidalBoundaryComplex.component r).isClosed⟩ ≫ W₂.hom) :=
    fun r => nonsingularToroidalEmbedding_smoothBoundary W₂ U₂ hNS2 r
  obtain ⟨hK, Δ, hReal, hReg, hProjFn⟩ := subdivisionOfMorphism hNS1 hNS2 hD1 hD2 f hf
  have hProj : Δ.IsProjective := hProjFn hProjective
  obtain ⟨ℓ₀, Γ, hΓ, hΓ0, hTriv, hStar, hΓproj⟩ :=
    ConeComplex.complex_weak_factorization_projective Δ hReg hProj
  obtain ⟨ℓ, hℓ, V, hI, hP, hS, U, e₀, eℓ, φ, p, hD, h1, h2, h3, h4, h5, h6, h7, r, hr, hpr⟩ :=
    projectiveFactorization_fromCombinatorialChain_realizing U₁ U₂ f hf hProjective hK Δ hReal
      hReg hProj ℓ₀ Γ hΓ hΓ0 hTriv hStar
  refine ⟨ℓ, hℓ, V, hI, hP, hS, U, e₀, eℓ, φ, p, hD, h1, h2, h3, h4, h5, h6, h7, r,
    fun j => ?_, hpr⟩
  letI : ∀ j, IsIntegral (V j).left := hI
  letI : ∀ j, IsProper (V j).hom := hP
  obtain ⟨k, hk⟩ := hr j
  exact projectiveRealization hk (hΓproj k)

end HodgeAtoms
