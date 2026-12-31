module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_birational_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.projective_of_composite
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Hironaka.Scheme.ProjectiveBundle.Defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.proper_toroidal_morphism_factorization.reverse_concatenate.concatenate_factorization_chains
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.proper_toroidal_morphism_factorization.reverse_concatenate.transport_factorization_endpoints
public import Hironaka.Scheme.BlowUp.Defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_of_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.complex_weak_factorization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.proper_toroidal_morphism_factorization.projective_factorization.smooth_boundary
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.proper_toroidal_morphism_factorization.projective_factorization.from_combinatorial_chain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.projective_realization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.regular_projective_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.proper_toroidal_morphism_factorization.projective_factorization.snc_boundary_of_toroidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.proper_toroidal_morphism_factorization.projective_factorization.toroidal_morphism_preimage_eq

/-!
# Proper toroidal morphism factorization

All schemes, opens, rational maps and blowups below are the existing geometric objects.
The proper-to-projective domination and projective factorization obligations are separated
from reversing and concatenating the two resulting geometric factorizations.

The cumulative rational maps `p` start at the canonical identity at `V 0` and satisfy
`p (j + 1) = φ j ∘ p j`; their last value is the given morphism. Thus this is the full
composition equation, with endpoint equality transports made explicit.
The isomorphisms in the blowup clauses identify the actual morphisms over their targets
with Hironaka's `IdealSheafData.blowUpπ`. No irreducibility or connectedness of centers is
required. The historical `HodgeAtoms.ToroidalEmbedding` wrapper is not used.
-/

public section

open AlgebraicGeometry CategoryTheory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

variable {W₁ W₂ : Over 𝐒}
  [IsIntegral W₁.left] [IsProper W₁.hom] [Smooth W₁.hom]
  [IsIntegral W₂.left] [IsProper W₂.hom] [Smooth W₂.hom]

/-- Projective toroidal domination of a proper toroidal morphism. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.proper_toroidal_morphism_factorization.projective_domination"]
theorem properToroidalMorphism_projectiveDomination
    (U₁ : W₁.left.Opens) (U₂ : W₂.left.Opens)
    (f : W₁ ⟶ W₂) (hf : IsToroidalMorphism U₁ U₂ f) :
    ∃ (Z : Over 𝐒) (hIntegral : IsIntegral Z.left)
      (hProper : IsProper Z.hom) (hSmooth : Smooth Z.hom),
      letI : IsIntegral Z.left := hIntegral
      letI : IsProper Z.hom := hProper
      letI : Smooth Z.hom := hSmooth
      ∃ (U_Z : Z.left.Opens) (g : Z ⟶ W₁),
        IsToroidalMorphism U_Z U₁ g ∧
        IsToroidalMorphism U_Z U₂ (g ≫ f) ∧
        IsGrothendieckProjective g.left ∧
        IsGrothendieckProjective (g ≫ f).left := by
  -- The relative toroidal Chow step is the genuine domination obligation. Once it
  -- supplies a toroidal modification with projective composite, projectivity of the
  -- modification map follows by pulling back the actual projective-bundle factorization
  -- along the separated morphism f.
  have hRelative :
      ∃ (Z : Over 𝐒) (hIntegral : IsIntegral Z.left)
        (hProper : IsProper Z.hom) (hSmooth : Smooth Z.hom),
        letI : IsIntegral Z.left := hIntegral
        letI : IsProper Z.hom := hProper
        letI : Smooth Z.hom := hSmooth
        ∃ (U_Z : Z.left.Opens) (g : Z ⟶ W₁),
          IsToroidalMorphism U_Z U₁ g ∧
          IsToroidalMorphism U_Z U₂ (g ≫ f) ∧
          IsGrothendieckProjective (g ≫ f).left := by
    -- Toroidal Chow lemma, combinatorially: f realizes a regular subdivision Δ of
    -- K(W₂, U₂); refine it to a regular projective Δ'; realize Δ' by f' : Z ⟶ W₂; the
    -- refinement gives g : Z ⟶ W₁ with g ≫ f = f'; and f' is projective since Δ' is.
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
    obtain ⟨hK, Δ, hReal, -, -⟩ := subdivisionOfMorphism hNS1 hNS2 hD1 hD2 f hf
    obtain ⟨Δ', hReg', hProj', hRef⟩ := ConeComplex.regular_projective_refinement Δ
    have hSnc : Scheme.IsSncDivisor (U₂ : Set W₂.left)ᶜ :=
      nonsingularToroidalEmbedding_isSncDivisor_compl U₂ hNS2 hD2
    obtain ⟨Z, hZI, hZP, f', hNSZ, hf'tor, hReal', -⟩ :=
      realizationExists U₂ hNS2 hSnc hK Δ' hReg' (fun p hp c hc => by
        obtain ⟨η, m, hdim, e, hrange, hzero, -⟩ := hReal.exists_chart p hp c hc
        exact ⟨η, m, e, hdim, hrange, hzero⟩)
    letI : IsIntegral Z.left := hZI
    letI : IsProper Z.hom := hZP
    obtain ⟨-, hZS⟩ := hNSZ
    obtain ⟨g, ⟨hgf, hgtor, -⟩, -⟩ := realizationUnique U₂ hK Δ' Δ f' f hReal' hReal hRef
    have hpre : U₁ = f.left ⁻¹ᵁ U₂ := toroidalMorphism_preimage_eq U₁ U₂ f hf
    refine ⟨Z, hZI, hZP, hZS, f'.left ⁻¹ᵁ U₂, g, ?_, ?_, ?_⟩
    · rw [hpre]
      exact hgtor
    · rw [hgf]
      exact hf'tor
    · rw [hgf]
      exact projectiveRealization hReal' hProj'
  obtain ⟨Z, hIntegral, hProper, hSmooth, U_Z, g, hg, hgf, hProjectiveComposite⟩ :=
    hRelative
  let : IsIntegral Z.left := hIntegral
  let : IsProper Z.hom := hProper
  let : Smooth Z.hom := hSmooth
  have hProjective : IsGrothendieckProjective g.left :=
    @_root_.projective_of_composite
      Z.left W₁.left W₂.left g.left f.left
      hf.2.2.1.toIsSeparated hProjectiveComposite |>.1
  exact ⟨Z, hIntegral, hProper, hSmooth, U_Z, g, hg, hgf, hProjective,
    hProjectiveComposite⟩

/-- The geometric factorization for a projective toroidal morphism. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.proper_toroidal_morphism_factorization.projective_factorization"]
theorem properToroidalMorphism_projectiveFactorization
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
                  e.hom ≫ C.blowUpπ = b.left))) := by
  -- Nonsingular toroidal embeddings from the toroidal morphism and smoothness.
  have hNS1 : IsNonsingularToroidalEmbedding W₁ U₁ := ⟨hf.1, ‹Smooth W₁.hom›⟩
  have hNS2 : IsNonsingularToroidalEmbedding W₂ U₂ := ⟨hf.2.1, ‹Smooth W₂.hom›⟩
  -- Boundary components are smooth (no self-intersection).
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
  -- Dictionary: f realizes a regular projective subdivision of K(W₂, U₂).
  obtain ⟨hK, Δ, hReal, hReg, hProjFn⟩ :=
    subdivisionOfMorphism hNS1 hNS2 hD1 hD2 f hf
  have hProj : Δ.IsProjective := hProjFn hProjective
  -- Combinatorial weak factorization of that subdivision.
  obtain ⟨ℓ₀, Γ, hΓ, hΓ0, hTriv, hStar⟩ :=
    ConeComplex.complex_weak_factorization Δ hReg hProj
  -- Geometric assembly along the combinatorial chain.
  exact projectiveFactorization_fromCombinatorialChain
    U₁ U₂ f hf hProjective hK Δ hReal hReg hProj ℓ₀ Γ hΓ hΓ0 hTriv hStar

/-- Reverse a factorization of `g`, then concatenate a factorization of `g ≫ f`.
All hypotheses and the conclusion concern the actual geometric chains. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.proper_toroidal_morphism_factorization.reverse_concatenate"]
theorem properToroidalMorphism_reverseConcatenate
    {Z : Over 𝐒} [IsIntegral Z.left] [IsProper Z.hom] [Smooth Z.hom]
    (U_Z : Z.left.Opens) (U₁ : W₁.left.Opens) (U₂ : W₂.left.Opens)
    (g : Z ⟶ W₁) (f : W₁ ⟶ W₂)
    (hg : IsToroidalMorphism U_Z U₁ g) (hf : IsToroidalMorphism U₁ U₂ f)
    (hFirst : ∃ (ℓ : ℕ), 1 ≤ ℓ ∧
      ∃ (V : Fin (ℓ + 1) → Over 𝐒)
        (hIntegral : ∀ j, IsIntegral (V j).left)
        (hProper : ∀ j, IsProper (V j).hom)
        (hSmooth : ∀ j, Smooth (V j).hom),
        letI : ∀ j, IsIntegral (V j).left := hIntegral
        letI : ∀ j, IsProper (V j).hom := hProper
        letI : ∀ j, Smooth (V j).hom := hSmooth
        ∃ (U : ∀ j, (V j).left.Opens)
          (e₀ : V 0 = Z) (eℓ : V (Fin.last ℓ) = W₁)
          (φ : ∀ j : Fin ℓ, (V j.castSucc).left.PartialIso (V j.succ).left)
          (p : ∀ j, Z.left.RationalMap (V j).left)
          (hDominant : ∀ j, (p j).IsDominant),
          letI : ∀ j, (p j).IsDominant := hDominant
          (∀ j, IsToroidalEmbedding (V j) (U j)) ∧
          U 0 = (eqToHom e₀).left ⁻¹ᵁ U_Z ∧
          U (Fin.last ℓ) = (eqToHom eℓ).left ⁻¹ᵁ U₁ ∧
          p 0 = (eqToHom e₀.symm).left.toRationalMap ∧
          p (Fin.last ℓ) = (g ≫ eqToHom eℓ.symm).left.toRationalMap ∧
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
                  e.hom ≫ C.blowUpπ = b.left))))
    (hSecond : ∃ (ℓ : ℕ), 1 ≤ ℓ ∧
      ∃ (V : Fin (ℓ + 1) → Over 𝐒)
        (hIntegral : ∀ j, IsIntegral (V j).left)
        (hProper : ∀ j, IsProper (V j).hom)
        (hSmooth : ∀ j, Smooth (V j).hom),
        letI : ∀ j, IsIntegral (V j).left := hIntegral
        letI : ∀ j, IsProper (V j).hom := hProper
        letI : ∀ j, Smooth (V j).hom := hSmooth
        ∃ (U : ∀ j, (V j).left.Opens)
          (e₀ : V 0 = Z) (eℓ : V (Fin.last ℓ) = W₂)
          (φ : ∀ j : Fin ℓ, (V j.castSucc).left.PartialIso (V j.succ).left)
          (p : ∀ j, Z.left.RationalMap (V j).left)
          (hDominant : ∀ j, (p j).IsDominant),
          letI : ∀ j, (p j).IsDominant := hDominant
          (∀ j, IsToroidalEmbedding (V j) (U j)) ∧
          U 0 = (eqToHom e₀).left ⁻¹ᵁ U_Z ∧
          U (Fin.last ℓ) = (eqToHom eℓ).left ⁻¹ᵁ U₂ ∧
          p 0 = (eqToHom e₀.symm).left.toRationalMap ∧
          p (Fin.last ℓ) = ((g ≫ f) ≫ eqToHom eℓ.symm).left.toRationalMap ∧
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
                  e.hom ≫ C.blowUpπ = b.left)))) :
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
  obtain ⟨ℓ, hℓ, V, hIntegral, hProper, hSmooth, U, e₀, eℓ, φ, p,
    hDominant, hEmbedding, hU₀, hUℓ, hp₀, hpℓ, hCompose, hStep⟩ :=
      concatenateFactorizationChains U_Z U₁ U₂ g f hg hf hFirst hSecond
  let : ∀ j, IsIntegral (V j).left := hIntegral
  let : ∀ j, IsProper (V j).hom := hProper
  let : ∀ j, Smooth (V j).hom := hSmooth
  let : ∀ j, (p j).IsDominant := hDominant
  obtain ⟨U', p', hDominantWitness, hEmbedding', hUeq, hpEq, hDominant',
    hU₀', hUℓ', hp₀', hpℓ', hCompose'⟩ :=
      transportFactorizationEndpoints hℓ V e₀ eℓ U φ p hDominant hEmbedding
        hCompose hStep U₁ U₂ hU₀ hUℓ hp₀ f hpℓ
  subst U'
  subst p'
  exact ⟨ℓ, hℓ, V, hIntegral, hProper, hSmooth, U, e₀, eℓ, φ, p,
    hDominantWitness, hEmbedding', hU₀', hUℓ', hp₀', hpℓ', hCompose', hStep⟩

/-- A proper toroidal birational morphism of complete nonsingular complex varieties
factors into at least one toroidal isomorphism or smooth-center blowup or blowdown,
with the specified opens, endpoints and rational composition. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.proper_toroidal_morphism_factorization"]
theorem properToroidalMorphism_factorization
    (U₁ : W₁.left.Opens) (U₂ : W₂.left.Opens)
    (f : W₁ ⟶ W₂) (hf : IsToroidalMorphism U₁ U₂ f) :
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
  obtain ⟨Z, hIntegral, hProper, hSmooth, U_Z, g, hg, hgf, hgp, hgfp⟩ :=
    properToroidalMorphism_projectiveDomination U₁ U₂ f hf
  let : IsIntegral Z.left := hIntegral
  let : IsProper Z.hom := hProper
  let : Smooth Z.hom := hSmooth
  have hFirst := properToroidalMorphism_projectiveFactorization U_Z U₁ g hg hgp
  have hSecond := properToroidalMorphism_projectiveFactorization U_Z U₂ (g ≫ f) hgf hgfp
  exact properToroidalMorphism_reverseConcatenate U_Z U₁ U₂ g f hg hf hFirst hSecond

end HodgeAtoms
