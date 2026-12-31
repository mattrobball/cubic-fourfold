module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_birational_map
public import Hironaka.Scheme.BlowUp.Defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_birational_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.smooth_common_toroidal_resolution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.proper_toroidal_morphism_factorization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.proper_toroidal_morphism_factorization.reverse_concatenate.concatenate_factorization_chains

public section

open AlgebraicGeometry CategoryTheory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

/-- Every toroidal birational map between complete nonsingular complex varieties factors
into toroidal isomorphisms and smooth-center blowups or blowdowns, with every step an
isomorphism on the specified toroidal open. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization"]
theorem HodgeAtoms.geometricToroidalFactorization
    {W₁ W₂ : Over 𝐒}
    [IsIntegral W₁.left] [IsProper W₁.hom] [Smooth W₁.hom]
    [IsIntegral W₂.left] [IsProper W₂.hom] [Smooth W₂.hom]
    (U₁ : W₁.left.Opens) (U₂ : W₂.left.Opens)
    (ψ : {ψ : W₁.left.RationalMap W₂.left // HodgeAtoms.IsToroidalBirationalMap U₁ U₂ ψ}) :
    -- A toroidal birational map is a birational map, hence dominant; this is derived
    -- from its bundled partial isomorphism, not assumed.
    letI hψDominant : ψ.val.IsDominant := by
      exact HodgeAtoms.IsToroidalBirationalMap.isDominant ψ.property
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
          (∀ j, HodgeAtoms.IsToroidalEmbedding (V j) (U j)) ∧
          U 0 = (eqToHom e₀).left ⁻¹ᵁ U₁ ∧
          U (Fin.last ℓ) = (eqToHom eℓ).left ⁻¹ᵁ U₂ ∧
          p 0 = (eqToHom e₀.symm).left.toRationalMap ∧
          p (Fin.last ℓ) =
            (@Scheme.RationalMap.comp W₁.left W₂.left (V (Fin.last ℓ)).left inferInstance inferInstance
              ψ.val hψDominant (eqToHom eℓ.symm).left.toRationalMap) ∧
          (∀ j : Fin ℓ,
            p j.succ = (p j.castSucc).comp (φ j).toRationalMap) ∧
          (∀ j : Fin ℓ,
            (φ j).IsOver (V j.castSucc).hom (V j.succ).hom ∧
            (φ j).source = U j.castSucc ∧
            (φ j).target = U j.succ ∧
            HodgeAtoms.IsToroidalBirationalMap (U j.castSucc) (U j.succ)
              (φ j).toRationalMap ∧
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
  -- A smooth complete toroidal Z dominating both sides, with ψ ∘ z₁ = z₂.
  obtain ⟨Z, hZP, hZS, hZI, hZsep, hZft, hZqc, U_Z, _hEZ, z₁, z₂, hd₁, hz₁, hz₂,
    -, -, -, -, hcomp⟩ :=
    HodgeAtoms.smoothCommonToroidalResolution U₁ U₂ ‹Smooth W₁.hom› ‹Smooth W₂.hom› ψ
  have : IsIntegral Z.left := hZI
  have : IsProper Z.hom := hZP
  have : Smooth Z.hom := hZS
  have : ψ.val.IsDominant := HodgeAtoms.IsToroidalBirationalMap.isDominant ψ.property
  -- Factor both proper toroidal morphisms, reverse the first chain and concatenate.
  have hFirst := HodgeAtoms.properToroidalMorphism_factorization U_Z U₁ z₁ hz₁
  have hSecond := HodgeAtoms.properToroidalMorphism_factorization U_Z U₂ z₂ hz₂
  exact HodgeAtoms.concatenateFactorizationChainsRational U_Z U₁ U₂ z₁ z₂ hz₁ ψ.val hcomp
    hFirst hSecond
