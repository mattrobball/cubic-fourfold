module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_birational_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.blowup_chain
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.projective_to
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain_public.FactorChain
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.blowup_chain_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.projective_segment.torified_piece_chain.toroidal_chain
import TauCeti.AlgebraicGeometry.Birational.PartialIso
import TauCeti.AlgebraicGeometry.Birational.Composition
import TauCeti.AlgebraicGeometry.Noetherian

public section

open AlgebraicGeometry CategoryTheory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- One torified piece over `B` gives a factor chain: from the stage `Y₁` (marked by the
preimage of `UB`, map from the base `p₁` with `p₁⁻¹φ = τ ∘ g₁`) up the blowup chain to `Z₁`,
through the toroidal factorization of `Z₁ ⇢ Z₂`, and down the blowup chain to `Y₂`, all stages
projective over `T`, ending with a map from the base `p₂` with `p₂⁻¹φ = τ ∘ g₂`. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.projective_segment.torified_piece_chain"]
theorem projectiveSegment_torifiedPieceChain
    {Xb T B : Over 𝐒} [IsIntegral Xb.left] [IsIntegral T.left] [IsProper T.hom] [Smooth T.hom]
    (φ : Xb.left.PartialIso T.left) (τ : B.left ⟶ T.left) (hτ : IsGrothendieckProjective τ)
    (hτover : τ ≫ T.hom = B.hom) (UB : B.left.Opens)
    {Y₁ Y₂ : Over 𝐒}
    (hY₁ : IsIntegral Y₁.left ∧ IsProper Y₁.hom ∧ Smooth Y₁.hom ∧
        Scheme.IsSeparated Y₁.left ∧ FiniteType Y₁.hom)
    (hY₂ : IsIntegral Y₂.left ∧ IsProper Y₂.hom ∧ Smooth Y₂.hom ∧
        Scheme.IsSeparated Y₂.left ∧ FiniteType Y₂.hom)
    (g₁ : Y₁.left ⟶ B.left) (g₂ : Y₂.left ⟶ B.left)
    (hg₁ : g₁ ≫ B.hom = Y₁.hom) (hg₂ : g₂ ≫ B.hom = Y₂.hom)
    (hg₁proj : IsGrothendieckProjective g₁) (hg₂proj : IsGrothendieckProjective g₂)
    (hg₁iso : IsIso (g₁ ∣_ UB)) (hg₂iso : IsIso (g₂ ∣_ UB))
    (hpiece : ∃ (Z₁ Z₂ : Over 𝐒)
          (hZ₁ : IsIntegral Z₁.left ∧ IsProper Z₁.hom ∧ Smooth Z₁.hom ∧
        Scheme.IsSeparated Z₁.left ∧ FiniteType Z₁.hom)
          (hZ₂ : IsIntegral Z₂.left ∧ IsProper Z₂.hom ∧ Smooth Z₂.hom ∧
        Scheme.IsSeparated Z₂.left ∧ FiniteType Z₂.hom)
          (r₁ : Z₁.left ⟶ (Y₁).left) (r₂ : Z₂.left ⟶ (Y₂).left)
          (hr₁ : Z₁.hom = r₁ ≫ (Y₁).hom) (hr₂ : Z₂.hom = r₂ ≫ (Y₂).hom),
          Nonempty (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.blowup_chain
            (Y₁).left Z₁.left (Y₁).hom Z₁.hom hY₁.1 hY₁.2.2.2.1 hY₁.2.2.2.2 hY₁.2.2.1
            hZ₁.1 hZ₁.2.2.2.1 hZ₁.2.2.2.2 hZ₁.2.2.1 r₁ hr₁ (g₁ ⁻¹ᵁ UB)) ∧
          Nonempty (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.blowup_chain
            (Y₂).left Z₂.left (Y₂).hom Z₂.hom hY₂.1 hY₂.2.2.2.1 hY₂.2.2.2.2 hY₂.2.2.1
            hZ₂.1 hZ₂.2.2.2.1 hZ₂.2.2.2.2 hZ₂.2.2.1 r₂ hr₂ (g₂ ⁻¹ᵁ UB)) ∧
          ∃ (UZ₁ : Z₁.left.Opens) (UZ₂ : Z₂.left.Opens) (ψ' : Z₁.left.RationalMap Z₂.left)
            (hdom : ψ'.IsDominant),
            (letI := hZ₁.1; letI := hZ₁.2.1; letI := hZ₂.1; letI := hZ₂.2.1; IsToroidalBirationalMap UZ₁ UZ₂ ψ') ∧
            (r₁ ≫ g₁) ⁻¹ᵁ UB ≤ UZ₁ ∧ (r₂ ≫ g₂) ⁻¹ᵁ UB ≤ UZ₂ ∧
            (letI := hZ₁.1; letI := hZ₂.1; haveI := hdom; ψ'.comp (r₂ ≫ g₂).toRationalMap = (r₁ ≫ g₁).toRationalMap))
    (p₁ : Xb.left.PartialIso Y₁.left)
    (hp₁ : (p₁.symm.trans φ).toRationalMap = (g₁ ≫ τ).toRationalMap) :
    ∃ p₂ : Xb.left.PartialIso Y₂.left,
      (p₂.symm.trans φ).toRationalMap = (g₂ ≫ τ).toRationalMap ∧
      FactorChain (fun s : FactorStage 𝐒 Xb =>
          StageProjectiveTo s.obj T (s.fromBase.symm.trans φ).toRationalMap)
        ⟨Y₁, hY₁.1, hY₁.2.1, hY₁.2.2.1, g₁ ⁻¹ᵁ UB, p₁⟩
        ⟨Y₂, hY₂.1, hY₂.2.1, hY₂.2.2.1, g₂ ⁻¹ᵁ UB, p₂⟩ := by
  -- Up the blowup chain to `Z₁`, across by toroidal factorization to `Z₂`, down to `Y₂`.
  obtain ⟨Z₁, Z₂, hZ₁, hZ₂, r₁, r₂, hr₁, hr₂, ⟨c₁⟩, ⟨c₂⟩, UZ₁, UZ₂, ψ', hdom, hψ', hUZ₁, hUZ₂,
    hcompat⟩ := hpiece
  have hG₁ : IsGrothendieckProjective (g₁ ≫ τ) := by
    haveI := hτ
    haveI := hg₁proj
    haveI : IsNoetherian T.left := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType T.hom
    exact «ROOT.nonempty.general_nonrational.weak_factorization.projective_composition».2 g₁ τ
  have hG₁over : (g₁ ≫ τ) ≫ T.hom = Y₁.hom := by
    rw [Category.assoc, hτover, hg₁]
  obtain ⟨pZ₁, -, hpZ₁, hc₁⟩ := factorChain_blowupChain_up φ hY₁ hZ₁ (g₁ ≫ τ) hG₁ hG₁over
    (g₁ ⁻¹ᵁ UB) r₁ hr₁ c₁ p₁ hp₁
  have hpZ₁' : (pZ₁.symm.trans φ).toRationalMap = ((r₁ ≫ g₁) ≫ τ).toRationalMap := by
    rw [hpZ₁, Category.assoc]
  -- Across: the toroidal factorization of `ψ'` (AKMW 4.3, toroidal_factorization), with marks
  -- `r₁⁻¹g₁⁻¹(UB)` carried to `r₂⁻¹g₂⁻¹(UB)` and stages projective over `T`.
  obtain ⟨pZ₂, hpZ₂, hc₂⟩ : ∃ pZ₂ : Xb.left.PartialIso Z₂.left,
      (pZ₂.symm.trans φ).toRationalMap = ((r₂ ≫ g₂) ≫ τ).toRationalMap ∧
      FactorChain (fun s : FactorStage 𝐒 Xb =>
          StageProjectiveTo s.obj T (s.fromBase.symm.trans φ).toRationalMap)
        ⟨Z₁, hZ₁.1, hZ₁.2.1, hZ₁.2.2.1, r₁ ⁻¹ᵁ g₁ ⁻¹ᵁ UB, pZ₁⟩
        ⟨Z₂, hZ₂.1, hZ₂.2.1, hZ₂.2.2.1, r₂ ⁻¹ᵁ g₂ ⁻¹ᵁ UB, pZ₂⟩ :=
    projectiveSegment_toroidalChain φ τ hτ hτover UB hY₁ hZ₁ g₁ hg₁ hg₁proj r₁ hr₁ c₁
      hY₂ hZ₂ g₂ hg₂ hg₂proj r₂ hr₂ c₂ UZ₁ UZ₂ ψ' hdom hψ' hUZ₁ hUZ₂ hcompat pZ₁ hpZ₁'
  have hG₂ : IsGrothendieckProjective (g₂ ≫ τ) := by
    haveI := hτ
    haveI := hg₂proj
    haveI : IsNoetherian T.left := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType T.hom
    exact «ROOT.nonempty.general_nonrational.weak_factorization.projective_composition».2 g₂ τ
  have hG₂over : (g₂ ≫ τ) ≫ T.hom = Y₂.hom := by
    rw [Category.assoc, hτover, hg₂]
  have hpZ₂' : (pZ₂.symm.trans φ).toRationalMap = (r₂ ≫ (g₂ ≫ τ)).toRationalMap := by
    rw [hpZ₂, Category.assoc]
  obtain ⟨p₂, -, hp₂, hc₃⟩ := factorChain_blowupChain_down φ hY₂ hZ₂ (g₂ ≫ τ) hG₂ hG₂over
    (g₂ ⁻¹ᵁ UB) r₂ hr₂ c₂ pZ₂ hpZ₂'
  exact ⟨p₂, hp₂, FactorChain.trans (FactorChain.trans hc₁ hc₂) hc₃⟩

end HodgeAtoms
