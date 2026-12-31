module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.quotient_sequence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.marked_open_condition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.sequence_pieces_cobordant
public import Mathlib.AlgebraicGeometry.Birational.Birational
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.respectsOpen
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility
import HodgeAtoms.Nodes.Concepts.CollapsibilityRanking.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece_index
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.empty_fixed_locus_piece
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.collapsibility_ranking.fixed_component_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.intermediate_quotients_complete
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.intermediate_maps_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.initial_map_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.final_map_compatibility

public section

open AlgebraicGeometry CategoryTheory

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "G" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

namespace HodgeAtoms

/-- The last part of the conclusion of `cobordismFactorization`, for a fixed quotient
sequence: its pieces are cobordant, and the marked open, properness, projectivity and
endpoint conditions hold. Named once so that the main proof elaborates it once. -/
private def cfSeqTail
    {X₁ X₂ : Scheme} (x₁ : X₁ ⟶ S) (x₂ : X₂ ⟶ S)
    [IsIntegral X₁] [QuasiCompact x₁]
    [IsProper x₁] [Smooth x₁]
    [IsIntegral X₂] [QuasiCompact x₂]
    [IsProper x₂] [Smooth x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂) (U : X₁.Opens)
    (V : Scheme) (v : V ⟶ S) (hInt : IsIntegral V) (hSep : IsSeparated v)
    (hFT : LocallyOfFiniteType v) (hQC : QuasiCompact v)
    (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    (hMod : ModObj G (Over.mk v))
    (B : @BirationalCobordism ℂ _ _ V v hInt hSep hFT hQC normal hMod X₁ X₂ x₁ x₂ _ _ _ _ _ _ _ _ φ hφ)
    (_data : @CompactifiedCobordismNodeData ℂ _ _ V v hInt hSep hFT hQC normal hMod X₁ X₂ x₁ x₂ _ _ _ _ _ _ _ _ φ hφ B)
    (χ : @collapsibilityRanking ℂ _ _ V v hInt hSep hFT hQC normal hMod X₁ X₂ x₁ x₂ _ _ _ _ _ _ _ _ φ hφ B)
    (m : ℕ) (a : Fin m → ℤ)
    (c : @RelativeGitChamberCoordinateData V v hInt hSep hFT hQC normal hMod X₁ X₂ x₁ x₂ _ _ _ _ _ _ _ _ φ hφ B _data m a)
    (Seq : @CobordismQuotientSequence V v hInt hSep hFT hQC normal hMod X₁ X₂ x₁ x₂ _ _ _ _ _ _ _ _ φ hφ B _data χ m a c) : Prop :=
                  @sequencePiecesCobordant ℂ _ _ V v hInt hSep hFT hQC normal hMod X₁ X₂ x₁ x₂ _ _ _ _ _ _ _ _ φ hφ B _data χ m
                    (fun k => (Seq.1 k).1) (fun k => (Seq.1 k).2.1) (fun k => (Seq.1 k).2.2.left)
                    (fun j => Seq.2.1 j) ∧
                  letI : IsIntegral V := hInt
                  letI : IsSeparated v := hSep
                  letI : LocallyOfFiniteType v := hFT
                  letI : QuasiCompact v := hQC
                  letI : ModObj G (Over.mk v) := hMod
                  ∃ (UB : (B.sourceOpen ⊓ B.targetOpen).toScheme.Opens),
                    letI := B.geometricMinus.1
                    letI := B.geometricPlus.1
                    markedOpenCondition v normal x₁ x₂ φ hφ B U UB ∧
                    (∀ i : Fin (m + 1), IsProper ((Seq.1 i).2.1.hom ≫ x₂)) ∧
                    (∀ i : Fin (m + 1), IsGrothendieckProjective (Seq.1 i).2.1.hom) ∧
                    (B.kappa1.hom ≫ _data.nativeCompactification.endpoint₁.left ≫
                      _data.nativeCompactification.pi₂.left).toRationalMap =
                        (B.kappa1.hom.toRationalMap).comp φ.toRationalMap ∧
                    (Seq.1 (Fin.last m)).2.1 = Over.mk B.kappa2.hom

/-- The part of the conclusion of `cobordismFactorization` after the compactified data. -/
private def cfTail
    {X₁ X₂ : Scheme} (x₁ : X₁ ⟶ S) (x₂ : X₂ ⟶ S)
    [IsIntegral X₁] [QuasiCompact x₁]
    [IsProper x₁] [Smooth x₁]
    [IsIntegral X₂] [QuasiCompact x₂]
    [IsProper x₂] [Smooth x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂) (U : X₁.Opens)
    (V : Scheme) (v : V ⟶ S) (hInt : IsIntegral V) (hSep : IsSeparated v)
    (hFT : LocallyOfFiniteType v) (hQC : QuasiCompact v)
    (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    (hMod : ModObj G (Over.mk v))
    (B : @BirationalCobordism ℂ _ _ V v hInt hSep hFT hQC normal hMod X₁ X₂ x₁ x₂ _ _ _ _ _ _ _ _ φ hφ)
    (_data : @CompactifiedCobordismNodeData ℂ _ _ V v hInt hSep hFT hQC normal hMod X₁ X₂ x₁ x₂ _ _ _ _ _ _ _ _ φ hφ B) : Prop :=
          (let overlap :=
            (@quotients ℂ _ _ V v hInt hSep hFT hQC normal hMod).2.2.2
              B.sourceOpen B.targetOpen B.sourceOpen_nonempty B.targetOpen_nonempty
              B.sourceOpen_invariant B.targetOpen_invariant
              B.qminus B.qplus B.piMinus B.piPlus
              B.geometricMinus B.geometricPlus B.overlapOpenMinus B.overlapOpenPlus
              B.theta B.theta_compatible
          @respectsOpen ℂ _ B.Qminus B.Qplus X₁ B.geometricMinus.1 B.geometricPlus.1 _ B.qminus x₁ overlap.1 B.kappa1 B.kappa1_over U) ∧
          ∃ (χ : @collapsibilityRanking ℂ _ _ V v hInt hSep hFT hQC normal hMod X₁ X₂ x₁ x₂ _ _ _ _ _ _ _ _ φ hφ B),
            ∃ (m : ℕ) (_hm : 1 ≤ m) (a : Fin m → ℤ),
              ∃ (c : @RelativeGitChamberCoordinateData V v hInt hSep hFT hQC normal hMod X₁ X₂ x₁ x₂ _ _ _ _ _ _ _ _ φ hφ B _data m a),
                ∃ (Seq : @CobordismQuotientSequence V v hInt hSep hFT hQC normal hMod X₁ X₂ x₁ x₂ _ _ _ _ _ _ _ _ φ hφ B _data χ m a c),
                  cfSeqTail x₁ x₂ φ hφ U V v hInt hSep hFT hQC normal hMod B _data χ m a c Seq

/-- The conclusion of `cobordismFactorization`. -/
private def cfGoal
    {X₁ X₂ : Scheme} (x₁ : X₁ ⟶ S) (x₂ : X₂ ⟶ S)
    [IsIntegral X₁] [QuasiCompact x₁]
    [IsProper x₁] [Smooth x₁]
    [IsIntegral X₂] [QuasiCompact x₂]
    [IsProper x₂] [Smooth x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂) (U : X₁.Opens) : Prop :=
    ∃ (V : Scheme) (v : V ⟶ S) (hInt : IsIntegral V) (hSep : IsSeparated v)
      (hFT : LocallyOfFiniteType v) (hQC : QuasiCompact v) (_hSmooth : Smooth v)
      (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
      (hMod : ModObj G (Over.mk v)),
      ∃ (B : @BirationalCobordism ℂ _ _ V v hInt hSep hFT hQC normal hMod X₁ X₂ x₁ x₂ _ _ _ _ _ _ _ _ φ hφ),
        ∃ (_data : @CompactifiedCobordismNodeData ℂ _ _ V v hInt hSep hFT hQC normal hMod X₁ X₂ x₁ x₂ _ _ _ _ _ _ _ _ φ hφ B),
          cfTail x₁ x₂ φ hφ U V v hInt hSep hFT hQC normal hMod B _data

/-- `cobordismFactorization` with its conclusion named. -/
private theorem cfMain
    {X₁ X₂ : Scheme} (x₁ : X₁ ⟶ S) (x₂ : X₂ ⟶ S)
    [IsIntegral X₁] [QuasiCompact x₁]
    [IsProper x₁] [Smooth x₁]
    [IsIntegral X₂] [QuasiCompact x₂]
    [IsProper x₂] [Smooth x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (f : X₁ ⟶ X₂) (hf_over : f ≫ x₂ = x₁) [IsGrothendieckProjective f]
    (hf_rational : f.toRationalMap = φ.toRationalMap)
    (U : X₁.Opens) (hU : U ≤ φ.toPartialMap.domain) :
    cfGoal x₁ x₂ φ hφ U := by
  -- Compactification (smooth carrier, marked open), then the GIT part (ranking, chamber
  -- data, quotient sequence with cobordant pieces), then the properties of the sequence.
  obtain ⟨V, v, hInt, hSep, hFT, hQC, hSm, normal, hMod, B, data, hresp, UB, hUB⟩ :=
    compactificationExists x₁ x₂ φ hφ f hf_over hf_rational U hU
  letI : IsIntegral V := hInt
  letI : IsSeparated v := hSep
  letI : LocallyOfFiniteType v := hFT
  letI : QuasiCompact v := hQC
  letI : Smooth v := hSm
  letI : ModObj G (Over.mk v) := hMod
  obtain ⟨χ, m, hm, a, c, Seq, hSeq⟩ :=
    rankedQuotientSequence_exists v normal x₁ x₂ φ hφ B data
  have hproper := intermediateQuotientsComplete v normal x₁ x₂ φ hφ B data χ m a c Seq
  have hproj : ∀ i : Fin (m + 1), IsGrothendieckProjective (Seq.1 i).2.1.hom := fun i =>
    (intermediateMapsProjective v normal x₁ x₂ φ hφ B data χ m a c Seq i).1
  have hinit := initialMapCompatibility v normal x₁ x₂ φ hφ B data
  have hfin := final_map_compatibility v normal x₁ x₂ φ hφ B data χ m a c Seq (by omega)
  refine ⟨V, v, hInt, hSep, hFT, hQC, hSm, normal, hMod, B, data, ?_⟩
  unfold cfTail
  refine ⟨hresp, χ, m, hm, a, c, Seq, ?_⟩
  unfold cfSeqTail
  exact ⟨hSeq, UB, hUB, hproper, hproj, hinit, hfin⟩

/-- For complete nonsingular `X₁`, `X₂` over `ℂ`, a projective birational morphism
`φ : X₁ → X₂`, and an open `U ⊆ X₁` on which `φ` is an isomorphism, there is a
birational cobordism `B` carried by a smooth `G`-variety `V` together with
compactified-cobordism data, a collapsibility ranking, a quotient sequence
`W₀,…,W_m` cut out by the ranked pieces, each piece a quasi-elementary, relatively
affine birational cobordism for its step and containing `B₋ ∩ B₊` in both its
no-limit opens, and a marked open `U^B`, giving the
factorization of `φ` into the induced birational maps `W_{i-1} ⇢ W_i` with
projective descended maps to `X₂`. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization"]
theorem cobordismFactorization
    {X₁ X₂ : Scheme} (x₁ : X₁ ⟶ S) (x₂ : X₂ ⟶ S)
    [IsIntegral X₁] [QuasiCompact x₁]
    [IsProper x₁] [Smooth x₁]
    [IsIntegral X₂] [QuasiCompact x₂]
    [IsProper x₂] [Smooth x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (f : X₁ ⟶ X₂) (hf_over : f ≫ x₂ = x₁) [IsGrothendieckProjective f]
    (hf_rational : f.toRationalMap = φ.toRationalMap)
    (U : X₁.Opens) (hU : U ≤ φ.toPartialMap.domain) :
    ∃ (V : Scheme) (v : V ⟶ S) (hInt : IsIntegral V) (hSep : IsSeparated v)
      (hFT : LocallyOfFiniteType v) (hQC : QuasiCompact v) (_hSmooth : Smooth v)
      (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
      (hMod : ModObj G (Over.mk v)),
      ∃ (B : @BirationalCobordism ℂ _ _ V v hInt hSep hFT hQC normal hMod X₁ X₂ x₁ x₂ _ _ _ _ _ _ _ _ φ hφ),
        ∃ (_data : @CompactifiedCobordismNodeData ℂ _ _ V v hInt hSep hFT hQC normal hMod X₁ X₂ x₁ x₂ _ _ _ _ _ _ _ _ φ hφ B),
          (let overlap :=
            (@quotients ℂ _ _ V v hInt hSep hFT hQC normal hMod).2.2.2
              B.sourceOpen B.targetOpen B.sourceOpen_nonempty B.targetOpen_nonempty
              B.sourceOpen_invariant B.targetOpen_invariant
              B.qminus B.qplus B.piMinus B.piPlus
              B.geometricMinus B.geometricPlus B.overlapOpenMinus B.overlapOpenPlus
              B.theta B.theta_compatible
          @respectsOpen ℂ _ B.Qminus B.Qplus X₁ B.geometricMinus.1 B.geometricPlus.1 _ B.qminus x₁ overlap.1 B.kappa1 B.kappa1_over U) ∧
          ∃ (χ : @collapsibilityRanking ℂ _ _ V v hInt hSep hFT hQC normal hMod X₁ X₂ x₁ x₂ _ _ _ _ _ _ _ _ φ hφ B),
            ∃ (m : ℕ) (hm : 1 ≤ m) (a : Fin m → ℤ),
              ∃ (c : @RelativeGitChamberCoordinateData V v hInt hSep hFT hQC normal hMod X₁ X₂ x₁ x₂ _ _ _ _ _ _ _ _ φ hφ B _data m a),
                ∃ (Seq : @CobordismQuotientSequence V v hInt hSep hFT hQC normal hMod X₁ X₂ x₁ x₂ _ _ _ _ _ _ _ _ φ hφ B _data χ m a c),
                  @sequencePiecesCobordant ℂ _ _ V v hInt hSep hFT hQC normal hMod X₁ X₂ x₁ x₂ _ _ _ _ _ _ _ _ φ hφ B _data χ m
                    (fun k => (Seq.1 k).1) (fun k => (Seq.1 k).2.1) (fun k => (Seq.1 k).2.2.left)
                    (fun j => Seq.2.1 j) ∧
                  letI : IsIntegral V := hInt
                  letI : IsSeparated v := hSep
                  letI : LocallyOfFiniteType v := hFT
                  letI : QuasiCompact v := hQC
                  letI : ModObj G (Over.mk v) := hMod
                  ∃ (UB : (B.sourceOpen ⊓ B.targetOpen).toScheme.Opens),
                    letI := B.geometricMinus.1
                    letI := B.geometricPlus.1
                    markedOpenCondition v normal x₁ x₂ φ hφ B U UB ∧
                    (∀ i : Fin (m + 1), IsProper ((Seq.1 i).2.1.hom ≫ x₂)) ∧
                    (∀ i : Fin (m + 1), IsGrothendieckProjective (Seq.1 i).2.1.hom) ∧
                    (B.kappa1.hom ≫ _data.nativeCompactification.endpoint₁.left ≫
                      _data.nativeCompactification.pi₂.left).toRationalMap =
                        (B.kappa1.hom.toRationalMap).comp φ.toRationalMap ∧
                    (Seq.1 (Fin.last m)).2.1 = Over.mk B.kappa2.hom := by
  have h := cfMain x₁ x₂ φ hφ f hf_over hf_rational U hU
  exact h

end HodgeAtoms
