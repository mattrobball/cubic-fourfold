module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.quotient_sequence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.sequence_pieces_cobordant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.ranked_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.sequence_of_ranking
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.pieces_cobordant
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

public section

open AlgebraicGeometry CategoryTheory

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "G" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

namespace HodgeAtoms

/-- For a birational cobordism `B` with compactified-cobordism data `D` (smooth carrier, complete
nonsingular ends), there are a collapsibility ranking `χ`, a nonempty strictly ranked list of
`m` chamber walls `a`, relative GIT chamber coordinate data `c` for them, and a quotient
sequence for `(χ, m, a, c)` whose consecutive pieces are quasi-elementary relatively affine
birational cobordisms (`sequencePiecesCobordant`). -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence"]
theorem rankedQuotientSequence_exists
    {V : Scheme.{0}} (v : V ⟶ S)
    [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v] [Smooth v]
    (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj G (Over.mk v)]
    {X₁ X₂ : Scheme.{0}} (x₁ : X₁ ⟶ S) (x₂ : X₂ ⟶ S)
    [IsIntegral X₁] [IsProper x₁] [Smooth x₁]
    [IsIntegral X₂] [IsProper x₂] [Smooth x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (B : BirationalCobordism v normal x₁ x₂ φ hφ)
    (D : CompactifiedCobordismNodeData v normal x₁ x₂ φ hφ B) :
    ∃ (χ : collapsibilityRanking v normal x₁ x₂ φ hφ B) (m : ℕ) (_hm : 1 ≤ m) (a : Fin m → ℤ)
      (c : RelativeGitChamberCoordinateData v normal x₁ x₂ φ hφ B D m a)
      (Seq : CobordismQuotientSequence v normal x₁ x₂ φ hφ B D χ m a c),
      sequencePiecesCobordant v normal x₁ x₂ φ hφ B D χ m
        (fun k => (Seq.1 k).1) (fun k => (Seq.1 k).2.1) (fun k => (Seq.1 k).2.2.left)
        (fun j => Seq.2.1 j) := by
  refine (exists_rankedSequenceData v normal x₁ x₂ φ hφ B D).elim fun χ h => h.elim fun a H => ?_
  refine H.2.2.2.2.2.elim fun c => ?_
  refine (nonempty_quotientSequence_of_ranking v normal x₁ x₂ φ hφ B D χ a c H.2.1
    (fun z => H.1 _ z) H.2.2.1 H.2.2.2.1 H.2.2.2.2.1).elim fun Seq => ?_
  refine ⟨χ, _, H.2.1, a, c, Seq, ?_⟩
  refine Seq.2.2.2.1.elim fun hm hpieces => ?_
  exact sequencePiecesCobordant_of_terms v normal x₁ x₂ φ hφ B D χ (fun z => H.1 _ z)
    (D.nativeCompactification.compactification.j ≫ D.nativeCompactification.pi₂.left)
    Seq.1 Seq.2.1 (fun j x => (hpieces j).2.2.1 x) Seq.2.2.2.2.1 Seq.2.2.2.2.2.2.2

end HodgeAtoms
