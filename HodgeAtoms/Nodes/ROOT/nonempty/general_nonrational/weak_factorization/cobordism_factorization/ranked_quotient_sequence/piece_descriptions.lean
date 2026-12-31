module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limits
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece_index
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_adjacency
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.last_piece_endpoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.source_piece

public section

open AlgebraicGeometry CategoryTheory
open scoped MonObj

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

/-- Two opens of a variety with the same closed points are equal. -/
theorem opens_eq_of_closedPoints {V : Scheme.{0}} (v : V ⟶ 𝐒) [LocallyOfFiniteType v]
    (U U' : V.Opens) (h : ∀ x : closedPoints V, x.val ∈ U ↔ x.val ∈ U') : U = U' := by
  have : JacobsonSpace V := LocallyOfFiniteType.jacobsonSpace v
  have hsub : ∀ (W W' : V.Opens), (∀ x : closedPoints V, x.val ∈ W → x.val ∈ W') → W ≤ W' := by
    intro W W' h' y hy
    by_contra hy'
    obtain ⟨z, ⟨hz, hz'⟩, hzc⟩ := nonempty_inter_closedPoints (Z := (W : Set V) ∩ (W' : Set V)ᶜ)
      ⟨y, hy, hy'⟩ (W.isOpen.isLocallyClosed.inter W'.isOpen.isClosed_compl.isLocallyClosed)
    exact hz' (h' ⟨z, hzc⟩ hz)
  exact le_antisymm (hsub U U' fun x => (h x).1) (hsub U' U fun x => (h x).2)

/-- When the torus has a fixed point, the piece number `j` of the ranked list is the rank-cut
piece at its listed value. -/
theorem exists_rankCutPiece_eq
    {V : Scheme.{0}} (v : V ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ z : V, IsIntegrallyClosed (V.presheaf.stalk z))
    [ModObj 𝐆 (Over.mk v)]
    {X₁ X₂ : Scheme.{0}} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [AlgebraicGeometry.IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (B : BirationalCobordism v normal x₁ x₂ φ hφ)
    (data : CompactifiedCobordismNodeData v normal x₁ x₂ φ hφ B)
    (χ : collapsibilityRanking v normal x₁ x₂ φ hφ B)
    (a : Fin (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).1 → ℤ)
    (hrank : ∀ (j : Fin (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).1) (r : ℤ), (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).2.1 j = some r → r = a j)
    (j : Fin (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).1)
    (hne : letI := ClosedPointAction.action v
      (MulAction.fixedPoints ℂˣ (closedPoints V)).Nonempty) :
    letI := ClosedPointAction.action v
    ∃ ha : ∃ F : ConnectedComponents (MulAction.fixedPoints ℂˣ (closedPoints V)),
        χ.toFun F = a j,
      (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).2.2 j = rankCutPiece v normal x₁ x₂ φ hφ B χ (some (a j)) ha := by
  let := ClosedPointAction.action v
  obtain ⟨o, ho, h1, h2⟩ := rankCutPieceFamily_at v normal x₁ x₂ φ hφ B data χ j
  cases o with
  | none => exact absurd ho hne.ne_empty
  | some r =>
    obtain rfl := hrank j r h1
    exact ⟨ho, h2⟩

/-- A sequence of opens which starts with the source open, ends with the target open and is in
between the no-limit part of the pieces at the far end has, on both sides of every index, the
no-limit parts of the piece. -/
theorem mem_sequence_iff
    {V : Scheme.{0}} (v : V ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ z : V, IsIntegrallyClosed (V.presheaf.stalk z))
    [ModObj 𝐆 (Over.mk v)]
    {X₁ X₂ : Scheme.{0}} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [AlgebraicGeometry.IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (B : BirationalCobordism v normal x₁ x₂ φ hφ)
    (data : CompactifiedCobordismNodeData v normal x₁ x₂ φ hφ B)
    (χ : collapsibilityRanking v normal x₁ x₂ φ hφ B)
    (Uo : Fin ((rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).1 + 1) → V.Opens)
    (h0 : Uo 0 = B.sourceOpen) (hl : Uo (Fin.last _) = B.targetOpen)
    (hmid : ∀ j : Fin (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).1, j.val + 1 < (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).1 → ∀ x : closedPoints V,
      x.val ∈ Uo j.succ ↔
        x.val ∈ (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).2.2 j ∧
          ¬∃ y : closedPoints V, y.val ∈ (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).2.2 j ∧
            (OrbitLimits.construction v normal).val.2.2.2.2.2.1 true x y)
    (j : Fin (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).1) (x : closedPoints V) :
    (x.val ∈ Uo j.castSucc ↔
        x.val ∈ (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).2.2 j ∧
          ¬∃ y : closedPoints V, y.val ∈ (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).2.2 j ∧
            (OrbitLimits.construction v normal).val.2.2.2.2.2.1 false x y) ∧
      (x.val ∈ Uo j.succ ↔
        x.val ∈ (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).2.2 j ∧
          ¬∃ y : closedPoints V, y.val ∈ (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).2.2 j ∧
            (OrbitLimits.construction v normal).val.2.2.2.2.2.1 true x y) := by
  constructor
  · obtain ⟨n, hn⟩ := j
    cases n with
    | zero =>
      change x.val ∈ Uo 0 ↔ _
      rw [h0]
      exact mem_sourceOpen_iff_first_piece v normal x₁ x₂ φ hφ B data χ hn x
    | succ k =>
      change x.val ∈ Uo (Fin.succ ⟨k, by omega⟩) ↔ _
      rw [hmid ⟨k, by omega⟩ hn x]
      exact rankCutPiece_adjacent v normal x₁ x₂ φ hφ B data χ ⟨k, by omega⟩ hn x
  · by_cases h : j.val + 1 < (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).1
    · exact hmid j h x
    · have hj := j.isLt
      have h1 : j.succ = Fin.last _ := Fin.ext (by
        simp only [Fin.val_succ, Fin.val_last]
        omega)
      have h2 : j = ⟨(rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).1 - 1, by omega⟩ :=
        Fin.ext (show j.val = (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).1 - 1 by omega)
      rw [h1, hl, h2]
      exact lastPieceEndpoint v normal x₁ x₂ φ hφ B data χ (by omega) x

end HodgeAtoms
