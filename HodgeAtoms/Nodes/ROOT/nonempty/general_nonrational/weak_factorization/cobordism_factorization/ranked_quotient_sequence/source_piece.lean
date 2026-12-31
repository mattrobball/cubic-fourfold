module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.first_piece_endpoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece_index
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_adjacency
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.fixed_point_self_limit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.boundary_limit_weight_bound
import HodgeAtoms.Nodes.Concepts.RankCutPiece.api

public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

/-- The source open is the part of the first rank-cut piece with no limit in the piece at
the near end. -/
theorem mem_sourceOpen_iff_first_piece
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
    (h : 0 < (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).1)
    (x : closedPoints V) :
    x.val ∈ B.sourceOpen ↔
      x.val ∈ (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).2.2 ⟨0, h⟩ ∧
      ¬∃ y : closedPoints V,
        y.val ∈ (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).2.2 ⟨0, h⟩ ∧
        (OrbitLimits.construction v normal).val.2.2.2.2.2.1 false x y := by
  let := ClosedPointAction.action v
  obtain ⟨_, hsrc, hmin⟩ := firstPieceEndpoint v normal x₁ x₂ φ hφ B data χ
  have hends := sourceOpenTargetOpen_endpointWeight v normal x₁ x₂ φ hφ B data
  have hno : ∀ z : closedPoints V, z.val ∈ B.sourceOpen ↔
      ¬∃ y : closedPoints V, (OrbitLimits.construction v normal).val.2.2.2.2.2.1 false z y :=
    hends.1
  have hsub : ∀ z : V, z ∈ B.sourceOpen →
      z ∈ (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).2.2 ⟨0, h⟩ :=
    fun z hz => ((Set.ext_iff.1 hsrc z).2 hz).2
  refine ⟨fun hx => ⟨hsub _ hx, fun ⟨y, _, hy⟩ => (hno x).1 hx ⟨y, hy⟩⟩, ?_⟩
  rintro ⟨hx, hn⟩
  rw [hno x]
  rintro ⟨y, hy⟩
  refine hn ⟨y, ?_, hy⟩
  have hfix : y ∈ MulAction.fixedPoints ℂˣ (closedPoints V) :=
    orbitLimit_fixed v normal false x y hy
  have hatt : ∀ (F : ConnectedComponents (MulAction.fixedPoints ℂˣ (closedPoints V)))
      (z : closedPoints V),
      z ∈ (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.2.1 F ↔
        ∃ w : MulAction.fixedPoints ℂˣ (closedPoints V), ConnectedComponents.mk w = F ∧
          (OrbitLimits.construction v normal).val.2.2.2.2.2.1 false z w.val := by
    intro F z
    rw [(OrbitLimits.construction v normal).property.1]
    exact Iff.rfl
  obtain ⟨a, ha, h2, h3⟩ := rankCutPieceFamily_at v normal x₁ x₂ φ hφ B data χ ⟨0, h⟩
  rw [h3] at hx ⊢
  cases a with
  | none => exact absurd hfix (by rw [ha]; exact id)
  | some r =>
    have spec := rankCutPiece_spec v normal x₁ x₂ φ hφ B χ (some r) ha
    have low : ∀ F : ConnectedComponents (MulAction.fixedPoints ℂˣ (closedPoints V)),
        r ≤ χ.toFun F := by
      intro F
      obtain ⟨k, hk, -⟩ := rankCutPieceFamily_index v normal x₁ x₂ φ hφ B data χ
        (χ.toFun F) ⟨F, rfl⟩
      exact hmin k r (χ.toFun F) h2 hk
    have hG : χ.toFun (ConnectedComponents.mk ⟨y, hfix⟩) ≤ r :=
      not_lt.1 fun hlt => ((spec x).1 hx).2 _ hlt ((hatt _ x).2 ⟨⟨y, hfix⟩, rfl, hy⟩)
    refine (spec y).2 ⟨fun F hF => absurd hF (not_lt.2 (low F)), fun F hF hmem => ?_⟩
    obtain ⟨w, hw, hyw⟩ := (hatt F y).1 hmem
    have hself : (OrbitLimits.construction v normal).val.2.2.2.2.2.1 false y y :=
      fixedPoint_selfLimit v normal false y hfix
    have hwy : w = ⟨y, hfix⟩ :=
      Subtype.ext ((OrbitLimits.construction v normal).property.2.2.2.2.2.2.2.2.1
        false y w.val y hyw hself)
    rw [← hw, hwy] at hF
    exact absurd (lt_of_lt_of_le hF hG) (lt_irrefl _)

end HodgeAtoms
