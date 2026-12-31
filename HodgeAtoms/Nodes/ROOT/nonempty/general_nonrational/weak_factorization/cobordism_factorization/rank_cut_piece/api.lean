module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece_index

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

section

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

/-- The member of the rank-cut family at index `i` is the rank-cut piece at the
listed rank value `a`, with its attainment hypothesis. -/
theorem rankCutPieceFamily_at
    {V : Scheme} (v : V ⟶ 𝐒)
    [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk v)]
    {X₁ X₂ : Scheme} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (B : BirationalCobordism v normal x₁ x₂ φ hφ)
    (D : CompactifiedCobordismNodeData v normal x₁ x₂ φ hφ B)
    (χ : collapsibilityRanking v normal x₁ x₂ φ hφ B)
    (i : Fin (rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).1) :
    letI := ClosedPointAction.action v
    ∃ (a : Option ℤ)
      (ha : match a with
        | none => MulAction.fixedPoints Kˣ (closedPoints V) = ∅
        | some r => ∃ F : ConnectedComponents (MulAction.fixedPoints Kˣ (closedPoints V)),
            χ.toFun F = r),
      (rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).2.1 i = a ∧
        (rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).2.2 i =
          rankCutPiece v normal x₁ x₂ φ hφ B χ a ha := by
  exact ⟨_, _, rfl, rfl⟩

/-- Consecutive members of the rank-cut family are listed at attained ranks `r < s`, and no
connected component of the fixed closed-point locus has rank strictly between `r` and `s`. -/
theorem rankCutPieceFamily_adjacent
    {V : Scheme} (v : V ⟶ 𝐒)
    [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk v)]
    {X₁ X₂ : Scheme} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (B : BirationalCobordism v normal x₁ x₂ φ hφ)
    (D : CompactifiedCobordismNodeData v normal x₁ x₂ φ hφ B)
    (χ : collapsibilityRanking v normal x₁ x₂ φ hφ B)
    (i : Fin (rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).1)
    (h : i.val + 1 < (rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).1) :
    letI := ClosedPointAction.action v
    ∃ r s : ℤ, (rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).2.1 i = some r ∧
      (rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).2.1 ⟨i.val + 1, h⟩ = some s ∧ r < s ∧
      ∀ F : ConnectedComponents (MulAction.fixedPoints Kˣ (closedPoints V)),
        ¬ (r < χ.toFun F ∧ χ.toFun F < s) := by
  let : MulAction Kˣ (closedPoints V) := ClosedPointAction.action v
  have : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian v
  have : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace v
  have : IsNoetherian V := ⟨⟩
  have : TopologicalSpace.NoetherianSpace V := inferInstance
  have : TopologicalSpace.NoetherianSpace (closedPoints V) := inferInstance
  have : TopologicalSpace.NoetherianSpace ↥(MulAction.fixedPoints Kˣ (closedPoints V)) :=
    inferInstance
  have : Finite (ConnectedComponents ↥(MulAction.fixedPoints Kˣ (closedPoints V))) :=
    TauCeti.finite_connectedComponents_of_noetherianSpace
  exact rankValues_adjacent χ.toFun (Set.finite_range χ.toFun) i h

end

end HodgeAtoms
