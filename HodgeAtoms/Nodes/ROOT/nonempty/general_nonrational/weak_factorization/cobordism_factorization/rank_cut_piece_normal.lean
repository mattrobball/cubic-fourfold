module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

section

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

/-- For every compactified-cobordism datum over an algebraically closed field `K`, every strict
ranking `χ`, and every index `0 ≤ i < m` in the rank-cut construction, every local ring of `B_{a_i}`
is integrally closed. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece_normal"]
theorem rankCutPiece_normal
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
    ∀ x : ((rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).2.2 i).toScheme,
      IsIntegrallyClosed
        (((rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).2.2 i).toScheme.presheaf.stalk x) := by
  intro x
  let U := (rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).2.2 i
  haveI : IsIntegrallyClosed (V.presheaf.stalk (U.ι x)) := normal (U.ι x)
  exact IsIntegrallyClosed.of_equiv
    (CategoryTheory.Iso.commRingCatIsoToRingEquiv (asIso (U.ι.stalkMap x)))

end

end HodgeAtoms
