module

public import HodgeAtoms.Nodes.Concepts.RankCutPiece
import all HodgeAtoms.Nodes.Concepts.RankCutPiece

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

/-- The rank-cut piece at a value `a` is the open obtained from
`rankCutPiece_open_exists`: when `a = none` it is the whole cobordism, and when
`a = some r` its closed points are those outside the repelling strata of rank
below `r` and the attracting strata of rank above `r`. -/
theorem rankCutPiece_spec
    {V : Scheme} (v : V ⟶ 𝐒)
    [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk v)]
    {X₁ X₂ : Scheme} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (B : BirationalCobordism v normal x₁ x₂ φ hφ)
    (χ : collapsibilityRanking v normal x₁ x₂ φ hφ B)
    (a : Option ℤ)
    (ha : letI := ClosedPointAction.action v
      match a with
      | none => MulAction.fixedPoints Kˣ (closedPoints V) = ∅
      | some r => ∃ F : ConnectedComponents (MulAction.fixedPoints Kˣ (closedPoints V)),
          χ.toFun F = r) :
    letI := ClosedPointAction.action v
    match a with
    | none => rankCutPiece v normal x₁ x₂ φ hφ B χ none ha = ⊤
    | some r =>
      ∀ x : closedPoints V,
        x.val ∈ rankCutPiece v normal x₁ x₂ φ hφ B χ (some r) ha ↔
          (∀ F : ConnectedComponents (MulAction.fixedPoints Kˣ (closedPoints V)),
            χ.toFun F < r → x ∉ (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.2.2.1 F) ∧
          (∀ F : ConnectedComponents (MulAction.fixedPoints Kˣ (closedPoints V)),
            r < χ.toFun F → x ∉ (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.2.1 F) := by
  cases a with
  | none =>
    exact Classical.choose_spec (rankCutPiece_open_exists v normal x₁ x₂ φ hφ B χ
      none ha)
  | some r =>
    exact Classical.choose_spec (rankCutPiece_open_exists v normal x₁ x₂ φ hφ B χ
      (some r) ha)

end HodgeAtoms
