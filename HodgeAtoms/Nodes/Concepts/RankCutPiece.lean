module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import HodgeAtoms.Nodes.Concepts.CollapsibilityRanking
public import HodgeAtoms.Nodes.Concepts.RankCutPieceChild1

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

/-- For a birational G_m-cobordism datum on a normal variety over an algebraically closed field,
with a strict integer ranking `χ` of the connected components of its fixed closed-point locus and
an attained rank `a` (or `none` when the fixed closed-point locus is empty), the open subscheme
obtained by deleting the negative-limit strata of rank below `a` and the positive-limit strata of
rank above `a`; when the fixed closed-point locus is empty, the sole piece is the entire
cobordism. (AKMW, §2.2.) -/
@[blueprint "change.1dc4db5a19ac0feeb74ea26c"]
noncomputable def rankCutPiece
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
    (a : Option ℤ) :
    letI := ClosedPointAction.action v;
      (ha : match a with
        | none => MulAction.fixedPoints Kˣ (closedPoints V) = ∅
        | some r => ∃ F : ConnectedComponents (MulAction.fixedPoints Kˣ (closedPoints V)),
            χ.toFun F = r) →
      V.Opens := by
  letI := ClosedPointAction.action v
  intro ha
  exact Classical.choose (rankCutPiece_open_exists v normal x₁ x₂ φ hφ B χ a ha)

end HodgeAtoms
