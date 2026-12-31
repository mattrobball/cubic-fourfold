module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.sequence_piece_cobordism
public import HodgeAtoms.Nodes.Concepts.CollapsibilityRanking
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

section

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

/-- Over an algebraically closed field `K`, a chain of opens `Uo k` of `V` with quotient maps
`q k : Uo k → W k` over `X₂` and steps `f j : W_j ⇢ W_{j+1}` has one rank-cut piece for each of
its `m` steps, and piece `j` realizes step `j` with these opens and quotient maps. Schemes are in
universe 0, as in the cobordism providers. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.sequence_pieces_cobordant"]
def sequencePiecesCobordant
    {V : Scheme.{0}} (v : V ⟶ 𝐒)
    [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ z : V, IsIntegrallyClosed (V.presheaf.stalk z))
    [ModObj 𝐆 (Over.mk v)]
    {X₁ X₂ : Scheme.{0}} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (B : BirationalCobordism v normal x₁ x₂ φ hφ)
    (D : CompactifiedCobordismNodeData v normal x₁ x₂ φ hφ B)
    (χ : collapsibilityRanking v normal x₁ x₂ φ hφ B)
    (m : ℕ) (Uo : Fin (m + 1) → V.Opens) (W : Fin (m + 1) → Over X₂)
    (q : ∀ k, (Uo k).toScheme ⟶ (W k).left)
    (f : ∀ j : Fin m, (W j.castSucc).left.PartialIso (W j.succ).left) : Prop :=
  ∃ hcard : m = (rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).1,
    ∀ j : Fin m,
      sequencePieceCobordism v normal x₁ x₂ φ hφ B D χ (Fin.cast hcard j)
        (Uo j.castSucc) (Uo j.succ) (W j.castSucc).hom (W j.succ).hom
        (q j.castSucc) (q j.succ) (f j)

end

end HodgeAtoms
