module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.RankCutPiece
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece.rank_values
public import TauCeti.Topology.NoetherianSpace.ConnectedComponents
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

section

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

/-- Over an algebraically closed field `K`, for compactified-cobordism data with open birational
cobordism `B` and a strict integer ranking `χ` of the connected components of its fixed closed-point
locus, return the number of pieces `m`, the ordered list of distinct rank values
`a_0 < ⋯ < a_{m-1}` (with `m = 1` and `none` when the fixed closed-point locus is empty), and the
corresponding rank-cut open subschemes `B_{a_i}` of `B`. These components correspond canonically
to the connected components of the scheme-theoretic fixed locus `B^{G_m}`. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece"]
noncomputable def rankCutPieceFamily
    {V : Scheme} (v : V ⟶ 𝐒)
    [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk v)]
    {X₁ X₂ : Scheme} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (B : BirationalCobordism v normal x₁ x₂ φ hφ)
    (_D : CompactifiedCobordismNodeData v normal x₁ x₂ φ hφ B)
    (χ : collapsibilityRanking v normal x₁ x₂ φ hφ B) :
    Σ m : ℕ, (Fin m → Option ℤ) × (Fin m → V.Opens) := by
  letI : MulAction Kˣ (closedPoints V) := ClosedPointAction.action v
  haveI : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian v
  haveI : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace v
  haveI : IsNoetherian V := ⟨⟩
  haveI : TopologicalSpace.NoetherianSpace V := inferInstance
  haveI : TopologicalSpace.NoetherianSpace (closedPoints V) := inferInstance
  haveI : TopologicalSpace.NoetherianSpace ↥(MulAction.fixedPoints Kˣ (closedPoints V)) :=
    inferInstance
  have hfinComp :
      Finite (ConnectedComponents ↥(MulAction.fixedPoints Kˣ (closedPoints V))) :=
    TauCeti.finite_connectedComponents_of_noetherianSpace
  have hfin : (Set.range χ.toFun).Finite := Set.finite_range χ.toFun
  let vals := rankValues χ.toFun hfin
  have ha : ∀ i : Fin vals.1,
      match vals.2 i with
      | none => MulAction.fixedPoints Kˣ (closedPoints V) = ∅
      | some r =>
          ∃ F : ConnectedComponents ↥(MulAction.fixedPoints Kˣ (closedPoints V)), χ.toFun F = r := by
    suffices ∀ (p : Σ m : ℕ, Fin m → Option ℤ), p = vals → ∀ i : Fin p.1,
        match p.2 i with
        | none => MulAction.fixedPoints Kˣ (closedPoints V) = ∅
        | some r =>
            ∃ F : ConnectedComponents ↥(MulAction.fixedPoints Kˣ (closedPoints V)), χ.toFun F = r from
      this vals rfl
    intro p hp
    by_cases h : Nonempty (ConnectedComponents ↥(MulAction.fixedPoints Kˣ (closedPoints V)))
    · simp only [vals, rankValues, h, ↓reduceDIte] at hp
      subst hp
      intro i
      exact hfin.mem_toFinset.mp (Finset.orderEmbOfFin_mem _ _ _)
    · simp only [vals, rankValues, h, ↓reduceDIte] at hp
      subst hp
      intro _
      exact Set.eq_empty_iff_forall_notMem.mpr fun x hx =>
        h ⟨ConnectedComponents.mk ⟨x, hx⟩⟩
  exact ⟨vals.1, vals.2, fun i =>
    rankCutPiece v normal x₁ x₂ φ hφ B χ (vals.2 i) (ha i)⟩

end

end HodgeAtoms
