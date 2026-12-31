module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.RankCutPiece.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.scheme_fixed_locus
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.collapsibility_ranking.fixed_component_equiv

public section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

section

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

/-- If the scheme-theoretic fixed locus `B^{G_m}` is empty, the rank-cut
convention has `m = 1` and its unique piece is `B_{a₀} = B` (the whole
cobordism `⊤`), with formal rank value `none`. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.empty_fixed_locus_piece"]
theorem emptyFixedLocusPiece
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
    (rep : ∃ (F : Over 𝐒) (i : F ⟶ Over.mk v),
      IsClosedImmersion i.left ∧
      ∀ (T : Over 𝐒) (f : T ⟶ Over.mk v),
        f ∈ (fixedPointFunctor 𝐆 (Over.mk v)).obj (Opposite.op T) ↔
          ∃ g : T ⟶ F, g ≫ i = f)
    (hEmpty : IsEmpty (schemeFixedLocus 𝐆 (Over.mk v) rep).left) :
    let family := rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ
    family.1 = 1 ∧
      ∀ i : Fin family.1, family.2.1 i = none ∧ family.2.2 i = ⊤ := by
  let : MulAction Kˣ (closedPoints V) := ClosedPointAction.action v
  have hNoComp :
      ¬ Nonempty (ConnectedComponents ↥(MulAction.fixedPoints Kˣ (closedPoints V))) := by
    rintro ⟨c⟩
    obtain ⟨z, -⟩ := ConnectedComponents.surjective_coe ((fixedComponentEquiv v rep).symm c)
    exact hEmpty.false z
  have : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian v
  have : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace v
  have : IsNoetherian V := ⟨⟩
  have : TopologicalSpace.NoetherianSpace V := inferInstance
  have : TopologicalSpace.NoetherianSpace (closedPoints V) := inferInstance
  have : TopologicalSpace.NoetherianSpace ↥(MulAction.fixedPoints Kˣ (closedPoints V)) :=
    inferInstance
  have hfinComp :
      Finite (ConnectedComponents ↥(MulAction.fixedPoints Kˣ (closedPoints V))) :=
    TauCeti.finite_connectedComponents_of_noetherianSpace
  have hfin : (Set.range χ.toFun).Finite := Set.finite_range χ.toFun
  have hvals : ∀ p : Σ m : ℕ, Fin m → Option ℤ, p = rankValues χ.toFun hfin →
      p.1 = 1 ∧ ∀ j : Fin p.1, p.2 j = none := by
    intro p hp
    simp only [rankValues, hNoComp, ↓reduceDIte] at hp
    subst hp
    exact ⟨rfl, fun _ => rfl⟩
  obtain ⟨hcard, hnone⟩ := hvals _ rfl
  have key : ∀ (o : Option ℤ)
      (ho : match o with
        | none => MulAction.fixedPoints Kˣ (closedPoints V) = ∅
        | some r => ∃ F : ConnectedComponents ↥(MulAction.fixedPoints Kˣ (closedPoints V)),
            χ.toFun F = r),
      o = none → rankCutPiece v normal x₁ x₂ φ hφ B χ o ho = ⊤ := by
    rintro o ho rfl
    exact rankCutPiece_spec v normal x₁ x₂ φ hφ B χ none ho
  exact ⟨hcard, fun i => ⟨hnone i, key _ _ (hnone i)⟩⟩

end

end HodgeAtoms
