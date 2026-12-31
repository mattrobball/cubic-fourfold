module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.RankCutPiece.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

section

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

/-- Every rank-cut open is invariant under the induced action of `Kˣ` on closed points. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece_invariant"]
theorem rankCutPieceInvariant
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
    let family := rankCutPieceFamily v normal x₁ x₂ φ hφ B _D χ
    letI : MulAction Kˣ (closedPoints V) := ClosedPointAction.action v
    ∀ i : Fin family.1, ∀ g : Kˣ, ∀ x : closedPoints V,
      (x.val ∈ family.2.2 i) ↔ ((g • x).val ∈ family.2.2 i) := by
  intro family
  let _ : MulAction Kˣ (closedPoints V) := ClosedPointAction.action v
  have hA : ∀ (F : ConnectedComponents (MulAction.fixedPoints Kˣ (closedPoints V))) (u : Kˣ)
      (y : closedPoints V),
      y ∈ (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.2.1 F →
        u • y ∈ (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.2.1 F := by
    obtain ⟨data, hdata, -, -, -, -, hzero, horbit, -⟩ := OrbitLimits.construction v normal
    subst hdata
    rintro F u y ⟨z, hz, f, hf⟩
    refine ⟨z, hz, ⟨_, horbit false u y f⟩, ?_⟩
    refine Eq.trans (congrArg (ClosedPointAction.closedPointEquiv v) ?_) hf
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ f.val) (hzero false u))
  have hR : ∀ (F : ConnectedComponents (MulAction.fixedPoints Kˣ (closedPoints V))) (u : Kˣ)
      (y : closedPoints V),
      y ∈ (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.2.2.1 F →
        u • y ∈ (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.2.2.1 F := by
    obtain ⟨data, hdata, -, -, -, -, hzero, horbit, -⟩ := OrbitLimits.construction v normal
    subst hdata
    rintro F u y ⟨z, hz, f, hf⟩
    refine ⟨z, hz, ⟨_, horbit true u y f⟩, ?_⟩
    refine Eq.trans (congrArg (ClosedPointAction.closedPointEquiv v) ?_) hf
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ f.val) (hzero true u))
  have key : ∀ (a : Option ℤ)
      (ha : match a with
        | none => MulAction.fixedPoints Kˣ (closedPoints V) = ∅
        | some r => ∃ F : ConnectedComponents (MulAction.fixedPoints Kˣ (closedPoints V)),
            χ.toFun F = r)
      (g : Kˣ) (x : closedPoints V),
      x.val ∈ rankCutPiece v normal x₁ x₂ φ hφ B χ a ha →
        (g • x).val ∈ rankCutPiece v normal x₁ x₂ φ hφ B χ a ha := by
    intro a ha g x hx
    cases a with
    | none =>
      have hU : rankCutPiece v normal x₁ x₂ φ hφ B χ none ha = ⊤ :=
        rankCutPiece_spec v normal x₁ x₂ φ hφ B χ none ha
      rw [hU]
      trivial
    | some r =>
      have hspec : ∀ y : closedPoints V,
          y.val ∈ rankCutPiece v normal x₁ x₂ φ hφ B χ (some r) ha ↔
            (∀ F : ConnectedComponents (MulAction.fixedPoints Kˣ (closedPoints V)),
              χ.toFun F < r → y ∉ (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.2.2.1 F) ∧
            (∀ F : ConnectedComponents (MulAction.fixedPoints Kˣ (closedPoints V)),
              r < χ.toFun F → y ∉ (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.2.1 F) :=
        rankCutPiece_spec v normal x₁ x₂ φ hφ B χ (some r) ha
      obtain ⟨h₁, h₂⟩ := (hspec x).1 hx
      refine (hspec (g • x)).2 ⟨fun F hF hmem => h₁ F hF ?_, fun F hF hmem => h₂ F hF ?_⟩
      · have h := hR F g⁻¹ _ hmem
        rwa [inv_smul_smul] at h
      · have h := hA F g⁻¹ _ hmem
        rwa [inv_smul_smul] at h
  intro i g x
  refine ⟨key _ _ g x, fun h => ?_⟩
  have h' := key _ _ g⁻¹ (g • x) h
  rw [inv_smul_smul] at h'
  exact h'

end

end HodgeAtoms
