module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.RankCutPiece.api
public import HodgeAtoms.Nodes.Concepts.RankCutPiece
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_adjacency
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.fixed_point_self_limit

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped MonObj

namespace HodgeAtoms

section

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

/-- At a minimum rank `A` of the ranking, a closed point of the cobordism lies in the source
open exactly when it lies in the rank-cut piece at `A` with no limit at zero inside the piece. -/
@[blueprint "minus_piece_source_open"]
theorem minusPiece_sourceOpen
    {V : Scheme} (v : V ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk v)]
    {X₁ X₂ : Scheme} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [AlgebraicGeometry.IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (B : BirationalCobordism v normal x₁ x₂ φ hφ) :
    let L := (OrbitLimits.construction v normal).val.2.2.2.2.2.1
    letI := ClosedPointAction.action v
    ∀ (χ : collapsibilityRanking v normal x₁ x₂ φ hφ B) (A : ℤ)
      (ha : ∃ F : ConnectedComponents (MulAction.fixedPoints Kˣ (closedPoints V)),
        χ.toFun F = A)
      (hAmin : ∀ F : ConnectedComponents (MulAction.fixedPoints Kˣ (closedPoints V)),
        A ≤ χ.toFun F),
      ∀ x : closedPoints V,
        (x.val ∈ rankCutPiece v normal x₁ x₂ φ hφ B χ (some A) ha ∧
          ¬∃ y : closedPoints V,
            y.val ∈ rankCutPiece v normal x₁ x₂ φ hφ B χ (some A) ha ∧ L false x y) ↔
          x.val ∈ B.sourceOpen := by
  intro L χ A ha hAmin x
  letI : MulAction Kˣ (closedPoints V) := ClosedPointAction.action v
  have hmemF : x.val ∈ B.sourceOpen ↔ ¬∃ y, L false x y := by
    have hrepF : (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.1 false
        B.sourceOpen := B.sourceOpen_represents_no_limit
    change (OrbitLimits.construction v normal).val.2.2.2.2.2.2.1 false =
      {x : closedPoints V | x.val ∈ B.sourceOpen} at hrepF
    constructor
    · intro hxmem hlim
      have hlocus : x ∈ (OrbitLimits.construction v normal).val.2.2.2.2.2.2.1 false := by
        rw [hrepF]
        exact hxmem
      change ¬Nonempty ((OrbitLimits.construction v normal).val.2.2.2.1 false x) at hlocus
      obtain ⟨y, hy⟩ := hlim
      change ∃ f : (OrbitLimits.construction v normal).val.2.2.2.1 false x,
        (OrbitLimits.construction v normal).val.2.2.2.2.1 false x f = y at hy
      obtain ⟨f, -⟩ := hy
      exact hlocus ⟨f⟩
    · intro hno
      have hnoext : ¬Nonempty ((OrbitLimits.construction v normal).val.2.2.2.1 false x) := by
        rintro ⟨f⟩
        exact hno ⟨(OrbitLimits.construction v normal).val.2.2.2.2.1 false x f, ⟨f, rfl⟩⟩
      have hlocus : x ∈ (OrbitLimits.construction v normal).val.2.2.2.2.2.2.1 false :=
        hnoext
      rw [hrepF] at hlocus
      exact hlocus
  have hspec : ∀ y : closedPoints V,
      y.val ∈ rankCutPiece v normal x₁ x₂ φ hφ B χ (some A) ha ↔
        (∀ F : ConnectedComponents (MulAction.fixedPoints Kˣ (closedPoints V)),
          χ.toFun F < A → ¬∃ z : MulAction.fixedPoints Kˣ (closedPoints V),
            ConnectedComponents.mk z = F ∧ L true y z.val) ∧
        (∀ F : ConnectedComponents (MulAction.fixedPoints Kˣ (closedPoints V)),
          A < χ.toFun F → ¬∃ z : MulAction.fixedPoints Kˣ (closedPoints V),
            ConnectedComponents.mk z = F ∧ L false y z.val) :=
    rankCutPiece_spec v normal x₁ x₂ φ hφ B χ (some A) ha
  have huniq : ∀ (b : Bool) (x' y' z' : closedPoints V), L b x' y' → L b x' z' → y' = z' :=
    (OrbitLimits.construction v normal).property.2.2.2.2.2.2.2.2.1
  rw [hmemF]
  constructor
  · rintro ⟨hxpiece, hno⟩ ⟨y, hLy⟩
    have hy : y ∈ MulAction.fixedPoints Kˣ (closedPoints V) :=
      orbitLimit_fixed v normal false x y hLy
    rcases eq_or_lt_of_le (hAmin (ConnectedComponents.mk ⟨y, hy⟩)) with hEq | hGt
    · apply hno
      refine ⟨y, ?_, hLy⟩
      refine (hspec y).2 ⟨?_, ?_⟩
      · rintro F' hF' ⟨z, hz, hLz⟩
        have hzy : z.val = y :=
          huniq true y z.val y hLz (fixedPoint_selfLimit v normal true y hy)
        have hzF : χ.toFun F' = A := by
          rw [← hz, show z = ⟨y, hy⟩ from Subtype.ext hzy]
          exact hEq.symm
        omega
      · rintro F' hF' ⟨z, hz, hLz⟩
        have hzy : z.val = y :=
          huniq false y z.val y hLz (fixedPoint_selfLimit v normal false y hy)
        have hzF : χ.toFun F' = A := by
          rw [← hz, show z = ⟨y, hy⟩ from Subtype.ext hzy]
          exact hEq.symm
        omega
    · exact ((hspec x).1 hxpiece).2 _ hGt ⟨⟨y, hy⟩, rfl, hLy⟩
  · intro hnoL
    refine ⟨?_, fun h => hnoL ⟨h.choose, h.choose_spec.2⟩⟩
    refine (hspec x).2 ⟨fun F hF _ => absurd (hAmin F) (not_le.2 hF), ?_⟩
    rintro F - ⟨z, -, hLz⟩
    exact hnoL ⟨z.val, hLz⟩

end

end HodgeAtoms
