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

/-- For every compactified-cobordism datum and compatible strict ranking, the first rank-cut
piece `B_{a_0}` contains the minus locus `B_-` (so `(B_{a_0})_- = B_-`), and when the fixed
locus is nonempty the first rank `a_0` is the minimum of the ranking. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.first_piece_endpoint"]
theorem firstPieceEndpoint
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
    ∃ hm : 0 < family.1,
      (B.sourceOpen : Set V) ∩ (family.2.2 ⟨0, hm⟩ : Set V) = (B.sourceOpen : Set V) ∧
      ∀ (i : Fin family.1) (a0 a : ℤ),
        family.2.1 ⟨0, hm⟩ = some a0 → family.2.1 i = some a → a0 ≤ a := by
  intro family
  let _ : MulAction Kˣ (closedPoints V) := ClosedPointAction.action v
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
  -- The listed ranks: at least one index, increasing, and the first is the minimum of `χ`.
  have hvals : ∀ (p : Σ m : ℕ, Fin m → Option ℤ), p = rankValues χ.toFun hfin →
      0 < p.1 ∧
      (∀ (h : 0 < p.1) (i : Fin p.1) (a0 a : ℤ),
        p.2 ⟨0, h⟩ = some a0 → p.2 i = some a → a0 ≤ a) ∧
      (∀ (h : 0 < p.1) (a0 : ℤ), p.2 ⟨0, h⟩ = some a0 →
        ∀ F, a0 ≤ χ.toFun F) := by
    intro p hp
    by_cases hne : Nonempty (ConnectedComponents ↥(MulAction.fixedPoints Kˣ (closedPoints V)))
    · simp only [rankValues, hne, ↓reduceDIte] at hp
      subst hp
      have : Nonempty (Set.range χ.toFun) := hne.map fun F => ⟨_, Set.mem_range_self F⟩
      have : Finite (Set.range χ.toFun) := hfin
      refine ⟨Nat.card_pos, ?_, ?_⟩
      · intro h i a0 a h0 hi
        obtain rfl := Option.some.inj h0
        obtain rfl := Option.some.inj hi
        exact (Finset.orderEmbOfFin _ _).monotone (Fin.mk_le_of_le_val (Nat.zero_le _))
      · intro h a0 h0 F
        obtain rfl := Option.some.inj h0
        rw [Finset.orderEmbOfFin_zero _ h]
        exact Finset.min'_le _ _ (hfin.mem_toFinset.2 (Set.mem_range_self F))
    · simp only [rankValues, hne, ↓reduceDIte] at hp
      subst hp
      exact ⟨Nat.one_pos, fun _ _ _ _ h0 => by simp at h0, fun _ _ h0 => by simp at h0⟩
  obtain ⟨hpos, hord, hmin⟩ := hvals _ rfl
  -- A closed point of `B_-` has no limit at `0`, so it lies in no attracting set.
  have hrep : (OrbitLimits.construction v normal).val.2.2.2.2.2.2.1 false =
      {x : closedPoints V | x.val ∈ B.sourceOpen} := B.sourceOpen_represents_no_limit
  have hno : ∀ (F : ConnectedComponents (MulAction.fixedPoints Kˣ (closedPoints V)))
      (y : closedPoints V),
      y ∈ (OrbitLimits.construction v normal).val.2.2.2.2.2.2.1 false →
        y ∉ (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.2.1 F := by
    obtain ⟨data, hdata, -⟩ := OrbitLimits.construction v normal
    subst hdata
    rintro F y hy ⟨z, hz, f, hf⟩
    exact hy ⟨f⟩
  have hsub : ∀ (a : Option ℤ)
      (ha : match a with
        | none => MulAction.fixedPoints Kˣ (closedPoints V) = ∅
        | some r => ∃ F : ConnectedComponents (MulAction.fixedPoints Kˣ (closedPoints V)),
            χ.toFun F = r),
      (∀ r, a = some r → ∀ F, r ≤ χ.toFun F) →
      (B.sourceOpen : Set V) ⊆ rankCutPiece v normal x₁ x₂ φ hφ B χ a ha := by
    intro a ha hamin
    cases a with
    | none =>
      have hU : rankCutPiece v normal x₁ x₂ φ hφ B χ none ha = ⊤ :=
        rankCutPiece_spec v normal x₁ x₂ φ hφ B χ none ha
      rw [hU]
      exact fun _ _ => trivial
    | some r =>
      have hspec : ∀ y : closedPoints V,
          y.val ∈ rankCutPiece v normal x₁ x₂ φ hφ B χ (some r) ha ↔
            (∀ F : ConnectedComponents (MulAction.fixedPoints Kˣ (closedPoints V)),
              χ.toFun F < r → y ∉ (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.2.2.1 F) ∧
            (∀ F : ConnectedComponents (MulAction.fixedPoints Kˣ (closedPoints V)),
              r < χ.toFun F → y ∉ (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.2.1 F) :=
        rankCutPiece_spec v normal x₁ x₂ φ hφ B χ (some r) ha
      have hclosed : ∀ y : closedPoints V, y.val ∈ B.sourceOpen →
          y.val ∈ rankCutPiece v normal x₁ x₂ φ hφ B χ (some r) ha := fun y hy =>
        (hspec y).2 ⟨fun F hF _ => absurd hF (not_lt.2 (hamin r rfl F)),
          fun F _ => hno F y (by rw [hrep]; exact hy)⟩
      -- Open sets of a Jacobson scheme are compared on closed points.
      by_contra hnot
      obtain ⟨x, hx, hxU⟩ := Set.not_subset.1 hnot
      have : JacobsonSpace V := LocallyOfFiniteType.jacobsonSpace v
      have hZ : IsLocallyClosed ((B.sourceOpen : Set V) ∩
          (rankCutPiece v normal x₁ x₂ φ hφ B χ (some r) ha : Set V)ᶜ) :=
        B.sourceOpen.isOpen.isLocallyClosed.inter
          (rankCutPiece v normal x₁ x₂ φ hφ B χ (some r) ha).isOpen.isClosed_compl.isLocallyClosed
      have hne : ((B.sourceOpen : Set V) ∩
          (rankCutPiece v normal x₁ x₂ φ hφ B χ (some r) ha : Set V)ᶜ).Nonempty := ⟨x, hx, hxU⟩
      obtain ⟨y, ⟨hyS, hyU⟩, hyc⟩ := nonempty_inter_closedPoints hne hZ
      exact hyU (hclosed ⟨y, hyc⟩ hyS)
  exact ⟨hpos, Set.inter_eq_left.2 (hsub _ _ (hmin hpos)), hord hpos⟩

end

end HodgeAtoms
