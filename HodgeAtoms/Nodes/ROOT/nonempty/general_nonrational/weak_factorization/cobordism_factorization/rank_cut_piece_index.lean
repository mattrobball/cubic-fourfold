module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped MonObj

namespace HodgeAtoms

/-- Every value of a function with finite range appears in its list of rank values. -/
theorem rankValues_mem {α : Type*} (f : α → ℤ) (hfin : (Set.range f).Finite) (r : ℤ)
    (hr : ∃ a, f a = r) : ∃ j : Fin (rankValues f hfin).1, (rankValues f hfin).2 j = some r := by
  classical
  suffices h : ∀ p : Σ m : ℕ, Fin m → Option ℤ, p = rankValues f hfin →
      ∃ j : Fin p.1, p.2 j = some r from h _ rfl
  intro p hp
  obtain ⟨a, rfl⟩ := hr
  have hne : Nonempty α := ⟨a⟩
  simp only [rankValues, hne, ↓reduceDIte] at hp
  subst hp
  have hmem : f a ∈ Set.range (hfin.toFinset.orderEmbOfFin (by
      rw [← Set.ncard_eq_toFinset_card (Set.range f) hfin, Set.ncard_def])) := by
    rw [Finset.range_orderEmbOfFin]
    simp
  obtain ⟨j, hj⟩ := hmem
  exact ⟨j, congrArg some hj⟩

/-- Consecutive entries of the increasing list of distinct values of a function with
finite range are `some r` and `some s` with `r < s`, and no value of the function lies
strictly between `r` and `s`. -/
theorem rankValues_adjacent {α : Type*} (f : α → ℤ) (hfin : (Set.range f).Finite)
    (i : Fin (rankValues f hfin).1) (h : i.val + 1 < (rankValues f hfin).1) :
    ∃ r s : ℤ, (rankValues f hfin).2 i = some r ∧
      (rankValues f hfin).2 ⟨i.val + 1, h⟩ = some s ∧ r < s ∧
      ∀ a : α, ¬ (r < f a ∧ f a < s) := by
  classical
  suffices hall : ∀ p : Σ m : ℕ, Fin m → Option ℤ, p = rankValues f hfin →
      ∀ (i : Fin p.1) (h : i.val + 1 < p.1),
        ∃ r s : ℤ, p.2 i = some r ∧ p.2 ⟨i.val + 1, h⟩ = some s ∧ r < s ∧
          ∀ a : α, ¬ (r < f a ∧ f a < s) from hall _ rfl i h
  intro p hp
  by_cases hne : Nonempty α
  · simp only [rankValues, hne, ↓reduceDIte] at hp
    subst hp
    intro j hj
    have hcard : hfin.toFinset.card = Nat.card (Set.range f) := by
      rw [← Set.ncard_eq_toFinset_card (Set.range f) hfin, Set.ncard_def]
      rfl
    have hj' : j.val + 1 < Nat.card (Set.range f) := hj
    refine ⟨hfin.toFinset.orderEmbOfFin hcard j,
      hfin.toFinset.orderEmbOfFin hcard ⟨j.val + 1, hj'⟩, rfl, rfl, ?_, ?_⟩
    · exact (hfin.toFinset.orderEmbOfFin hcard).lt_iff_lt.mpr
        (by exact Nat.lt_succ_self j.val)
    · intro a ha
      have hmem : f a ∈ Set.range (hfin.toFinset.orderEmbOfFin hcard) := by
        rw [Finset.range_orderEmbOfFin]
        simp
      obtain ⟨k, hk⟩ := hmem
      have h1lt : hfin.toFinset.orderEmbOfFin hcard j <
          hfin.toFinset.orderEmbOfFin hcard k := by
        rw [hk]; exact ha.1
      have h1 : j.val < k.val :=
        (hfin.toFinset.orderEmbOfFin hcard).lt_iff_lt.mp h1lt
      have h2lt : hfin.toFinset.orderEmbOfFin hcard k <
          hfin.toFinset.orderEmbOfFin hcard ⟨j.val + 1, hj'⟩ := by
        rw [hk]; exact ha.2
      have h2 : k.val < j.val + 1 :=
        (hfin.toFinset.orderEmbOfFin hcard).lt_iff_lt.mp h2lt
      omega
  · simp only [rankValues, hne, ↓reduceDIte] at hp
    subst hp
    intro j hj
    have hj1 : j.val + 1 < 1 := hj
    exact absurd hj1 (by omega)

section

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

/-- Every attained rank `r` indexes a member of the rank-cut family, and that member is the
rank-cut piece at `r`. -/
@[blueprint "rank_cut_piece_index"]
theorem rankCutPieceFamily_index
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
    (χ : collapsibilityRanking v normal x₁ x₂ φ hφ B) (r : ℤ)
    (ha : letI := ClosedPointAction.action v
      ∃ F : ConnectedComponents (MulAction.fixedPoints Kˣ (closedPoints V)), χ.toFun F = r) :
    ∃ k : Fin (rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).1,
      (rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).2.1 k = some r ∧
      (rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).2.2 k =
        rankCutPiece v normal x₁ x₂ φ hφ B χ (some r) ha := by
  let : MulAction Kˣ (closedPoints V) := ClosedPointAction.action v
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
  obtain ⟨k, hk⟩ := rankValues_mem χ.toFun hfin r ha
  have key : ∀ (o : Option ℤ)
      (ho : match o with
        | none => MulAction.fixedPoints Kˣ (closedPoints V) = ∅
        | some s => ∃ F : ConnectedComponents (MulAction.fixedPoints Kˣ (closedPoints V)),
            χ.toFun F = s),
      o = some r → rankCutPiece v normal x₁ x₂ φ hφ B χ o ho =
        rankCutPiece v normal x₁ x₂ φ hφ B χ (some r) ha := by
    rintro o ho rfl
    rfl
  exact ⟨k, hk, key _ _ hk⟩

end

end HodgeAtoms
