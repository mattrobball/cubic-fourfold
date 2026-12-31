module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.quotient_sequence
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.quotient_sequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.minus_quotient_projective
import Hironaka.Scheme.ProjectiveBundle.BlowUp

public section

open AlgebraicGeometry CategoryTheory
open scoped MonObj

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

/-- The last term of a cobordism quotient sequence is the endpoint term:
its open is `B.targetOpen`, its quotient in `Over X₂` is `Over.mk B.kappa2.hom`,
and its quotient morphism is the `Over` morphism with underlying morphism
`B.piPlus.left` given by `pi₂_targetOpen`. -/
theorem cobordismQuotientSequence_last_term
    {V : Scheme.{0}} (v : V ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ z : V, IsIntegrallyClosed (V.presheaf.stalk z))
    [ModObj 𝐆 (Over.mk v)]
    {X₁ X₂ : Scheme.{0}} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [AlgebraicGeometry.IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (B : BirationalCobordism v normal x₁ x₂ φ hφ)
    (D : CompactifiedCobordismNodeData v normal x₁ x₂ φ hφ B)
    (χ : collapsibilityRanking v normal x₁ x₂ φ hφ B)
    (m : ℕ) (a : Fin m → ℤ)
    (c : RelativeGitChamberCoordinateData v normal x₁ x₂ φ hφ B D m a)
    (S : CobordismQuotientSequence v normal x₁ x₂ φ hφ B D χ m a c)
    (hm : 0 < m) :
    S.1 (Fin.last m) =
      ⟨B.targetOpen, Over.mk B.kappa2.hom,
        Over.homMk B.piPlus.left D.nativeCompactification.pi₂_targetOpen.symm⟩ := by
  have hlast : Fin.last m ≠ (0 : Fin (m + 1)) := by
    intro h
    have hv : m = 0 := congrArg Fin.val h
    omega
  have h := congrFun S.2.property.1 (Fin.last m)
  rw [h, dite_eq_right hlast, dite_eq_left rfl]

/-- The first term of a cobordism quotient sequence is the source endpoint term:
its open is `B.sourceOpen`, its quotient in `Over X₂` is
`Over.mk (B.kappa1.hom ≫ endpoint₁.left ≫ pi₂.left)`, and its quotient morphism
is the `Over` morphism with underlying morphism `B.piMinus.left` given by
`pi₂_sourceOpen`. No hypothesis `m > 0` is required. -/
theorem cobordismQuotientSequence_first_term
    {V : Scheme.{0}} (v : V ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ z : V, IsIntegrallyClosed (V.presheaf.stalk z))
    [ModObj 𝐆 (Over.mk v)]
    {X₁ X₂ : Scheme.{0}} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [AlgebraicGeometry.IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (B : BirationalCobordism v normal x₁ x₂ φ hφ)
    (D : CompactifiedCobordismNodeData v normal x₁ x₂ φ hφ B)
    (χ : collapsibilityRanking v normal x₁ x₂ φ hφ B)
    (m : ℕ) (a : Fin m → ℤ)
    (c : RelativeGitChamberCoordinateData v normal x₁ x₂ φ hφ B D m a)
    (S : CobordismQuotientSequence v normal x₁ x₂ φ hφ B D χ m a c) :
    S.1 (0 : Fin (m + 1)) =
      ⟨B.sourceOpen,
        Over.mk (B.kappa1.hom ≫ D.nativeCompactification.endpoint₁.left ≫
          D.nativeCompactification.pi₂.left),
        Over.homMk B.piMinus.left D.nativeCompactification.pi₂_sourceOpen.symm⟩ := by
  have h := congrFun S.2.property.1 (0 : Fin (m + 1))
  rw [h, dite_eq_left rfl]

/-- For `0 < j`, the quotient sequence identifies the minus chamber at `j`
with the term at `j.castSucc`: the opens agree and the quotient objects are
isomorphic over `X₂`, with the quotient maps matching on the nose. -/
theorem cobordismQuotientSequence_interior_minus_iso
    {V : Scheme.{0}} (v : V ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ z : V, IsIntegrallyClosed (V.presheaf.stalk z))
    [ModObj 𝐆 (Over.mk v)]
    {X₁ X₂ : Scheme.{0}} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [AlgebraicGeometry.IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (B : BirationalCobordism v normal x₁ x₂ φ hφ)
    (D : CompactifiedCobordismNodeData v normal x₁ x₂ φ hφ B)
    (χ : collapsibilityRanking v normal x₁ x₂ φ hφ B)
    (m : ℕ) (a : Fin m → ℤ)
    (c : RelativeGitChamberCoordinateData v normal x₁ x₂ φ hφ B D m a)
    (S : CobordismQuotientSequence v normal x₁ x₂ φ hφ B D χ m a c)
    (j : Fin m) (hj : 0 < j.val) :
    type_of% ((S.2.property.2.2.2.2.1 j hj).2) :=
  (S.2.property.2.2.2.2.1 j hj).2

/-- When `2 ≤ m`, the quotient sequence uses every rank-cut value: `m` is the
number of pieces and the value at each piece is `some (a j)`, never `none`. -/
theorem cobordismQuotientSequence_rank_data
    {V : Scheme.{0}} (v : V ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ z : V, IsIntegrallyClosed (V.presheaf.stalk z))
    [ModObj 𝐆 (Over.mk v)]
    {X₁ X₂ : Scheme.{0}} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [AlgebraicGeometry.IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (B : BirationalCobordism v normal x₁ x₂ φ hφ)
    (D : CompactifiedCobordismNodeData v normal x₁ x₂ φ hφ B)
    (χ : collapsibilityRanking v normal x₁ x₂ φ hφ B)
    (m : ℕ) (a : Fin m → ℤ)
    (c : RelativeGitChamberCoordinateData v normal x₁ x₂ φ hφ B D m a)
    (S : CobordismQuotientSequence v normal x₁ x₂ φ hφ B D χ m a c)
    (hm : 2 ≤ m) :
    ∃ h : m = (rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).1,
      ∀ j : Fin m,
        (rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).2.1 (Fin.cast h j) =
          some (a j) := by
  obtain ⟨h, hforall⟩ := S.2.property.2.1
  refine ⟨h, fun j => ?_⟩
  have hj := hforall j
  dsimp at hj
  cases hval : (rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).2.1 (Fin.cast h j) with
  | none =>
      have hm1 : m = 1 := (hj.1 hval).1
      omega
  | some r =>
      have hr : r = a j := hj.2.1 r hval
      exact congrArg some hr

/-- For `0 < j < m - 1`, the structure morphism of the quotient-sequence term at
`j.castSucc` is projective over `X₂`. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.intermediate_maps_strict"]
theorem intermediateMapsStrict
    {V : Scheme.{0}} (v : V ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ z : V, IsIntegrallyClosed (V.presheaf.stalk z))
    [ModObj 𝐆 (Over.mk v)]
    {X₁ X₂ : Scheme.{0}} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [AlgebraicGeometry.IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (B : BirationalCobordism v normal x₁ x₂ φ hφ)
    (D : CompactifiedCobordismNodeData v normal x₁ x₂ φ hφ B)
    (χ : collapsibilityRanking v normal x₁ x₂ φ hφ B)
    (m : ℕ) (a : Fin m → ℤ)
    (c : RelativeGitChamberCoordinateData v normal x₁ x₂ φ hφ B D m a)
    (S : CobordismQuotientSequence v normal x₁ x₂ φ hφ B D χ m a c)
    (j : Fin m) (hj : 0 < j.val) (hlt : j.val < m - 1) :
    IsGrothendieckProjective ((S.1 j.castSucc).2.1.hom) := by
  obtain ⟨_, e, _⟩ := cobordismQuotientSequence_interior_minus_iso
    v normal x₁ x₂ φ hφ B D χ m a c S j hj
  rw [← Over.w e.inv]
  exact @IsGrothendieckProjective.isIso_comp _ _ _ e.inv.left
    ((Over.forget X₂).map_isIso e.inv) _
    (minusQuotientProjective v normal x₁ x₂ φ hφ B D m a c j hj hlt
      (intermediateMapsMinusMem v normal x₁ x₂ φ hφ B D m a c j))

/-- Every term of a cobordism quotient sequence has a stable open, and its quotient morphism
is a geometric quotient over the base. -/
theorem cobordismQuotientSequence_geometric
    {V : Scheme.{0}} (v : V ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ z : V, IsIntegrallyClosed (V.presheaf.stalk z))
    [ModObj 𝐆 (Over.mk v)]
    {X₁ X₂ : Scheme.{0}} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [AlgebraicGeometry.IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (B : BirationalCobordism v normal x₁ x₂ φ hφ)
    (D : CompactifiedCobordismNodeData v normal x₁ x₂ φ hφ B)
    (χ : collapsibilityRanking v normal x₁ x₂ φ hφ B)
    (m : ℕ) (a : Fin m → ℤ)
    (c : RelativeGitChamberCoordinateData v normal x₁ x₂ φ hφ B D m a)
    (S : CobordismQuotientSequence v normal x₁ x₂ φ hφ B D χ m a c)
    (k : Fin (m + 1)) :
    letI := ClosedPointAction.action v
    ∃ (stable : ∀ (t : ℂˣ) (x : closedPoints V), x.val ∈ (S.1 k).1 → (t • x).val ∈ (S.1 k).1)
      (h : (S.1 k).2.2.left ≫ (S.1 k).2.1.hom ≫ x₂ = (S.1 k).1.ι ≫ v),
      (quotients v normal).2.2.1 (S.1 k).1 stable ((S.1 k).2.1.hom ≫ x₂)
        (Over.homMk (S.1 k).2.2.left h) := by
  have h := S.2.property.2.2.1 k
  beta_reduce at h
  exact h

/-- Each step of a cobordism quotient sequence carries the common part of two adjacent opens
through its source: the two quotient morphisms agree after the step. -/
theorem cobordismQuotientSequence_step_lift
    {V : Scheme.{0}} (v : V ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ z : V, IsIntegrallyClosed (V.presheaf.stalk z))
    [ModObj 𝐆 (Over.mk v)]
    {X₁ X₂ : Scheme.{0}} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [AlgebraicGeometry.IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (B : BirationalCobordism v normal x₁ x₂ φ hφ)
    (D : CompactifiedCobordismNodeData v normal x₁ x₂ φ hφ B)
    (χ : collapsibilityRanking v normal x₁ x₂ φ hφ B)
    (m : ℕ) (a : Fin m → ℤ)
    (c : RelativeGitChamberCoordinateData v normal x₁ x₂ φ hφ B D m a)
    (S : CobordismQuotientSequence v normal x₁ x₂ φ hφ B D χ m a c)
    (j : Fin m) :
    ∃ l : ((S.1 j.castSucc).1 ⊓ (S.1 j.succ).1).toScheme ⟶ (S.2.1 j).source.toScheme,
      l ≫ (S.2.1 j).source.ι =
        V.homOfLE (show (S.1 j.castSucc).1 ⊓ (S.1 j.succ).1 ≤ (S.1 j.castSucc).1 from
          inf_le_left) ≫ (S.1 j.castSucc).2.2.left ∧
      l ≫ (S.2.1 j).iso.hom ≫ (S.2.1 j).target.ι =
        V.homOfLE (show (S.1 j.castSucc).1 ⊓ (S.1 j.succ).1 ≤ (S.1 j.succ).1 from
          inf_le_right) ≫ (S.1 j.succ).2.2.left := by
  have h := S.2.property.2.2.2.2.2 j
  dsimp only at h
  obtain ⟨h, -, hl⟩ := h
  exact ⟨IsOpenImmersion.lift _ _ (le_of_eq h), IsOpenImmersion.lift_fac _ _ _, hl⟩

end HodgeAtoms
