module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.quotient_sequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.quotient_sequence.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.last_piece_minus_quotient_projective
import Hironaka.Scheme.ProjectiveBundle.BlowUp

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped MonObj

namespace HodgeAtoms

section

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

/-- Projectivity at the last rank-cut index, after `m` has already been
replaced by the rank-cut count. The index is the single literal `kN`. -/
private theorem intermediateMapsProjective_lastIndex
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
    (hm2 : 2 ≤ (rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).1)
    (a : Fin (rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).1 → ℤ)
    (ha : ∀ t, (rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).2.1 t = some (a t))
    (c : RelativeGitChamberCoordinateData v normal x₁ x₂ φ hφ B D
      (rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).1 a)
    (S : CobordismQuotientSequence v normal x₁ x₂ φ hφ B D χ
      (rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).1 a c) :
    IsGrothendieckProjective
      ((S.1 ((⟨(rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).1 - 1, by omega⟩ :
        Fin (rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).1).castSucc)).2.1.hom) := by
  let N := (rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).1
  let kN : Fin N := (⟨N - 1, by omega⟩ : Fin N)
  change IsGrothendieckProjective ((S.1 kN.castSucc).2.1.hom)
  obtain ⟨_, e, _⟩ := cobordismQuotientSequence_interior_minus_iso
    v normal x₁ x₂ φ hφ B D χ N a c S kN (by dsimp [kN]; omega)
  rw [← Over.w e.inv]
  exact @IsGrothendieckProjective.isIso_comp _ _ _ e.inv.left
    ((Over.forget X₂).map_isIso e.inv) _
    (lastPieceMinusQuotientProjective v normal x₁ x₂ φ hφ B D χ hm2 a ha c
      (intermediateMapsMinusMem v normal x₁ x₂ φ hφ B D N a c kN))

/-- Index normalization for the last interior term. Rank transport finishes
before any chamber isomorphism is built. -/
private theorem intermediateMapsProjective_last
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
    (j : Fin m) (hj : 0 < j.val) (htail : j.val = m - 1) :
    IsGrothendieckProjective ((S.1 j.castSucc).2.1.hom) := by
  have hm2 : 2 ≤ m := by omega
  let k : Fin m := ⟨m - 1, by omega⟩
  have hjk : j = k := Fin.ext htail
  rw [hjk]
  obtain ⟨hm, ha⟩ :=
    cobordismQuotientSequence_rank_data v normal x₁ x₂ φ hφ B D χ m a c S hm2
  subst m
  have ha' :
      ∀ t, (rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).2.1 t = some (a t) := by
    simpa only [Fin.cast_refl, id_eq] using ha
  exact intermediateMapsProjective_lastIndex
    v normal x₁ x₂ φ hφ B D χ hm2 a ha' c S

private theorem intermediateMapsProjective_interior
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
    (i : Fin (m + 1)) (h0 : i ≠ 0) (hlast : i ≠ Fin.last m) :
    IsGrothendieckProjective ((S.1 i).2.1.hom) := by
  have hi0 : i.val ≠ 0 := fun hv => h0 (Fin.ext hv)
  have him : i.val ≠ m := fun hv =>
    hlast (Fin.ext (hv.trans (Fin.val_last (n := m)).symm))
  have hi_lt : i.val < m := by
    have hi_le : i.val ≤ m := Nat.le_of_lt_succ i.isLt
    omega
  obtain ⟨j, hjval⟩ : ∃ j : Fin m, j.val = i.val := ⟨⟨i.val, hi_lt⟩, rfl⟩
  have hcast : j.castSucc = i := Fin.ext (by rw [Fin.val_castSucc, hjval])
  have hj : 0 < j.val := by rw [hjval]; exact Nat.pos_of_ne_zero hi0
  rw [← hcast]
  by_cases htail : j.val = m - 1
  · exact intermediateMapsProjective_last
      v normal x₁ x₂ φ hφ B D χ m a c S j hj htail
  · have hlt : j.val < m - 1 := by omega
    exact intermediateMapsStrict
      v normal x₁ x₂ φ hφ B D χ m a c S j hj hlt

/-- For the quotient sequence `W₀,…,W_m` of the compactified cobordism,
every `wᵢ : Wᵢ → X₂` is projective (`IsGrothendieckProjective`) and is
descended from the single invariant morphism `p = π₂ : \bar B → X₂`
of the compactification: the quotient map `qᵢ` onto `Wᵢ` satisfies
`qᵢ ≫ wᵢ = (Uᵢ ↪ V) ≫ j ≫ p`, where `j : V → \bar B` is the
compactification open immersion and `Uᵢ` is the `i`-th open of the
sequence. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.intermediate_maps_projective"]
theorem intermediateMapsProjective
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
    ∀ i : Fin (m + 1),
      IsGrothendieckProjective ((S.1 i).2.1.hom) ∧
        (S.1 i).2.2.left ≫ (S.1 i).2.1.hom =
          (S.1 i).1.ι ≫ D.nativeCompactification.compactification.j ≫
            D.nativeCompactification.pi₂.left := by
  intro i
  let C := D.nativeCompactification
  constructor
  · by_cases h0 : i = 0
    · rw [h0]
      rw [cobordismQuotientSequence_first_term v normal x₁ x₂ φ hφ B D χ m a c S]
      change IsGrothendieckProjective
        (B.kappa1.hom ≫ C.endpoint₁.left ≫ C.pi₂.left)
      have hrest : IsGrothendieckProjective (C.endpoint₁.left ≫ C.pi₂.left) := by
        obtain ⟨E, hqc, hft, incl, hincl, hinclπ⟩ :=
          C.pi₂_projective.exists_isClosedImmersion
        exact ⟨⟨E, hqc, hft, C.endpoint₁.left ≫ incl,
          @IsClosedImmersion.comp _ _ _ C.endpoint₁.left incl
            C.endpoint₁_closedImmersion hincl, by
          rw [Category.assoc, hinclπ]⟩⟩
      exact IsGrothendieckProjective.isIso_comp B.kappa1.hom
        (C.endpoint₁.left ≫ C.pi₂.left) (hf := hrest)
    · by_cases hlast : i = Fin.last m
      · have hm : 0 < m := by
          have hi0 : i.val ≠ 0 := fun hv => h0 (Fin.ext hv)
          have hil : i.val = m := by rw [hlast, Fin.val_last]
          omega
        rw [hlast, cobordismQuotientSequence_last_term v normal x₁ x₂ φ hφ B D χ m a c S hm]
        change IsGrothendieckProjective B.kappa2.hom
        exact («ROOT.nonempty.general_nonrational.weak_factorization.projective_composition»).1
          B.kappa2
      · exact intermediateMapsProjective_interior
          v normal x₁ x₂ φ hφ B D χ m a c S i h0 hlast
  · exact (S.1 i).2.2.w

end

end HodgeAtoms
