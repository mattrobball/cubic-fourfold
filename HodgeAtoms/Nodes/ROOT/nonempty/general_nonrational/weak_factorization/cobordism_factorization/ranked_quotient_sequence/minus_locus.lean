module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.collapsibility_ranking.fixed_component_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.minus_semistable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.semistable_loci
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece_invariant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece_normal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece_quasi_compact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_common_locus
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limit_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api

public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

open ClosedPointAction

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

/-- Below a wall between the first and the last, the semistable locus is the part of the piece
with no limit at the near end. -/
theorem middle_minusLocus
    {V : Scheme.{0}} (v : V ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ z : V, IsIntegrallyClosed (V.presheaf.stalk z))
    [ModObj 𝐆 (Over.mk v)]
    {X₁ X₂ : Scheme.{0}} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [AlgebraicGeometry.IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (B : BirationalCobordism v normal x₁ x₂ φ hφ)
    (data : CompactifiedCobordismNodeData v normal x₁ x₂ φ hφ B)
    (χ : collapsibilityRanking v normal x₁ x₂ φ hφ B)
    (m : ℕ) (a : Fin m → ℤ)
    (c : RelativeGitChamberCoordinateData v normal x₁ x₂ φ hφ B data m a) :
    letI := data.nativeCompactification.actionVbar
    letI := data.nativeCompactification.actionX₂
    letI := Mod.scalarRestriction (splitTorusOverSpecIso ℂ (Fin 1)).hom.hom.hom
      (Over.mk data.nativeCompactification.compactification.p)
    letI := Mod.scalarRestriction (splitTorusOverSpecIso ℂ (Fin 1)).hom.hom.hom (Over.mk x₂)
    letI := data.nativeCompactification.isCoherentE
    letI := SheafOfModules.IsCoherent.isQuasicoherent data.nativeCompactification.E
    letI := LocallyOfFiniteType.isLocallyNoetherian x₂
    letI := AlgebraicGeometry.Scheme.isCoherent_unit X₂
    letI := data.nativeCompactification.projectiveEmbedding_closedImmersion
    letI := quadraticVeroneseMap_isClosedImmersion
      (⟨data.nativeCompactification.E, inferInstance⟩ : QuasicoherentSheaf X₂)
    letI : MulAction ℂˣ (closedPoints V) := ClosedPointAction.action v
    letI rep : ∃ (F : Over 𝐒) (i : F ⟶ Over.mk v),
        IsClosedImmersion i.left ∧
        ∀ (T : Over 𝐒) (f : T ⟶ Over.mk v),
          f ∈ (fixedPointFunctor 𝐆 (Over.mk v)).obj (Opposite.op T) ↔
            ∃ g : T ⟶ F, g ≫ i = f := by
      obtain ⟨F, i, hclosed, _, _, _, _, hpoints⟩ :=
        @fixedPointFunctor_representable_algClosed ℂ _ _ (Over.mk v) _
          ‹IsSeparated v› ‹LocallyOfFiniteType v› ‹QuasiCompact v›
      exact ⟨F, i, hclosed, fun T => (hpoints T).2⟩
    letI Z : Over 𝐒 := schemeFixedLocus 𝐆 (Over.mk v) rep
    letI : MulAction ℂˣ (closedPoints V) := ClosedPointAction.action v
    letI e := fixedComponentEquiv v rep
    letI L := (OrbitLimits.construction v normal).val.2.2.2.2.2.1
    ∀ (_hχ : ∀ z : Z.left, χ.toFun (e (ConnectedComponents.mk z)) =
        2 * fixedComponentCharacterWeight v normal x₁ x₂ φ hφ B data z)
      (_hrange : Set.range χ.toFun = Set.range a)
      (i : Fin m) (_h0 : 0 < i.val) (_h1 : i.val < m - 1)
      (ha : ∃ F : ConnectedComponents (MulAction.fixedPoints ℂˣ (closedPoints V)),
        χ.toFun F = a i)
      (hr : a i - 1 ∈ c.1.2.chamber.twists),
      ∃ W : V.Opens, (∀ x : closedPoints V, x.val ∈ W ↔
          x.val ∈ rankCutPiece v normal x₁ x₂ φ hφ B χ (some (a i)) ha ∧
          ¬∃ y : closedPoints V,
            y.val ∈ rankCutPiece v normal x₁ x₂ φ hφ B χ (some (a i)) ha ∧ L false x y) ∧
        c.1.2.chamber.semistableLocus (a i - 1) hr =
          data.nativeCompactification.compactification.j.opensFunctor.obj W := by
  refine fun hχ hrange i h0 h1 ha hr => ?_
  obtain ⟨k, hk, hmin⟩ := minusSemistable v normal x₁ x₂ φ hφ B data χ m a c ⟨hχ, hrange⟩ i h0 h1
  obtain ⟨U, hU, hS⟩ := hmin
  have hP : (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).2.2 k =
      rankCutPiece v normal x₁ x₂ φ hφ B χ (some (a i)) ha := by
    obtain ⟨o, ho, h2, h3⟩ := rankCutPieceFamily_at v normal x₁ x₂ φ hφ B data χ k
    obtain rfl : o = some (a i) := h2.symm.trans hk
    exact h3
  have : IsIntegral ((rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).2.2 k).toScheme := by
    have : Nonempty ((rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).2.2 k).toScheme := by
      obtain ⟨p, hp⟩ := B.sourceOpen_nonempty
      obtain ⟨q, hq⟩ := B.targetOpen_nonempty
      obtain ⟨z, hz⟩ := nonempty_preirreducible_inter B.sourceOpen.isOpen B.targetOpen.isOpen
        ⟨p, hp⟩ ⟨q, hq⟩
      have : JacobsonSpace V := LocallyOfFiniteType.jacobsonSpace v
      obtain ⟨y, hy, hyc⟩ := nonempty_inter_closedPoints ⟨z, hz⟩
        (B.sourceOpen.isOpen.inter B.targetOpen.isOpen).isLocallyClosed
      exact ⟨⟨y, (pieceCommonLocus v normal x₁ x₂ φ hφ B data χ k).1 ⟨y, hyc⟩ hy.1 hy.2⟩⟩
    exact isIntegral_of_isOpenImmersion
      ((rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).2.2 k).ι
  have := rankCutPiece_quasiCompact v normal x₁ x₂ φ hφ B data χ k
  refine ⟨((rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).2.2 k).ι ''ᵁ U, fun x => ?_,
    TopologicalSpace.Opens.ext hS⟩
  rw [mem_image_iff_of_representative v normal _
    (rankCutPiece_normal v normal x₁ x₂ φ hφ B data χ k) _ false U hU x, hP]

end HodgeAtoms
