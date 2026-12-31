module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.collapsibility_ranking.fixed_component_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.quotient_sequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.piece_descriptions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.term_geometric
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.sequence_assembly
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.plus_locus
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.minus_all
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.endpoint_pair
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.boundary_limit_weight_bound
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_common_locus
import HodgeAtoms.Nodes.Concepts.RankCutPiece.api

public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj

open MonoidalCategory

namespace HodgeAtoms

open ClosedPointAction

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

/-- The source and target opens have a common closed point, which lies in every piece. -/
theorem exists_common_closedPoint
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
    (j : Fin (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).1) :
    ∃ y : closedPoints V, y.val ∈ B.sourceOpen ∧ y.val ∈ B.targetOpen ∧
      y.val ∈ (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).2.2 j := by
  have : JacobsonSpace V := LocallyOfFiniteType.jacobsonSpace v
  obtain ⟨u, hu⟩ := B.sourceOpen_nonempty
  obtain ⟨u', hu'⟩ := B.targetOpen_nonempty
  obtain ⟨z, hz⟩ := nonempty_preirreducible_inter B.sourceOpen.isOpen B.targetOpen.isOpen
    ⟨u, hu⟩ ⟨u', hu'⟩
  obtain ⟨y, hy, hyc⟩ := nonempty_inter_closedPoints ⟨z, hz⟩
    (B.sourceOpen.isOpen.inter B.targetOpen.isOpen).isLocallyClosed
  exact ⟨⟨y, hyc⟩, hy.1, hy.2, (pieceCommonLocus v normal x₁ x₂ φ hφ B data χ j).1 ⟨y, hyc⟩ hy.1 hy.2⟩

/-- The semistable loci of a ranked list, described as parts of the rank-cut pieces, give the
quotient sequence of the cobordism. -/
theorem nonempty_quotientSequence_of_ranking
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
    (a : Fin (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).1 → ℤ)
    (c : RelativeGitChamberCoordinateData v normal x₁ x₂ φ hφ B data (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).1 a) :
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
    ∀ (_hn : 0 < (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).1)
      (_hχ : ∀ z : Z.left, χ.toFun (e (ConnectedComponents.mk z)) =
        2 * fixedComponentCharacterWeight v normal x₁ x₂ φ hφ B data z)
      (_hrank : ∀ (j : Fin (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).1) (r : ℤ), (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).2.1 j = some r → r = a j)
      (_hnone : ∀ j : Fin (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).1, (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).2.1 j = none → (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).1 = 1)
      (_hrange : (MulAction.fixedPoints ℂˣ (closedPoints V)).Nonempty →
        Set.range χ.toFun = Set.range a),
      Nonempty (CobordismQuotientSequence v normal x₁ x₂ φ hφ B data χ (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).1 a c) := by
  refine fun hn hχ hrank hnone hrange => ?_
  unfold CobordismQuotientSequence
  extract_lets family C e eX D₀ E₂ D₂ i₂ i' chamberData Q plusTwist minusTwist w₀ wₘ jB p
    restrict Term term₀ termₘ semistable chamberTerm plus minus term
  let := ClosedPointAction.action v
  let := C.actionVbar
  let := C.actionX₂
  have : IsMonHom eX.hom := show IsMonHom e.hom.hom.hom from inferInstance
  let := Mod.scalarRestriction eX.hom (Over.mk C.compactification.p)
  let := Mod.scalarRestriction eX.hom (Over.mk x₂)
  have : IsClosedImmersion C.projectiveEmbedding.left := C.projectiveEmbedding_closedImmersion
  have : IsClosedImmersion (quadraticVeroneseMap D₀) := quadraticVeroneseMap_isClosedImmersion D₀
  have : IsOpenImmersion jB := inferInstanceAs (IsOpenImmersion C.compactification.j)
  let jov : Over.mk v ⟶ Over.mk C.compactification.p :=
    Over.homMk C.compactification.j C.compactification.obj.ι_π
  have : IsOpenImmersion jov.left := inferInstanceAs (IsOpenImmersion C.compactification.j)
  have hequiv : γ[𝐆, Over.mk v] ≫ jov = (eX.symm.hom ⊗ₘ jov) ≫
      γ[(splitTorusOver 𝐒 (Fin 1)).X, Over.mk C.compactification.p] := by
    have : IsModHom 𝐆 jov := C.equivariant_compactification
    exact equivariant_of_scalarRestriction v _ eX jov
  have hCT : ∀ (r : ℤ) (hr : r ∈ chamberData.chamber.twists) (W : V.Opens) (b : Bool),
      (W : Set V).Nonempty → semistable r hr = jB.opensFunctor.obj W →
      (∀ s t : closedPoints V, s.val ∈ W → t.val ∈ W →
        ¬(OrbitLimits.construction v normal).val.2.2.2.2.2.1 b s t) →
      ∃ (stable : ∀ (t : ℂˣ) (x : closedPoints V), x.val ∈ (chamberTerm r hr).1 →
          (t • x).val ∈ (chamberTerm r hr).1)
        (h : (chamberTerm r hr).2.2.left ≫ (chamberTerm r hr).2.1.hom ≫ x₂ =
          (chamberTerm r hr).1.ι ≫ v),
        (quotients v normal).2.2.1 (chamberTerm r hr).1 stable ((chamberTerm r hr).2.1.hom ≫ x₂)
          (Over.homMk (chamberTerm r hr).2.2.left h) :=
    fun r hr W b hW hS hno =>
      geometricQuotient_of_chamber_comp v normal chamberData r hr eX.symm jov hequiv W hW hS b hno
  have g0 : ∃ (stable : ∀ (t : ℂˣ) (x : closedPoints V), x.val ∈ term₀.1 → (t • x).val ∈ term₀.1)
      (h : term₀.2.2.left ≫ term₀.2.1.hom ≫ x₂ = term₀.1.ι ≫ v),
      (quotients v normal).2.2.1 term₀.1 stable (term₀.2.1.hom ≫ x₂)
        (Over.homMk term₀.2.2.left h) := by
    have hq : w₀ ≫ x₂ = B.qminus := by
      have h2 : C.pi₂.left ≫ x₂ = C.compactification.p := Over.w C.pi₂
      have h3 : C.endpoint₁.left ≫ C.compactification.p = x₁ := Over.w C.endpoint₁
      change (B.kappa1.hom ≫ C.endpoint₁.left ≫ C.pi₂.left) ≫ x₂ = B.qminus
      rw [Category.assoc, Category.assoc, h2, h3]
      exact B.kappa1_over
    exact geometricQuotient_of_base_eq v normal B.sourceOpen B.sourceOpen_invariant B.qminus
      (w₀ ≫ x₂) B.piMinus hq B.geometricMinus
  have g1 : ∃ (stable : ∀ (t : ℂˣ) (x : closedPoints V), x.val ∈ termₘ.1 → (t • x).val ∈ termₘ.1)
      (h : termₘ.2.2.left ≫ termₘ.2.1.hom ≫ x₂ = termₘ.1.ι ≫ v),
      (quotients v normal).2.2.1 termₘ.1 stable (termₘ.2.1.hom ≫ x₂)
        (Over.homMk termₘ.2.2.left h) :=
    geometricQuotient_of_base_eq v normal B.targetOpen B.targetOpen_invariant B.qplus
      (wₘ ≫ x₂) B.piPlus B.kappa2_over B.geometricPlus
  have hends := sourceOpenTargetOpen_endpointWeight v normal x₁ x₂ φ hφ B data
  have hfix : ∀ j : Fin family.1, family.2.1 j ≠ none →
      (MulAction.fixedPoints ℂˣ (closedPoints V)).Nonempty := by
    intro j h
    obtain ⟨o, ho, h1, -⟩ := rankCutPieceFamily_at v normal x₁ x₂ φ hφ B data χ j
    cases o with
    | none => exact absurd h1 h
    | some r =>
      obtain ⟨F, -⟩ := ho
      obtain ⟨y, -⟩ := ConnectedComponents.surjective_coe F
      exact ⟨y.1, y.2⟩
  have hfix' : ∀ j : Fin family.1, family.1 ≠ 1 →
      (MulAction.fixedPoints ℂˣ (closedPoints V)).Nonempty :=
    fun j h => hfix j fun hn => h (hnone j hn)
  have hnone' : ∀ j : Fin family.1, family.2.1 j = none → family.1 = 1 ∧ family.2.2 j = ⊤ := by
    intro j hj
    obtain ⟨o, ho, ho1, ho2⟩ := rankCutPieceFamily_at v normal x₁ x₂ φ hφ B data χ j
    have ho3 : o = none := ho1.symm.trans hj
    subst ho3
    rw [ho2]
    exact ⟨hnone j hj, rankCutPiece_spec v normal x₁ x₂ φ hφ B χ none ho⟩
  have hplus : ∀ j : Fin family.1, j.val + 1 < family.1 → ∃ W : V.Opens,
      (∀ x : closedPoints V, x.val ∈ W ↔ x.val ∈ family.2.2 j ∧
        ¬∃ y : closedPoints V, y.val ∈ family.2.2 j ∧
          (OrbitLimits.construction v normal).val.2.2.2.2.2.1 true x y) ∧
      semistable (a j + 1) (plusTwist j) = jB.opensFunctor.obj W := by
    intro j hj
    obtain ⟨ha, hpc⟩ := exists_rankCutPiece_eq v normal x₁ x₂ φ hφ B data χ a hrank j
      (hfix' j (by omega))
    rw [hpc]
    exact exists_plusLocus v normal x₁ x₂ φ hφ B data χ family.1 a c hχ j hj ha (plusTwist j)
  have hminus : ∀ j : Fin family.1, 0 < j.val → ∃ W : V.Opens,
      (∀ x : closedPoints V, x.val ∈ W ↔ x.val ∈ family.2.2 j ∧
        ¬∃ y : closedPoints V, y.val ∈ family.2.2 j ∧
          (OrbitLimits.construction v normal).val.2.2.2.2.2.1 false x y) ∧
      semistable (a j - 1) (minusTwist j) = jB.opensFunctor.obj W := by
    intro j hj
    have hne := hfix' j (by
      have := j.isLt
      omega)
    obtain ⟨ha, hpc⟩ := exists_rankCutPiece_eq v normal x₁ x₂ φ hφ B data χ a hrank j hne
    rw [hpc]
    exact exists_minusLocus v normal x₁ x₂ φ hφ B data χ family.1 a c hχ (hrange hne) j hj ha
      (minusTwist j)
  obtain ⟨terms, maps, h1, h2, h3, h4, h5, h6⟩ := exists_quotientSequence_of_terms v normal x₂
    jB p family.1 hn a chamberData.chamber.twists plusTwist minusTwist semistable chamberTerm
    (fun _ _ => rfl) hCT B.sourceOpen B.targetOpen term₀ termₘ rfl rfl g0 g1 hends.1 hends.2.1
    B.sourceOpen_nonempty B.targetOpen_nonempty (fun j => family.2.2 j) (fun j => family.2.1 j)
    (fun j => exists_common_closedPoint v normal x₁ x₂ φ hφ B data χ j) hrank hnone' hplus hminus
    (fun hm1 j hne => single_wall_semistable v normal x₁ x₂ φ hφ B data χ family.1 a c hχ
      (hrange (hfix j hne)) hm1 j (minusTwist j) (plusTwist j))
    (fun U hU0 hUl hmid j x => mem_sequence_iff v normal x₁ x₂ φ hφ B data χ U hU0 hUl hmid j x)
  exact ⟨⟨terms, maps, h1, ⟨rfl, h2⟩, h3, h4, h5, h6⟩⟩

end HodgeAtoms
