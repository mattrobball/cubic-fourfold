module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.sequence_pieces_cobordant
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.collapsibility_ranking.fixed_component_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf3.fixed_component_character_weight
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.scheme_fixed_locus
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.relativelyAffine
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limits
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.assembly.open_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece.api
import HodgeAtoms.Nodes.Concepts.RankCutPiece.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece_index
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.empty_fixed_locus_piece
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.boundary_limit_weight_bound
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rational_squares_commute
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.sequence_piece_cobordism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.piece_descriptions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.piece_step
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_common_locus

public section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

open ClosedPointAction

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

/-- Every piece of the ranked list of a ranking equal to twice the character weights is
relatively affine for the torus action. -/
theorem ranked_piece_relatively_affine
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
    (hχ :
      let rep : ∃ (F : Over 𝐒) (i : F ⟶ Over.mk v),
        IsClosedImmersion i.left ∧
        ∀ (T : Over 𝐒) (f : T ⟶ Over.mk v),
          f ∈ (fixedPointFunctor 𝐆 (Over.mk v)).obj (Opposite.op T) ↔
            ∃ g : T ⟶ F, g ≫ i = f := by
        obtain ⟨F, i, hclosed, _, _, _, _, hpoints⟩ :=
          @fixedPointFunctor_representable_algClosed ℂ _ _ (Over.mk v) _
            ‹IsSeparated v› ‹LocallyOfFiniteType v› ‹QuasiCompact v›
        exact ⟨F, i, hclosed, fun T => (hpoints T).2⟩
      let Z : Over 𝐒 := schemeFixedLocus 𝐆 (Over.mk v) rep
      letI : MulAction ℂˣ (closedPoints V) := ClosedPointAction.action v
      let e := fixedComponentEquiv v rep
      ∀ z : Z.left,
        χ.toFun (e (ConnectedComponents.mk z)) =
          2 * fixedComponentCharacterWeight v normal x₁ x₂ φ hφ B data z)
    (j : Fin (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).1)
    (hPs : letI := action v
      ∀ (u : ℂˣ) (x : closedPoints V), x.val ∈ (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).2.2 j → (u • x).val ∈ (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).2.2 j) :
    letI := openAction v ((rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).2.2 j) hPs
    relativelyAffine (G := 𝐆) (((rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).2.2 j).ι ≫ v) := by
  letI : MulAction ℂˣ (closedPoints V) := ClosedPointAction.action v
  have : JacobsonSpace V := LocallyOfFiniteType.jacobsonSpace v
  obtain ⟨χ₀, hχ₀⟩ := rankingWeightCompatibility v normal x₁ x₂ φ hφ B data
  have rep : ∃ (F : Over 𝐒) (i : F ⟶ Over.mk v),
      IsClosedImmersion i.left ∧
      ∀ (T : Over 𝐒) (f : T ⟶ Over.mk v),
        f ∈ (fixedPointFunctor 𝐆 (Over.mk v)).obj (Opposite.op T) ↔
          ∃ g : T ⟶ F, g ≫ i = f := by
    obtain ⟨F, i, hclosed, _, _, _, _, hpoints⟩ :=
      @fixedPointFunctor_representable_algClosed ℂ _ _ (Over.mk v) _
        ‹IsSeparated v› ‹LocallyOfFiniteType v› ‹QuasiCompact v›
    exact ⟨F, i, hclosed, fun T => (hpoints T).2⟩
  have key : ∃ k : Fin (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ₀).1,
      (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ₀).2.2 k = (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).2.2 j := by
    obtain ⟨o, ho, -, ho2⟩ := rankCutPieceFamily_at v normal x₁ x₂ φ hφ B data χ j
    rcases Set.eq_empty_or_nonempty (MulAction.fixedPoints ℂˣ (closedPoints V)) with
      hfix | ⟨y, hy⟩
    · have h1 : (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).2.2 j = ⊤ := by
        cases o with
        | none =>
          rw [ho2]
          exact rankCutPiece_spec v normal x₁ x₂ φ hφ B χ none ho
        | some r =>
          obtain ⟨F, -⟩ := ho
          obtain ⟨y, -⟩ := ConnectedComponents.surjective_coe F
          exact (Set.eq_empty_iff_forall_notMem.1 hfix y.1 y.2).elim
      have hE : IsEmpty (schemeFixedLocus 𝐆 (Over.mk v) rep).left := ⟨fun z => by
        obtain ⟨y, -⟩ := ConnectedComponents.surjective_coe
          (fixedComponentEquiv v rep (ConnectedComponents.mk z))
        exact Set.eq_empty_iff_forall_notMem.1 hfix y.1 y.2⟩
      obtain ⟨h2, h3⟩ := emptyFixedLocusPiece v normal x₁ x₂ φ hφ B data χ₀ rep hE
      exact ⟨⟨0, by omega⟩, ((h3 _).2).trans h1.symm⟩
    · cases o with
      | none =>
        exact (Set.eq_empty_iff_forall_notMem.1 ho y hy).elim
      | some r =>
        obtain ⟨F, hF⟩ := ho
        have h2 : ∀ F' : ConnectedComponents (MulAction.fixedPoints ℂˣ (closedPoints V)),
            χ.toFun F' = 2 * χ₀.toFun F' := by
          intro F'
          obtain ⟨z, hz⟩ := ConnectedComponents.surjective_coe
            ((fixedComponentEquiv v rep).symm F')
          have h3 : fixedComponentEquiv v rep (ConnectedComponents.mk z) = F' := by
            rw [hz]
            exact (fixedComponentEquiv v rep).apply_symm_apply F'
          rw [← h3]
          exact (hχ z).trans (congrArg (2 * ·) (hχ₀ z).symm)
        obtain ⟨k, -, hk⟩ := rankCutPieceFamily_index v normal x₁ x₂ φ hφ B data χ₀
          (χ₀.toFun F) ⟨F, rfl⟩
        refine ⟨k, ?_⟩
        rw [hk, ho2]
        apply opens_eq_of_closedPoints v
        intro x
        have s1 := rankCutPiece_spec v normal x₁ x₂ φ hφ B χ₀ (some (χ₀.toFun F)) ⟨F, rfl⟩
        have s2 := rankCutPiece_spec v normal x₁ x₂ φ hφ B χ (some r) ⟨F, hF⟩
        refine (s1 x).trans (Iff.trans ?_ (s2 x).symm)
        have h4 : r = 2 * χ₀.toFun F := hF.symm.trans (h2 F)
        constructor
        · rintro ⟨u, w⟩
          exact ⟨fun F' h => u F' (by rw [h2 F'] at h; omega),
            fun F' h => w F' (by rw [h2 F'] at h; omega)⟩
        · rintro ⟨u, w⟩
          exact ⟨fun F' h => u F' (by rw [h2 F']; omega),
            fun F' h => w F' (by rw [h2 F']; omega)⟩
  obtain ⟨k, hk⟩ := key
  have aux : ∀ (U : V.Opens), U = (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ₀).2.2 k →
      ∀ hPs : (∀ (u : ℂˣ) (x : closedPoints V), x.val ∈ U → (u • x).val ∈ U),
      letI := openAction v U hPs
      relativelyAffine (G := 𝐆) (U.ι ≫ v) := by
    intro U hU hPs'
    subst hU
    exact piece_relatively_affine v normal x₁ x₂ φ hφ B data χ₀ hχ₀ k
  exact aux _ hk.symm hPs

/-- A chain of geometric quotients of the no-limit opens of the ranked pieces, joined by step maps,
has its consecutive terms cobordant through the pieces. -/
theorem sequencePiecesCobordant_of_terms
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
    (hχ :
      let rep : ∃ (F : Over 𝐒) (i : F ⟶ Over.mk v),
        IsClosedImmersion i.left ∧
        ∀ (T : Over 𝐒) (f : T ⟶ Over.mk v),
          f ∈ (fixedPointFunctor 𝐆 (Over.mk v)).obj (Opposite.op T) ↔
            ∃ g : T ⟶ F, g ≫ i = f := by
        obtain ⟨F, i, hclosed, _, _, _, _, hpoints⟩ :=
          @fixedPointFunctor_representable_algClosed ℂ _ _ (Over.mk v) _
            ‹IsSeparated v› ‹LocallyOfFiniteType v› ‹QuasiCompact v›
        exact ⟨F, i, hclosed, fun T => (hpoints T).2⟩
      let Z : Over 𝐒 := schemeFixedLocus 𝐆 (Over.mk v) rep
      letI : MulAction ℂˣ (closedPoints V) := ClosedPointAction.action v
      let e := fixedComponentEquiv v rep
      ∀ z : Z.left,
        χ.toFun (e (ConnectedComponents.mk z)) =
          2 * fixedComponentCharacterWeight v normal x₁ x₂ φ hφ B data z)
    (g : V ⟶ X₂)
    (terms : Fin ((rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).1 + 1) → Σ P : V.Opens, Σ W : Over X₂, (Over.mk (P.ι ≫ g) ⟶ W))
    (maps : ∀ j : Fin (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).1,
      (terms j.castSucc).2.1.left.PartialIso (terms j.succ).2.1.left)
    (hdesc : ∀ (j : Fin (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).1) (x : closedPoints V),
      (x.val ∈ (terms j.castSucc).1 ↔ x.val ∈ (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).2.2 j ∧ ¬∃ y : closedPoints V, y.val ∈ (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).2.2 j ∧ (OrbitLimits.construction v normal).val.2.2.2.2.2.1 false x y) ∧
        (x.val ∈ (terms j.succ).1 ↔ x.val ∈ (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).2.2 j ∧ ¬∃ y : closedPoints V, y.val ∈ (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).2.2 j ∧ (OrbitLimits.construction v normal).val.2.2.2.2.2.1 true x y))
    (hgeom : ∀ k, letI := action v
      ∃ (stable : ∀ (t : ℂˣ) (x : closedPoints V), x.val ∈ (terms k).1 → (t • x).val ∈ (terms k).1)
        (h : (terms k).2.2.left ≫ (terms k).2.1.hom ≫ x₂ = (terms k).1.ι ≫ v),
        (quotients v normal).2.2.1 (terms k).1 stable ((terms k).2.1.hom ≫ x₂)
          (Over.homMk (terms k).2.2.left h))
    (hstep : ∀ j : Fin (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).1,
      ∃ (h : Set.range (V.homOfLE (show (terms j.castSucc).1 ⊓ (terms j.succ).1 ≤
            (terms j.castSucc).1 from inf_le_left) ≫ (terms j.castSucc).2.2.left) =
          Set.range (maps j).source.ι),
        Set.range (V.homOfLE (show (terms j.castSucc).1 ⊓ (terms j.succ).1 ≤
            (terms j.succ).1 from inf_le_right) ≫ (terms j.succ).2.2.left) =
            Set.range (maps j).target.ι ∧
        IsOpenImmersion.lift (maps j).source.ι (V.homOfLE (show (terms j.castSucc).1 ⊓
            (terms j.succ).1 ≤ (terms j.castSucc).1 from inf_le_left) ≫
            (terms j.castSucc).2.2.left) (le_of_eq h) ≫ (maps j).iso.hom ≫ (maps j).target.ι =
          V.homOfLE (show (terms j.castSucc).1 ⊓ (terms j.succ).1 ≤ (terms j.succ).1
            from inf_le_right) ≫ (terms j.succ).2.2.left) :
    sequencePiecesCobordant v normal x₁ x₂ φ hφ B data χ (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).1
      (fun k => (terms k).1) (fun k => (terms k).2.1) (fun k => (terms k).2.2.left)
      (fun j => maps j) := by
  refine sequencePiecesCobordant_intro v normal x₁ x₂ φ hφ B data χ (fun k => (terms k).1)
    (fun k => (terms k).2.1) (fun k => (terms k).2.2.left) (fun j => maps j) (fun j => ?_)
  have : JacobsonSpace V := LocallyOfFiniteType.jacobsonSpace v
  have hends := sourceOpenTargetOpen_endpointWeight v normal x₁ x₂ φ hφ B data
  have hle : B.sourceOpen ⊓ B.targetOpen ≤ (terms j.castSucc).1 ⊓ (terms j.succ).1 := by
    have hmem : ∀ x : closedPoints V, x.val ∈ B.sourceOpen ⊓ B.targetOpen →
        x.val ∈ (terms j.castSucc).1 ⊓ (terms j.succ).1 := by
      intro x hx
      have hp := (pieceCommonLocus v normal x₁ x₂ φ hφ B data χ j).1 x hx.1 hx.2
      exact ⟨(hdesc j x).1.2 ⟨hp, fun ⟨y, _, hy⟩ => (hends.1 x).1 hx.1 ⟨y, hy⟩⟩,
        (hdesc j x).2.2 ⟨hp, fun ⟨y, _, hy⟩ => (hends.2.1 x).1 hx.2 ⟨y, hy⟩⟩⟩
    have h1 := opens_eq_of_closedPoints v
      (B.sourceOpen ⊓ B.targetOpen ⊓ ((terms j.castSucc).1 ⊓ (terms j.succ).1))
      (B.sourceOpen ⊓ B.targetOpen) (fun x => ⟨fun h => h.1, fun h => ⟨h, hmem x h⟩⟩)
    exact h1 ▸ inf_le_right
  have hf : (maps j).IsOver (terms j.castSucc).2.1.hom (terms j.succ).2.1.hom := by
    obtain ⟨h, -, hl⟩ := hstep j
    obtain ⟨_, h1, hg1⟩ := hgeom j.castSucc
    obtain ⟨_, h2, _⟩ := hgeom j.succ
    have : AlgebraicGeometry.IsIntegral (terms j.castSucc).2.1.left := hg1.1
    have : IsReduced (maps j).source.toScheme := isReduced_of_isOpenImmersion (maps j).source.ι
    exact partialIso_isOver_of_overlap v x₂ (maps j) _ _ _ _ g h hl h1 h2
      (Over.w (terms j.castSucc).2.2) (Over.w (terms j.succ).2.2)
  exact sequencePieceCobordism_of_quotients v normal x₁ x₂ φ hφ B data χ j _ _ _ _ _ _ (maps j)
    (fun hPs => ranked_piece_relatively_affine v normal x₁ x₂ φ hφ B data χ hχ j hPs) hle
    (fun x => (hdesc j x).1) (fun x => (hdesc j x).2) (hgeom j.castSucc) (hgeom j.succ) hf
    (hstep j)

end HodgeAtoms
