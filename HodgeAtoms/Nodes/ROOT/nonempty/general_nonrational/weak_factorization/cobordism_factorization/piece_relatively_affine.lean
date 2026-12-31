module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece_invariant
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece_nonempty
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece_quasi_compact
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.relativelyAffine
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.collapsibility_ranking.fixed_component_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf3.fixed_component_character_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.slope_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.endpoint_weight_strict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.center_locus_closed_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.boundary_limit_weight_bound
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_adjacency
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf4.strict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece.api
import HodgeAtoms.Nodes.Concepts.RankCutPiece.api

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

section

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

/-- For every compactified-cobordism datum over an algebraically closed field `K`, every strict ranking `χ` whose values
agree with the character weights of the linearized sheaf on corresponding fixed components,
and every `0 ≤ i < m`, the restricted `G_m`-action on the rank-cut open `B_{a_i}` is
relatively affine. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine"]
theorem piece_relatively_affine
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
    (hχ :
      let rep : ∃ (F : Over 𝐒) (i : F ⟶ Over.mk v),
        IsClosedImmersion i.left ∧
        ∀ (T : Over 𝐒) (f : T ⟶ Over.mk v),
          f ∈ (fixedPointFunctor 𝐆 (Over.mk v)).obj (Opposite.op T) ↔
            ∃ g : T ⟶ F, g ≫ i = f := by
        obtain ⟨F, i, hclosed, _, _, _, _, hpoints⟩ :=
          @fixedPointFunctor_representable_algClosed K _ _ (Over.mk v) _
            ‹IsSeparated v› ‹LocallyOfFiniteType v› ‹QuasiCompact v›
        exact ⟨F, i, hclosed, fun T => (hpoints T).2⟩
      let Z : Over 𝐒 := schemeFixedLocus 𝐆 (Over.mk v) rep
      letI : MulAction Kˣ (closedPoints V) := ClosedPointAction.action v
      let e := fixedComponentEquiv v rep
      ∀ z : Z.left,
        χ.toFun (e (ConnectedComponents.mk z)) =
          fixedComponentCharacterWeight v normal x₁ x₂ φ hφ B D z)
    (i : Fin (rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).1) :
    let U := (rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).2.2 i
    letI : Nonempty U.toScheme := rankCutPiece_nonempty v normal x₁ x₂ φ hφ B D χ i
    letI : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
    letI : QuasiCompact (U.ι ≫ v) := rankCutPiece_quasiCompact v normal x₁ x₂ φ hφ B D χ i
    letI : ModObj 𝐆 (Over.mk (U.ι ≫ v)) :=
      ClosedPointAction.openAction v U
        (fun u x hx => (rankCutPieceInvariant v normal x₁ x₂ φ hφ B D χ i u x).mp hx)
    relativelyAffine (G := 𝐆) (U.ι ≫ v) := by
  intro U
  obtain ⟨a, ha, -, hUa⟩ := rankCutPieceFamily_at v normal x₁ x₂ φ hφ B D χ i
  have key : ∀ (U' : V.Opens) (stable : letI := ClosedPointAction.action v
      ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ U' → (u • x).val ∈ U'),
      U' = rankCutPiece v normal x₁ x₂ φ hφ B χ a ha →
      letI := ClosedPointAction.openAction v U' stable
      relativelyAffine (G := 𝐆) (U'.ι ≫ v) := by
    intro U' stable hU'
    letI := D.nativeCompactification.actionX₂
    haveI : SheafOfModules.IsCoherent D.nativeCompactification.E :=
      D.nativeCompactification.isCoherentE
    haveI : D.nativeCompactification.E.IsQuasicoherent :=
      SheafOfModules.IsCoherent.isQuasicoherent D.nativeCompactification.E
    letI := ClosedPointAction.action v
    haveI : JacobsonSpace V := LocallyOfFiniteType.jacobsonSpace v
    have hboundary : ∀ ξ : D.nativeCompactification.compactification.Xbar,
        ξ ∉ Set.range D.nativeCompactification.compactification.j →
        (∃ y : X₁, D.nativeCompactification.endpoint₁.left y = ξ) ∨
          ∃ y : X₂, D.nativeCompactification.endpoint₂.left y = ξ := by
      intro ξ hξ
      rw [D.nativeCompactification.compactification_complement, Set.mem_compl_iff,
        not_not] at hξ
      exact hξ
    obtain ⟨β₁, hβ₁⟩ := exists_endWeight v normal x₁ x₂ φ hφ B D x₁
      D.nativeCompactification.endpoint₁ D.nativeCompactification.endpoint₁_closedImmersion
      D.nativeCompactification.endpoint₁_boundary
    obtain ⟨β₂, hβ₂⟩ := exists_endWeight v normal x₁ x₂ φ hφ B D x₂
      D.nativeCompactification.endpoint₂ D.nativeCompactification.endpoint₂_closedImmersion
      D.nativeCompactification.endpoint₂_boundary
    cases a with
    | none =>
      have htop : rankCutPiece v normal x₁ x₂ φ hφ B χ none ha = ⊤ :=
        rankCutPiece_spec v normal x₁ x₂ φ hφ B χ none ha
      have hfix : MulAction.fixedPoints Kˣ (closedPoints V) = ∅ := ha
      have hnf : ∀ x : closedPoints V, x ∉ MulAction.fixedPoints Kˣ (closedPoints V) := by
        intro x hx
        rw [hfix] at hx
        exact hx
      have hnolim : ∀ (b : Bool) (x y : closedPoints V),
          ¬ (OrbitLimits.construction v normal).val.2.2.2.2.2.1 b x y := fun b x y h =>
        hnf y (orbitLimit_fixed v normal b x y h)
      have hend := sourceOpenTargetOpen_endpointWeight v normal x₁ x₂ φ hφ B D
      have hboth : ∀ x : closedPoints V,
          β₁ ∈ occurringCharacterWeights x₂ D.nativeCompactification.E
              D.nativeCompactification.linearization
              D.nativeCompactification.actionX₂_trivial
              (CharacterWeightDecomposition.ofLinearization x₂ D.nativeCompactification.E
                D.nativeCompactification.linearization
                D.nativeCompactification.actionX₂_trivial)
              (D.nativeCompactification.projectiveEmbedding.left
                (D.nativeCompactification.compactification.j x.val)) ∧
            β₂ ∈ occurringCharacterWeights x₂ D.nativeCompactification.E
              D.nativeCompactification.linearization
              D.nativeCompactification.actionX₂_trivial
              (CharacterWeightDecomposition.ofLinearization x₂ D.nativeCompactification.E
                D.nativeCompactification.linearization
                D.nativeCompactification.actionX₂_trivial)
              (D.nativeCompactification.projectiveEmbedding.left
                (D.nativeCompactification.compactification.j x.val)) ∧ β₁ < β₂ := by
        intro x
        obtain ⟨b₀, bInf, hb₀, hbInf, hlt⟩ :=
          occurringWeights_strict_of_nonfixed v normal x₁ x₂ φ hφ B D x (hnf x)
        have hs : x.val ∈ B.sourceOpen := (hend.1 x).mpr fun ⟨y, hy⟩ => hnolim false x y hy
        have ht : x.val ∈ B.targetOpen := (hend.2.1 x).mpr fun ⟨y, hy⟩ => hnolim true x y hy
        obtain ⟨ξ, hξ⟩ := hend.2.2.1 x (hnf x) hs b₀ hb₀
        obtain ⟨ξ', hξ'⟩ := hend.2.2.2 x (hnf x) ht bInf hbInf
        have h1 : b₀ = β₁ := by
          have h := hβ₁ ξ
          rw [h] at hξ
          exact Set.mem_singleton_iff.mp hξ
        have h2 : bInf = β₂ := by
          have h := hβ₂ ξ'
          rw [h] at hξ'
          exact Set.mem_singleton_iff.mp hξ'
        subst h1 h2
        exact ⟨hb₀.1, hbInf.1, hlt⟩
      have hlt : β₁ < β₂ := by
        obtain ⟨p⟩ : Nonempty V := inferInstance
        obtain ⟨q, -, hq⟩ := nonempty_inter_closedPoints (Z := (Set.univ : Set V))
          ⟨p, trivial⟩ isOpen_univ.isLocallyClosed
        exact (hboth ⟨q, hq⟩).2.2
      refine slopeOpen_relativelyAffine D (β₁ + β₂) 2 two_pos U' stable
        (fun x => ?_) (fun ξ hξ => ?_)
      · obtain ⟨h1, h2, -⟩ := hboth x
        refine iff_of_true (by rw [hU', htop]; trivial) ⟨β₁, h1, β₂, h2, ?_, ?_⟩
        · push_cast; omega
        · push_cast; omega
      · by_contra hξj
        obtain ⟨b, hb, b', hb', h1, h2⟩ := hξ
        push_cast at h1 h2
        rcases hboundary ξ hξj with ⟨y, rfl⟩ | ⟨y, rfl⟩
        · dsimp only at hb hb'
          rw [hβ₁ y, Set.mem_singleton_iff] at hb hb'
          omega
        · dsimp only at hb hb'
          rw [hβ₂ y, Set.mem_singleton_iff] at hb hb'
          omega
    | some r =>
      obtain ⟨F, hF⟩ := id ha
      let χ' : collapsibilityRanking v normal x₁ x₂ φ hφ B :=
        { toFun := fun G => 2 * χ.toFun G
          map_rel := fun h => by
            have := χ.map_rel h
            omega
          isClosed_attracting := fun s => by
            have h := χ.isClosed_attracting (s / 2)
            have heq : ∀ G, s < 2 * χ.toFun G ↔ s / 2 < χ.toFun G := fun G => by omega
            simp only [heq]
            exact h
          isClosed_repelling := fun s => by
            have h := χ.isClosed_repelling ((s + 1) / 2)
            have heq : ∀ G, 2 * χ.toFun G < s ↔ χ.toFun G < (s + 1) / 2 := fun G => by omega
            simp only [heq]
            exact h }
      have ha2 : ∃ G, χ'.toFun G = 2 * r := ⟨F, congrArg (2 * ·) hF⟩
      have hχ' := fun z => congrArg (2 * ·) (hχ z)
      have hcrit := centerLocus_closedPoints v normal x₁ x₂ φ hφ B D χ' hχ' (2 * r) r rfl ha2
        _ (fun _ => Iff.rfl)
      have hmem : ∀ x : closedPoints V, x.val ∈ U' ↔
          x.val ∈ rankCutPiece v normal x₁ x₂ φ hφ B χ' (some (2 * r)) ha2 := by
        intro x
        rw [hU']
        refine ((rankCutPiece_spec v normal x₁ x₂ φ hφ B χ (some r) ha) x).trans
          (Iff.trans ?_ ((rankCutPiece_spec v normal x₁ x₂ φ hφ B χ' (some (2 * r)) ha2) x).symm)
        have h1 : ∀ G, χ'.toFun G < 2 * r ↔ χ.toFun G < r := fun G => by
          change 2 * χ.toFun G < 2 * r ↔ _
          omega
        have h2 : ∀ G, 2 * r < χ'.toFun G ↔ r < χ.toFun G := fun G => by
          change 2 * r < 2 * χ.toFun G ↔ _
          omega
        simp only [h1, h2]
      refine slopeOpen_relativelyAffine D r 1 one_pos U' stable
        (fun x => ?_) (fun ξ hξ => ?_)
      · refine (hmem x).trans ((hcrit x).symm.trans ?_)
        refine exists_congr fun b => and_congr_right fun _ => exists_congr fun b' =>
          and_congr_right fun _ => ?_
        push_cast
        omega
      · by_contra hξj
        obtain ⟨b, hb, b', hb', h1, h2⟩ := hξ
        push_cast at h1 h2
        -- A fixed component of rank `r`.
        let rep : ∃ (F : Over 𝐒) (i : F ⟶ Over.mk v),
            IsClosedImmersion i.left ∧
            ∀ (T : Over 𝐒) (f : T ⟶ Over.mk v),
              f ∈ (fixedPointFunctor 𝐆 (Over.mk v)).obj (Opposite.op T) ↔
                ∃ g : T ⟶ F, g ≫ i = f := by
          obtain ⟨F, i, hclosed, _, _, _, _, hpoints⟩ :=
            @fixedPointFunctor_representable_algClosed K _ _ (Over.mk v) _
              ‹IsSeparated v› ‹LocallyOfFiniteType v› ‹QuasiCompact v›
          exact ⟨F, i, hclosed, fun T => (hpoints T).2⟩
        obtain ⟨c, hc⟩ := (fixedComponentEquiv v rep).surjective F
        obtain ⟨z, hz⟩ := ConnectedComponents.surjective_coe c
        have hw : fixedComponentCharacterWeight v normal x₁ x₂ φ hφ B D z = r :=
          (hχ z).symm.trans ((congrArg χ.toFun
            ((congrArg (fixedComponentEquiv v rep) hz).trans hc)).trans hF)
        have hnot := fixedComponentWeight_notMem_ends v normal x₁ x₂ φ hφ B D z
        rcases hboundary ξ hξj with ⟨y, rfl⟩ | ⟨y, rfl⟩
        · have h := hnot.1 y
          rw [hw, hβ₁ y, Set.mem_singleton_iff] at h
          dsimp only at hb hb'
          rw [hβ₁ y, Set.mem_singleton_iff] at hb hb'
          omega
        · have h := hnot.2 y
          rw [hw, hβ₂ y, Set.mem_singleton_iff] at h
          dsimp only at hb hb'
          rw [hβ₂ y, Set.mem_singleton_iff] at hb hb'
          omega
  exact key _ _ hUa

end

end HodgeAtoms
