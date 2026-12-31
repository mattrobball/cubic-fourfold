module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.first_piece_endpoint
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece.api
public import HodgeAtoms.Nodes.Concepts.CollapsibilityRanking
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.collapsibility_ranking.fixed_component_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.chamber_semistable_weight_criterion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.chamber_rank_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.minus_locus_open_extreme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_character_weights
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_adjacency
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.minus_piece_source_open

public section

open AlgebraicGeometry CategoryTheory Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

section

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

/-- At the minimum rank, the semistable locus for the twist below it is the image of the
source open, assuming every occurring weight at the endpoint copy of `X₁`, doubled, lies
below `a₀`; `minusLocus_open_extreme` transfers this to the strict bound for points with
no zero-limit. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.minus_endpoint_semistable"]
theorem minusEndpointSemistable
    {V : Scheme} (v : V ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk v)]
    {X₁ X₂ : Scheme} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [AlgebraicGeometry.IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (B : BirationalCobordism v normal x₁ x₂ φ hφ)
    (D : CompactifiedCobordismNodeData v normal x₁ x₂ φ hφ B)
    (χ : collapsibilityRanking v normal x₁ x₂ φ hφ B)
    (m : ℕ) (a : Fin m → ℤ)
    (c : RelativeGitChamberCoordinateData v normal x₁ x₂ φ hφ B D m a) :
    let C := D.nativeCompactification
    letI := C.actionVbar
    letI := C.actionX₂
    let e : splitTorusOver 𝐒 (Fin 1) ≅ TauCeti.SplitTorus.groupScheme ℂ (Fin 1) :=
      splitTorusOverSpecIso ℂ (Fin 1)
    let eX : (splitTorusOver 𝐒 (Fin 1)).X ≅ 𝐆 := (Grp.forget _).mapIso e
    letI : IsMonHom eX.hom := show IsMonHom e.hom.hom.hom from inferInstance
    letI : ModObj (splitTorusOver 𝐒 (Fin 1)).X (Over.mk C.compactification.p) :=
      Mod.scalarRestriction eX.hom (Over.mk C.compactification.p)
    letI : ModObj (splitTorusOver 𝐒 (Fin 1)).X (Over.mk x₂) :=
      Mod.scalarRestriction eX.hom (Over.mk x₂)
    letI : SheafOfModules.IsCoherent C.E := C.isCoherentE
    letI : C.E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent C.E
    let D₀ : QuasicoherentSheaf X₂ := ⟨C.E, inferInstance⟩
    let E₂ : X₂.Modules := (SheafOfModules.symmetricPower X₂.sheaf 2).obj C.E
    let D₂ : QuasicoherentSheaf X₂ := ⟨E₂, inferInstance⟩
    letI : IsLocallyNoetherian X₂ := LocallyOfFiniteType.isLocallyNoetherian x₂
    letI : SheafOfModules.IsCoherent (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf X₂.sheaf)) :=
      AlgebraicGeometry.Scheme.isCoherent_unit X₂
    let A := ((gradedSymmetricAlgebra X₂).obj D₂).obj
    let i₂ : C.compactification.Xbar ⟶ Scheme.Modules.projectiveBundle (D₂.obj : X₂.Modules) :=
      C.projectiveEmbedding.left ≫ quadraticVeroneseMap D₀
    let i : C.compactification.Xbar ⟶ A.relativeProj :=
      i₂ ≫ (Stack.projectiveBundleIsoRelativeProj D₂).hom
    letI : IsClosedImmersion C.projectiveEmbedding.left :=
      C.projectiveEmbedding_closedImmersion
    letI : IsClosedImmersion (quadraticVeroneseMap D₀) :=
      quadraticVeroneseMap_isClosedImmersion D₀
    letI : IsClosedImmersion i₂ :=
      inferInstanceAs (IsClosedImmersion
        (C.projectiveEmbedding.left ≫ quadraticVeroneseMap D₀))
    letI : IsClosedImmersion i :=
      inferInstanceAs (IsClosedImmersion
        (i₂ ≫ (Stack.projectiveBundleIsoRelativeProj D₂).hom))
    letI : MulAction ℂˣ (closedPoints V) := ClosedPointAction.action v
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
    let e := fixedComponentEquiv v rep
    let hpos := c.1.2.rankingWeights_nonempty
    let chamber := c.1.2.chamber
    let W := CharacterWeightDecomposition.ofLinearization x₂ C.E C.linearization
      C.actionX₂_trivial
    let occ : C.compactification.Xbar → Set ℤ := fun ξ =>
      occurringCharacterWeights x₂ C.E C.linearization C.actionX₂_trivial W
        (C.projectiveEmbedding.left ξ)
    ∀ (hχ : ∀ z : Z.left, χ.toFun (e (ConnectedComponents.mk z)) =
      2 * fixedComponentCharacterWeight v normal x₁ x₂ φ hφ B D z)
    (hrange : Set.range χ.toFun = Set.range a)
    (hstrict : ∀ ξ : X₁, ∀ b ∈ occ (C.endpoint₁.left ξ), 2 * b < a ⟨0, hpos⟩),
    ∃ hr' : a ⟨0, hpos⟩ - 1 ∈ chamber.twists,
      chamber.semistableLocus (a ⟨0, hpos⟩ - 1) hr' =
        C.compactification.j.opensFunctor.obj B.sourceOpen := by
  intro C e₀ eX D₀ E₂ D₂ A i₂ i' rep Z e hpos chamber W occ hχ hrange hstrict
  have exists_of_forall : ∀ {p : Prop} {q : p → Prop}, p → (∀ h, q h) → ∃ h, q h :=
    fun hp h => ⟨hp, h hp⟩
  refine exists_of_forall ?_ fun hr => ?_
  · have htwists := @EmbeddedRelativeGitChamberData.selectedTwists
    rw [@htwists]
    exact ⟨⟨0, hpos⟩, Or.inl rfl⟩
  let : MulAction ℂˣ (closedPoints V) := ClosedPointAction.action v
  have : JacobsonSpace V := LocallyOfFiniteType.jacobsonSpace v
  have hf := chamberRankFacts v normal x₁ x₂ φ hφ B D m a c
  obtain ⟨kA, hkA⟩ := hf.1 ⟨0, hpos⟩
  have ha : ∃ F : ConnectedComponents (MulAction.fixedPoints ℂˣ (closedPoints V)),
      χ.toFun F = a ⟨0, hpos⟩ :=
    (Set.ext_iff.1 hrange _).2 ⟨⟨0, hpos⟩, rfl⟩
  have hAmin : ∀ F : ConnectedComponents (MulAction.fixedPoints ℂˣ (closedPoints V)),
      a ⟨0, hpos⟩ ≤ χ.toFun F := by
    intro F
    have hmem : χ.toFun F ∈ Set.range a := hrange ▸ ⟨F, rfl⟩
    obtain ⟨i, hi⟩ := hmem
    rw [← hi]
    rcases eq_or_lt_of_le (Nat.zero_le i.val) with h0 | h0
    · have hi0 : i = ⟨0, hpos⟩ := Fin.ext h0.symm
      subst hi0
      exact le_rfl
    · exact le_of_lt (hf.2.1 ⟨0, hpos⟩ i (Fin.lt_def.2 h0))
  obtain ⟨W', hW'le, hW'cp, hSS⟩ := minusLocus_open_extreme v normal x₁ x₂ φ hφ B D χ hχ
    (a ⟨0, hpos⟩) kA hkA ha hstrict _
    (fun ξ => chamberSemistable_iff_occurringWeights v normal x₁ x₂ φ hφ B D m a c _ hr ξ)
  have hcp : ∀ x : closedPoints V, x.val ∈ W' ↔ x.val ∈ B.sourceOpen :=
    fun x => (hW'cp x).trans
      (minusPiece_sourceOpen v normal x₁ x₂ φ hφ B χ (a ⟨0, hpos⟩) ha hAmin x)
  have hWeq : W' = B.sourceOpen := by
    have hsub : ∀ {U W : V.Opens},
        (∀ x : closedPoints V, x.val ∈ U → x.val ∈ W) → U ≤ W := by
      intro U W hUW
      by_contra hnot
      obtain ⟨x, hx, hxU⟩ := Set.not_subset.1 hnot
      have hZ : IsLocallyClosed ((U : Set V) ∩ (W : Set V)ᶜ) :=
        U.isOpen.isLocallyClosed.inter W.isOpen.isClosed_compl.isLocallyClosed
      have hne : ((U : Set V) ∩ (W : Set V)ᶜ).Nonempty := ⟨x, hx, hxU⟩
      obtain ⟨y, ⟨hyU, hyW⟩, hyc⟩ := nonempty_inter_closedPoints hne hZ
      exact hyW (hUW ⟨y, hyc⟩ hyU)
    exact le_antisymm (hsub fun x hx => (hcp x).1 hx) (hsub fun x hx => (hcp x).2 hx)
  rw [hSS, hWeq]

end

end HodgeAtoms
