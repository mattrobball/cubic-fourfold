module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limit_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece_index
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece_invariant
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece_nonempty
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece_normal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece_quasi_compact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.minus_locus_open
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_character_weights
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.collapsibility_ranking.fixed_component_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf3.fixed_component_character_weight

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped MonObj

namespace HodgeAtoms

section

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

/-- Let `χ` be a ranking equal to twice the fixed-component weights, `A` an even attained rank with
a fixed component of smaller rank, and `SS` an open of the compactification whose points are those
at which `A - 1` lies between twice two occurring weights. Then `A` indexes a member `P` of the
rank-cut family, and `SS` is the image under `j` of the open of `P` representing the zero-limit
nonextension locus of the action restricted to `P`. -/
@[blueprint "minus_locus_piece"]
theorem minusLocus_piece
    {V : Scheme.{0}} (v : V ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk v)]
    {X₁ X₂ : Scheme.{0}} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [AlgebraicGeometry.IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (B : BirationalCobordism v normal x₁ x₂ φ hφ)
    (data : CompactifiedCobordismNodeData v normal x₁ x₂ φ hφ B)
    (χ : collapsibilityRanking v normal x₁ x₂ φ hφ B) (A k : ℤ) (hk : A = 2 * k)
    (ha : letI := ClosedPointAction.action v
      ∃ F : ConnectedComponents (MulAction.fixedPoints ℂˣ (closedPoints V)), χ.toFun F = A)
    (SS : data.nativeCompactification.compactification.Xbar.Opens)
    (H : let C := data.nativeCompactification
      letI := C.actionX₂
      letI : SheafOfModules.IsCoherent C.E := C.isCoherentE
      letI : C.E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent C.E
      let W := CharacterWeightDecomposition.ofLinearization x₂ C.E C.linearization
        C.actionX₂_trivial
      let occ : C.compactification.Xbar → Set ℤ := fun ξ =>
        occurringCharacterWeights x₂ C.E C.linearization C.actionX₂_trivial W
          (C.projectiveEmbedding.left ξ)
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
      let w := fixedComponentCharacterWeight v normal x₁ x₂ φ hφ B data
      let e := fixedComponentEquiv v rep
      letI := ClosedPointAction.action v
      (∀ z : Z.left, χ.toFun (e (ConnectedComponents.mk z)) = 2 * w z) ∧
      (Nonempty Z.left → ∃ z₁ : Z.left, 2 * w z₁ < A) ∧
      (∀ ξ, ξ ∈ SS ↔ ∃ b ∈ occ ξ, ∃ b' ∈ occ ξ, 2 * b ≤ A - 1 ∧ A - 1 ≤ 2 * b')) :
    ∃ k' : Fin (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).1,
      (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).2.1 k' = some A ∧
      let P := (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).2.2 k'
      letI : Nonempty P.toScheme := rankCutPiece_nonempty v normal x₁ x₂ φ hφ B data χ k'
      letI : AlgebraicGeometry.IsIntegral P.toScheme := isIntegral_of_isOpenImmersion P.ι
      letI : QuasiCompact (P.ι ≫ v) :=
        rankCutPiece_quasiCompact v normal x₁ x₂ φ hφ B data χ k'
      letI : ModObj 𝐆 (Over.mk (P.ι ≫ v)) :=
        ClosedPointAction.openAction v P
          (fun g x hx => (rankCutPieceInvariant v normal x₁ x₂ φ hφ B data χ k' g x).mp hx)
      let cons := OrbitLimits.construction (P.ι ≫ v)
        (rankCutPiece_normal v normal x₁ x₂ φ hφ B data χ k')
      let (_, _, _, _, _, _, _, representative, _, _, _) := cons.val
      ∃ U : P.toScheme.Opens, representative false U ∧
        (SS : Set data.nativeCompactification.compactification.Xbar) =
          data.nativeCompactification.compactification.j '' (P.ι '' (U : Set P.toScheme)) := by
  obtain ⟨hχ, hz, crit⟩ := H
  obtain ⟨W, hWU, hWpts, hSS⟩ :=
    minusLocus_open v normal x₁ x₂ φ hφ B data χ hχ A k hk ha hz SS crit
  obtain ⟨k', hk', hP⟩ := rankCutPieceFamily_index v normal x₁ x₂ φ hφ B data χ A ha
  rw [← hP] at hWU hWpts
  refine ⟨k', hk', ?_⟩
  intro P
  have : Nonempty P.toScheme := rankCutPiece_nonempty v normal x₁ x₂ φ hφ B data χ k'
  have : AlgebraicGeometry.IsIntegral P.toScheme := isIntegral_of_isOpenImmersion P.ι
  have : QuasiCompact (P.ι ≫ v) := rankCutPiece_quasiCompact v normal x₁ x₂ φ hφ B data χ k'
  refine ⟨P.ι ⁻¹ᵁ W, OrbitLimits.representative_of_open v normal P
    (rankCutPiece_normal v normal x₁ x₂ φ hφ B data χ k')
    (fun g x hx => (rankCutPieceInvariant v normal x₁ x₂ φ hφ B data χ k' g x).mp hx)
    false W hWpts, ?_⟩
  have himg : P.ι '' ((P.ι ⁻¹ᵁ W : P.toScheme.Opens) : Set P.toScheme) = (W : Set V) := by
    change P.ι '' (P.ι ⁻¹' (W : Set V)) = _
    rw [Set.image_preimage_eq_of_subset]
    rw [Scheme.Opens.range_ι]
    exact hWU
  rw [himg, hSS]
  rfl

end

end HodgeAtoms
