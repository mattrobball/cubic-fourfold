module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece_invariant
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece_nonempty
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece_normal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece_quasi_compact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.minus_locus_piece
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.chamber_rank_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.chamber_semistable_weight_criterion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.collapsibility_ranking.fixed_component_equiv
public import Mathlib.CategoryTheory.Triangulated.Adjunction

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

section

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

/-- For every internal index `0 < i < m - 1`, with `χ` the weight-compatible ranking whose
value on each fixed component equals twice its character weight (so its range is the list
`a_0 < ⋯ < a_{m-1}`), the `ρ_{a_i-1}`-semistable locus in the compactification, computed from
`A_{\\bar B}`, is the open image under `j` of the minus locus of the rank-cut piece `B_{a_i}`,
using the zero-limit nonextension open for the action restricted to that piece. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.minus_semistable"]
theorem minusSemistable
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
    (χ : collapsibilityRanking v normal x₁ x₂ φ hφ B)
    (m : ℕ) (a : Fin m → ℤ)
    (c : RelativeGitChamberCoordinateData v normal x₁ x₂ φ hφ B data m a)
    (hχ : (let rep : ∃ (F : Over 𝐒) (i : F ⟶ Over.mk v),
          IsClosedImmersion i.left ∧
          ∀ (T : Over 𝐒) (f : T ⟶ Over.mk v),
            f ∈ (fixedPointFunctor 𝐆 (Over.mk v)).obj (Opposite.op T) ↔
              ∃ g : T ⟶ F, g ≫ i = f :=
        (by
          obtain ⟨F, i, hclosed, _, _, _, _, hpoints⟩ :=
            @fixedPointFunctor_representable_algClosed ℂ _ _ (Over.mk v) _
              ‹IsSeparated v› ‹LocallyOfFiniteType v› ‹QuasiCompact v›
          exact ⟨F, i, hclosed, fun T => (hpoints T).2⟩)
      let Z : Over 𝐒 := schemeFixedLocus 𝐆 (Over.mk v) rep
      letI : MulAction ℂˣ (closedPoints V) := ClosedPointAction.action v
      let e := fixedComponentEquiv v rep
      (∀ z : Z.left,
        χ.toFun (e (ConnectedComponents.mk z)) =
          2 * fixedComponentCharacterWeight v normal x₁ x₂ φ hφ B data z) ∧
      Set.range χ.toFun = Set.range a)) :
    let C := data.nativeCompactification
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
    let family := rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ
    ∀ (i : Fin m) (h0 : 0 < i.val) (h1 : i.val < m - 1),
      let hr : a i - 1 ∈ c.1.2.chamber.twists := by
        rw [c.1.2.selectedTwists]
        exact ⟨i, Or.inl rfl⟩
      ∃ k : Fin family.1, family.2.1 k = some (a i) ∧
        let P := family.2.2 k
        letI : Nonempty P.toScheme := rankCutPiece_nonempty v normal x₁ x₂ φ hφ B data χ k
        letI : AlgebraicGeometry.IsIntegral P.toScheme := isIntegral_of_isOpenImmersion P.ι
        letI : QuasiCompact (P.ι ≫ v) :=
          rankCutPiece_quasiCompact v normal x₁ x₂ φ hφ B data χ k
        letI : ModObj 𝐆 (Over.mk (P.ι ≫ v)) :=
          ClosedPointAction.openAction v P
            (fun g x hx => (rankCutPieceInvariant v normal x₁ x₂ φ hφ B data χ k g x).mp hx)
        let cons := OrbitLimits.construction (P.ι ≫ v)
          (rankCutPiece_normal v normal x₁ x₂ φ hφ B data χ k)
        let (_, _, _, _, _, _, _, representative, _, _, _) := cons.val
        ∃ U : P.toScheme.Opens, representative false U ∧
          (c.1.2.chamber.semistableLocus (a i - 1) hr : Set C.compactification.Xbar) =
            C.compactification.j '' (P.ι '' (U : Set P.toScheme)) := by
  have hf := chamberRankFacts v normal x₁ x₂ φ hφ B data m a c
  intro C e eX D₀ E₂ D₂ A i₂ i' family i h0 h1 hr
  have hi : i.val - 1 < i.val := Nat.sub_lt h0 Nat.one_pos
  let i₀ : Fin m := ⟨i.val - 1, lt_trans hi i.isLt⟩
  exact minusLocus_piece v normal x₁ x₂ φ hφ B data χ (a i) (hf.1 i).choose (hf.1 i).choose_spec
    ((Set.ext_iff.1 hχ.2 (a i)).2 ⟨i, rfl⟩) _
    ⟨hχ.1, fun hZ =>
      have hm := (Set.ext_iff.1 (hf.2.2.1 hZ) (a i₀)).1 ⟨i₀, rfl⟩
      ⟨hm.choose, lt_of_eq_of_lt hm.choose_spec (hf.2.1 i₀ i (Fin.lt_def.2 hi))⟩,
    fun ξ => chamberSemistable_iff_occurringWeights v normal x₁ x₂ φ hφ B data m a c
      (a i - 1) hr ξ⟩

end

end HodgeAtoms
