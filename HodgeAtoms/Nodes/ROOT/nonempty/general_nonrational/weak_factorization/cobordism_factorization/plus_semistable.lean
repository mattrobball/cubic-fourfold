module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.chamber_semistable_weight_criterion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.chamber_rank_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.plus_locus_open
public import HodgeAtoms.Nodes.Concepts.RankCutPiece
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.collapsibility_ranking.fixed_component_equiv
public import Mathlib.CategoryTheory.Triangulated.Adjunction

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

section

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

/-- For every internal index `0 < i < m - 1`, every strict ranking `χ` agreeing pointwise with
the doubled fixed-component character weights under the fixed-component correspondence, and every
index with `a i` attained by `χ` and `a i + 1` a selected twist, the `ρ_{a_i+1}`-semistable locus
in the compactification, computed from the coordinate algebra `A_{\\bar B}`, is the open image under
`j` of the plus part `(B_{a_i})_+`: the open of the rank-cut piece `B_{a_i}` (as an open of `B`)
of points with no `∞`-limit in the piece, i.e. no extension with value in the piece. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.plus_semistable"]
theorem plusSemistable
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
    (c : RelativeGitChamberCoordinateData v normal x₁ x₂ φ hφ B data m a) :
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
    let L := (OrbitLimits.construction v normal).val.2.2.2.2.2.1
    ∀ (hχ : ∀ z : Z.left,
        χ.toFun (e (ConnectedComponents.mk z)) =
          2 * fixedComponentCharacterWeight v normal x₁ x₂ φ hφ B data z)
      (i : Fin m) (h0 : 0 < i.val) (h1 : i.val < m - 1)
      (ha : ∃ F : ConnectedComponents (MulAction.fixedPoints ℂˣ (closedPoints V)),
        χ.toFun F = a i)
      (hr : a i + 1 ∈ c.1.2.chamber.twists),
      let U := rankCutPiece v normal x₁ x₂ φ hφ B χ (some (a i)) ha
      ∃ W : V.Opens, W ≤ U ∧
        (∀ x : closedPoints V, x.val ∈ W ↔ x.val ∈ U ∧
          ¬∃ y : closedPoints V, y.val ∈ U ∧ L true x y) ∧
        c.1.2.chamber.semistableLocus (a i + 1) hr =
          C.compactification.j.opensFunctor.obj W := by
  obtain ⟨hev, -, -, hnext⟩ := chamberRankFacts v normal x₁ x₂ φ hφ B data m a c
  intro C e₀ eX D₀ E₂ D₂ A i₂ i' rep Z e L hχ i h0 h1 ha hr
  obtain ⟨k, hk⟩ := hev i
  exact plusLocus_open v normal x₁ x₂ φ hφ B data χ hχ (a i) k hk ha (hnext i h1) _
    (fun ξ => chamberSemistable_iff_occurringWeights v normal x₁ x₂ φ hφ B data m a c
      (a i + 1) hr ξ)

end

end HodgeAtoms
