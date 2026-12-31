module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_quotient_projective.twist_projective

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

section

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

/-- The relative GIT quotient of the minus chamber for the final rank-cut piece is
projective over the target. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.last_piece_minus_quotient_projective"]
theorem lastPieceMinusQuotientProjective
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
    (hm : 2 ≤ (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).1)
    (a : Fin (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).1 → ℤ)
    (ha : ∀ i, (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).2.1 i = some (a i))
    (c : RelativeGitChamberCoordinateData v normal x₁ x₂ φ hφ B data
      (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).1 a)
    : let C := data.nativeCompactification
    letI := C.actionVbar
    letI := C.actionX₂
    let e : splitTorusOver 𝐒 (Fin 1) ≅ TauCeti.SplitTorus.groupScheme ℂ (Fin 1) :=
      splitTorusOverSpecIso ℂ (Fin 1)
    let eX : (splitTorusOver 𝐒 (Fin 1)).X ≅ 𝐆 := (Grp.forget _).mapIso e
    haveI : IsMonHom eX.hom := show IsMonHom e.hom.hom.hom from inferInstance
    letI : ModObj (splitTorusOver 𝐒 (Fin 1)).X (Over.mk C.compactification.p) :=
      Mod.scalarRestriction eX.hom (Over.mk C.compactification.p)
    letI : ModObj (splitTorusOver 𝐒 (Fin 1)).X (Over.mk x₂) :=
      Mod.scalarRestriction eX.hom (Over.mk x₂)
    letI : SheafOfModules.IsCoherent C.E := C.isCoherentE
    letI : C.E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent C.E
    let D₀ : TauCeti.AlgebraicGeometry.QuasicoherentSheaf X₂ := ⟨C.E, inferInstance⟩
    let E₂ : X₂.Modules := (SheafOfModules.symmetricPower X₂.sheaf 2).obj C.E
    let D₂ : TauCeti.AlgebraicGeometry.QuasicoherentSheaf X₂ := ⟨E₂, inferInstance⟩
    letI : IsLocallyNoetherian X₂ := LocallyOfFiniteType.isLocallyNoetherian x₂
    letI : SheafOfModules.IsCoherent (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf X₂.sheaf)) :=
      AlgebraicGeometry.Scheme.isCoherent_unit X₂
    let A := ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra X₂).obj D₂).obj
    let i₂ : C.compactification.Xbar ⟶ Scheme.Modules.projectiveBundle (D₂.obj : X₂.Modules) :=
      C.projectiveEmbedding.left ≫ quadraticVeroneseMap D₀
    let iC : C.compactification.Xbar ⟶ A.relativeProj :=
      i₂ ≫ (Stack.projectiveBundleIsoRelativeProj D₂).hom
    letI : IsClosedImmersion C.projectiveEmbedding.left :=
      C.projectiveEmbedding_closedImmersion
    letI : IsClosedImmersion (quadraticVeroneseMap D₀) :=
      quadraticVeroneseMap_isClosedImmersion D₀
    letI : IsClosedImmersion i₂ := inferInstanceAs (IsClosedImmersion
      (C.projectiveEmbedding.left ≫ quadraticVeroneseMap D₀))
    letI : IsClosedImmersion iC := inferInstanceAs (IsClosedImmersion
      (i₂ ≫ (Stack.projectiveBundleIsoRelativeProj D₂).hom))
    ∀ (hr : a (⟨(rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).1 - 1, by omega⟩) - 1 ∈
        c.1.2.chamber.twists),
      AlgebraicGeometry.IsGrothendieckProjective
        ((c.1.2.coordinateChamber
          (a (⟨(rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).1 - 1, by omega⟩) - 1)
          hr).coordinateAlgebra.obj.relativeProjToBase) := by
  intros
  rename_i hr
  exact relativeGitChamberDataQuotientProjective v normal x₁ x₂ φ hφ B data
    _ a c (a ⟨(rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).1 - 1, by omega⟩ - 1) hr

end

end HodgeAtoms
