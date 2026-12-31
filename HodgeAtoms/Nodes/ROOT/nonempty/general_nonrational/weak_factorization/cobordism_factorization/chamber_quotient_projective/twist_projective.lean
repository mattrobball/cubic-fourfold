module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_quotient_projective.twisted_coordinate_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_quotient_projective.symmetric_weight_fg
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1_public.ofLinearization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.sym2_linearization

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

section

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

/-- For every selected twist of relative GIT chamber data of the compactified cobordism, the
relative Proj of the coordinate algebra of that twist is projective over the target. -/
@[blueprint "relative_git_chamber_data_quotient_projective"]
theorem relativeGitChamberDataQuotientProjective
    {V : Scheme.{0}} (v : V ⟶ Spec (CommRingCat.of ℂ))
    [AlgebraicGeometry.IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ z : V, IsIntegrallyClosed (V.presheaf.stalk z))
    [ModObj 𝐆 (Over.mk v)]
    {X₁ X₂ : Scheme.{0}} (x₁ : X₁ ⟶ Spec (CommRingCat.of ℂ))
    (x₂ : X₂ ⟶ Spec (CommRingCat.of ℂ))
    [AlgebraicGeometry.IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [AlgebraicGeometry.IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (B : BirationalCobordism v normal x₁ x₂ φ hφ)
    (data : CompactifiedCobordismNodeData v normal x₁ x₂ φ hφ B)
    (m : ℕ) (a : Fin m → ℤ)
    (c : RelativeGitChamberCoordinateData v normal x₁ x₂ φ hφ B data m a)
    (r : ℤ) :
    let C := data.nativeCompactification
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
    letI : IsClosedImmersion i₂ :=
      inferInstanceAs (IsClosedImmersion
        (C.projectiveEmbedding.left ≫ quadraticVeroneseMap D₀))
    letI : IsClosedImmersion iC :=
      inferInstanceAs (IsClosedImmersion
        (i₂ ≫ (Stack.projectiveBundleIsoRelativeProj D₂).hom))
    ∀ (hr : r ∈ c.1.2.chamber.twists), AlgebraicGeometry.IsGrothendieckProjective
      ((c.1.2.coordinateChamber (r) hr).coordinateAlgebra.obj.relativeProjToBase) := by
  intros
  rename_i hr
  let C := data.nativeCompactification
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
  have : SheafOfModules.IsFiniteType C.E := SheafOfModules.IsCoherent.isFiniteType C.E
  let D₀ : TauCeti.AlgebraicGeometry.QuasicoherentSheaf X₂ := ⟨C.E, inferInstance⟩
  let D₂ : TauCeti.AlgebraicGeometry.QuasicoherentSheaf X₂ :=
    ⟨(SheafOfModules.symmetricPower X₂.sheaf 2).obj C.E, inferInstance⟩
  have : IsClosedImmersion C.projectiveEmbedding.left := C.projectiveEmbedding_closedImmersion
  have : IsClosedImmersion (quadraticVeroneseMap D₀) := quadraticVeroneseMap_isClosedImmersion D₀
  have : IsClosedImmersion (C.projectiveEmbedding.left ≫ quadraticVeroneseMap D₀) := inferInstance
  have : IsClosedImmersion ((C.projectiveEmbedding.left ≫ quadraticVeroneseMap D₀) ≫
      (Stack.projectiveBundleIsoRelativeProj D₂).hom) := inferInstance
  have : IsLocallyNoetherian X₂ := LocallyOfFiniteType.isLocallyNoetherian x₂
  have : CompactSpace X₂ := QuasiCompact.compactSpace_of_compactSpace x₂
  have hE₂ : ∀ W : X₂.affineOpens, Module.Finite Γ(X₂, W.1)
      ((Scheme.Modules.sectionsFunctor W.1).obj
        ((SheafOfModules.symmetricPower X₂.sheaf 2).obj C.E)) := fun W =>
    finite_sections_symmetricPower C.E W
      (AlgebraicGeometry.Scheme.Modules.finite_sections_of_isAffineOpen C.E W.1 W.2) 2
  refine (c.1.2.coordinateChamber r hr).coordinateMap_spec.isGrothendieckProjective ?_ ?_
  · intro W
    have : SheafOfModules.IsCoherent
        (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf X₂.sheaf)) :=
      AlgebraicGeometry.Scheme.isCoherent_unit X₂
    exact fg_adjoin_symmetricCoordinateWeight x₂ _
      (sym2Linearization (G := 𝐆) x₂ C.E C.linearization) C.actionX₂_trivial
      (CharacterWeightDecomposition.ofLinearization x₂ _ _ C.actionX₂_trivial)
      ⟨W.1, W.2⟩ (hE₂ W) r
  · intro W n
    rw [TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_obj_obj_X]
    exact finite_sections_symmetricPower _ W (hE₂ W) n

end

end HodgeAtoms
