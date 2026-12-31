module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.compactification_linearized_ample
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.embedded_chambers
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projectiveBundleIsoRelativeProj_toBase
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_over_base
import Hironaka.Scheme.ProjectiveBundle.Proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.veronese_weight_even
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Modules MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing
  (QuasiCoherentGradedAlgebra)
open scoped MonObj

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

namespace HodgeAtoms

/-- Relative GIT chamber coordinate data exists for a ranked list of walls which are strictly
increasing even integers and match the weights of the fixed components. -/
@[blueprint "HodgeAtoms.nonempty_relativeGitChamberCoordinateData"]
theorem nonempty_relativeGitChamberCoordinateData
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
    (m : ℕ) (a : Fin m → ℤ) (hm : 0 < m) (hstrict : ∀ i j : Fin m, i < j → a i < a j)
    (heven : ∀ i : Fin m, ∃ k : ℤ, a i = 2 * k)
    (hgaps : ∀ i j : Fin m, i < j → 2 ≤ a j - a i) :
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
  let D₀ : QuasicoherentSheaf X₂ := ⟨C.E, inferInstance⟩
  let E₂ : X₂.Modules := (SheafOfModules.symmetricPower X₂.sheaf 2).obj C.E
  let D₂ : QuasicoherentSheaf X₂ := ⟨E₂, inferInstance⟩
  letI : IsLocallyNoetherian X₂ := LocallyOfFiniteType.isLocallyNoetherian x₂
  letI : SheafOfModules.IsCoherent (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf X₂.sheaf)) :=
    AlgebraicGeometry.Scheme.isCoherent_unit X₂
  let L₂ := sym2Linearization (G := 𝐆) x₂ C.E C.linearization
  let weight (W : X₂.Opens) (d : ℕ) (b : ℤ) :=
    symmetricCoordinateWeight x₂ D₂ L₂ W d (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ b)
  let A := ((gradedSymmetricAlgebra X₂).obj D₂).obj
  let i₂ : C.compactification.Xbar ⟶ Scheme.Modules.projectiveBundle (D₂.obj : X₂.Modules) :=
    C.projectiveEmbedding.left ≫ quadraticVeroneseMap D₀
  let i : C.compactification.Xbar ⟶ A.relativeProj :=
    i₂ ≫ (Stack.projectiveBundleIsoRelativeProj D₂).hom
  haveI : IsClosedImmersion C.projectiveEmbedding.left :=
    C.projectiveEmbedding_closedImmersion
  haveI : IsClosedImmersion (quadraticVeroneseMap D₀) :=
    quadraticVeroneseMap_isClosedImmersion D₀
  haveI : IsClosedImmersion i₂ :=
    inferInstanceAs (IsClosedImmersion
      (C.projectiveEmbedding.left ≫ quadraticVeroneseMap D₀))
  haveI : IsClosedImmersion i :=
    inferInstanceAs (IsClosedImmersion
      (i₂ ≫ (Stack.projectiveBundleIsoRelativeProj D₂).hom))
  let fullWeights : Set ℤ := projectiveWeightsOnImage x₂ E₂ L₂ C.actionX₂_trivial i₂
  let rep : ∃ (F : Over 𝐒) (j : F ⟶ Over.mk v),
      IsClosedImmersion j.left ∧
      ∀ (T : Over 𝐒) (f : T ⟶ Over.mk v),
        f ∈ (fixedPointFunctor 𝐆 (Over.mk v)).obj (Opposite.op T) ↔
          ∃ g : T ⟶ F, g ≫ j = f := by
    obtain ⟨F, j, hclosed, _, _, _, _, hpoints⟩ :=
      @fixedPointFunctor_representable_algClosed ℂ _ _ (Over.mk v) _
        ‹IsSeparated v› ‹LocallyOfFiniteType v› ‹QuasiCompact v›
    exact ⟨F, j, hclosed, fun T => (hpoints T).2⟩
  let Z := schemeFixedLocus 𝐆 (Over.mk v) rep
  (Nonempty Z.left → Set.range a = Set.range (fun z : Z.left =>
      2 * fixedComponentCharacterWeight v normal x₁ x₂ φ hφ B data z)) →
  (IsEmpty Z.left → m = 1) →
  Nonempty (RelativeGitChamberCoordinateData v normal x₁ x₂ φ hφ B data m a) := by
  intro C e eX D₀ E₂ D₂ L₂ weight A i₂ i fullWeights rep Z hZ hZ1
  letI := C.actionVbar
  letI := C.actionX₂
  haveI : IsMonHom eX.hom := show IsMonHom e.hom.hom.hom from inferInstance
  letI : ModObj (splitTorusOver 𝐒 (Fin 1)).X (Over.mk C.compactification.p) :=
    Mod.scalarRestriction eX.hom (Over.mk C.compactification.p)
  letI : ModObj (splitTorusOver 𝐒 (Fin 1)).X (Over.mk x₂) :=
    Mod.scalarRestriction eX.hom (Over.mk x₂)
  letI : SheafOfModules.IsCoherent C.E := C.isCoherentE
  letI : C.E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent C.E
  letI : IsLocallyNoetherian X₂ := LocallyOfFiniteType.isLocallyNoetherian x₂
  letI : SheafOfModules.IsCoherent (SheafOfModules.unit
      (TauCeti.SheafOfModules.ringCatSheaf X₂.sheaf)) :=
    AlgebraicGeometry.Scheme.isCoherent_unit X₂
  haveI : IsClosedImmersion C.projectiveEmbedding.left := C.projectiveEmbedding_closedImmersion
  haveI : IsClosedImmersion (quadraticVeroneseMap D₀) := quadraticVeroneseMap_isClosedImmersion D₀
  haveI : IsClosedImmersion i₂ :=
    inferInstanceAs (IsClosedImmersion
      (C.projectiveEmbedding.left ≫ quadraticVeroneseMap D₀))
  haveI : IsClosedImmersion i :=
    inferInstanceAs (IsClosedImmersion (i₂ ≫ (Stack.projectiveBundleIsoRelativeProj D₂).hom))
  have : Smooth C.compactification.p := C.smoothVbar
  have : IsLocallyNoetherian C.compactification.Xbar :=
    LocallyOfFiniteType.isLocallyNoetherian C.compactification.p
  have : CompactSpace X₂ := QuasiCompact.compactSpace_of_compactSpace x₂
  have : IsGrothendieckProjective C.pi₂.left := C.pi₂_projective
  obtain ⟨L, lin, linM, s, hample, -, -, hΦ, hE₂, eL, hcan⟩ :=
    exists_canonical_linearized_relativelyAmple_of_compactifiedCobordism v normal x₁ x₂ φ hφ B C
  obtain ⟨hjA', hjQ', hΦ1, hΦ2⟩ := hΦ
  have hfin : ∀ U : X₂.Opens, IsAffineOpen U →
      Module.Finite Γ(X₂, U) ((Scheme.Modules.sectionsFunctor U).obj D₂.obj) := by
    intro U hU
    haveI : SheafOfModules.IsCoherent E₂ := L₂.isCoherent
    exact (Scheme.Modules.isFiniteType_iff_finite_sections E₂).1 inferInstance U hU
  have hi : i ≫ A.relativeProjToBase = C.pi₂.left := by
    change (i₂ ≫ (Stack.projectiveBundleIsoRelativeProj D₂).hom) ≫ _ = _
    rw [Category.assoc, Stack.projectiveBundleIsoRelativeProj_toBase]
    change (C.projectiveEmbedding.left ≫ quadraticVeroneseMap D₀) ≫ _ = _
    rw [Category.assoc, quadraticVeroneseMap_overBase D₀]
    exact C.projectiveEmbedding_over_X₂
  have hfull : ∀ b ∈ fullWeights, Even b := fun b hb =>
    even_of_mem_projectiveWeightsOnImage_veronese (K := ℂ) x₂ C.E C.linearization
      C.actionX₂_trivial C.projectiveEmbedding.left b hb
  have htw : (selectedCobordismTwists m a).Nonempty :=
    ⟨a ⟨0, hm⟩ - 1, ⟨0, hm⟩, Or.inl rfl⟩
  have hinv := congrArg (Over.forget 𝐒).map C.pi₂_invariant
  rw [Functor.map_comp, Functor.map_comp] at hinv
  obtain ⟨chamber, hch, Q, tw, h⟩ := exists_embedded_coordinateChambers (K := ℂ)
    (x := C.compactification.p) (y := x₂) C.pi₂ D₂ hfin L₂ L hample lin s i hi eL (hcan hi)
    (selectedCobordismTwists m a) htw C.actionX₂_trivial hinv
    (fun _ _ => by rw [hΦ2, hΦ1])
  refine ⟨⟨⟨hi, ⟨hm, hstrict, heven, hgaps, chamber, Q, tw, hch,
    fun r hr => Classical.choice (h r hr)⟩⟩, hZ, hZ1, hfull, ?_⟩⟩
  intro b hb c hc hbc
  obtain ⟨k, hk⟩ := hfull b hb
  obtain ⟨l, hl⟩ := hfull c hc
  omega

end HodgeAtoms
