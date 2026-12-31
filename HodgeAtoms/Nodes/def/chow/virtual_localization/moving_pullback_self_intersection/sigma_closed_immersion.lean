module

public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionProjPair
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionGraphMap
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionSectionSigma
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.off_diagonal.closed_immersion_image
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.zero_section_closed
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.section_closed_stack
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_chart_representation
public import Hironaka.Scheme.ProjectiveBundle.Proper
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_div_eq_nfc_of_anchor.separated_hom_of_presheaf_is_separated

/-!
# Closed immersion of the canonical zero section `σ = j ∘ 0_V : X ↪ P_X(E ⊕ 𝒪_X)`
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false

local instance strongTransCategorySigma {B : Type*} [Bicategory B] {C : Type*} [Bicategory C]
    (F G : Pseudofunctor B C) :
    Category (Pseudofunctor.StrongTrans F G) :=
  CategoryTheory.Pseudofunctor.StrongTrans.homCategory (F := F) (G := G)

/-- The canonical zero section `σ = projectiveCompletionSectionSigma : X ⟶ P_X(E ⊕ 𝒪_X)`
is a closed immersion of stacks. -/
theorem projectiveCompletionSectionSigma_isClosedImmersion {S : Scheme.{u}}
    (X : StackOver S) (hX : IsDeligneMumford X.X) {r : ℕ}
    (E : StackFiniteLocallyFreeModule X.X)
    (hE : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E.pullback x).rank t = r)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r E) :
    IsClosedImmersion (projectiveCompletionSectionSigma X hX E hE bundle).left := by
  let P := (projectiveCompletionProjPair X hX E hE).1
  let q := (projectiveCompletionProjPair X hX E hE).2
  let σ := projectiveCompletionSectionSigma X hX E hE bundle
  let F := projectiveCompletionBundle X E
  let F_et := stackFiniteLocallyFree_toEtale F
  let hF_et := stackFiniteLocallyFree_toEtale_hasRank hX F (r + 1)
    (stackFiniteLocallyFree_biprod_unit_rank E hE)
  have hq : IsRepresentableWith IsSeparatedHom q.left := by
    change IsRepresentableWith IsSeparatedHom
      (stackProjectiveBundleProj X hX F_et hF_et).left
    rw [isRepresentableWith_iff]
    refine ⟨fun T => (stackProjectiveBundleStack X hX F_et hF_et).X.isGroupoid T,
      fun T => X.X.isGroupoid T, ?_⟩
    intro T x
    let M := (projectiveBundleTestModule hX F_et hF_et x).dual
    let D : SheafOfModules T.ringCatSheaf := M.obj
    haveI : D.IsLocallyFree := M.property.1
    letI : M.obj.IsQuasicoherent := inferInstanceAs D.IsQuasicoherent
    obtain ⟨R, e, hBase⟩ := stackProjectiveBundle_chart X hX F_et hF_et x
    haveI hProper : AlgebraicGeometry.IsProper M.obj.projectiveBundleπ :=
      AlgebraicGeometry.Scheme.Modules.isProper_projectiveBundleπ M.obj
    haveI hSep : AlgebraicGeometry.IsSeparated M.obj.projectiveBundleπ := IsProper.toIsSeparated
    have hπ : MorphismProperty.presheaf @AlgebraicGeometry.IsSeparated
        (yoneda.map M.obj.projectiveBundleπ) := by
      change (MorphismProperty.relative yoneda @AlgebraicGeometry.IsSeparated)
        (yoneda.map M.obj.projectiveBundleπ)
      rw [CategoryTheory.MorphismProperty.relative_map_iff]
      exact hSep
    refine ⟨R, ?_⟩
    have hRph : MorphismProperty.presheaf @AlgebraicGeometry.IsSeparated R.toBase := by
      let Psep := MorphismProperty.presheaf @AlgebraicGeometry.IsSeparated
      haveI : Psep.RespectsIso :=
        MorphismProperty.relative_respectsIso (P := @AlgebraicGeometry.IsSeparated.{u}) (F := yoneda)
      let i : Arrow.mk R.toBase ≅ Arrow.mk (yoneda.map M.obj.projectiveBundleπ) :=
        Arrow.isoMk e (Iso.refl (yoneda.obj T)) hBase.symm
      exact (MorphismProperty.arrow_mk_iso_iff Psep i).mpr hπ
    exact isSeparatedHom_of_presheaf_isSeparated R.toBase hRph
  have hcomp := projectiveCompletionSectionSigma_proj (X := X) (hX := hX) (E := E) (hE := hE) bundle
  have hleftEq : Pseudofunctor.StrongTrans.vcomp σ.left q.left =
      Pseudofunctor.StrongTrans.id X.X.toSchPseudofunctor := by
    have h := congrArg CategoryTheory.Over.Hom.left hcomp
    rw [CategoryTheory.Over.comp_left, CategoryTheory.Over.id_left] at h
    exact h
  have hsq : Pseudofunctor.StrongTrans.vcomp σ.left q.left ≅
      Pseudofunctor.StrongTrans.id X.X.toSchPseudofunctor := eqToIso hleftEq
  exact isClosedImmersion_of_isSeparated_section_stack hsq hq

/-- The canonical closed zero-section substack `Z₀ ⊂ P = P_X(E ⊕ 𝒪_X)` cut out by
`σ = projectiveCompletionSectionSigma : X ↪ P`, together with its fibrewise equivalence
`eZ : X ≃ Z₀` over `P` and point-membership characterization. -/
theorem projectiveCompletionZeroSectionSubstack_exists {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (r : ℕ) (E : StackFiniteLocallyFreeModule X.X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r E) :
    let P := (projectiveCompletionProjPair X hX.1 E bundle.rank_eq).1
    let σ := projectiveCompletionSectionSigma X hX.1 E bundle.rank_eq bundle
    ∃ (Z₀ : ClosedSubstack P.X) (eZ : StackOver.Hom X (Z₀.toStackOver P)),
      eZ.left.IsFiberwiseEquiv ∧
      (CategoryStruct.comp (X := StackOver.toOver X)
        (Y := StackOver.toOver (Z₀.toStackOver P)) (Z := StackOver.toOver P)
        eZ (Z₀.inclusionOver P) = σ) ∧
      ∀ (T : Scheme.{u}) (z : P.X.toSchPseudofunctor.obj ⟨op T⟩),
        Z₀.objects.prop ⟨op T⟩ z ↔ ∃ x : X.X.toSchPseudofunctor.obj ⟨op T⟩,
          Nonempty ((σ.left.app ⟨op T⟩).toFunctor.obj x ≅ z) :=
  closedSubstack_of_stackClosedImmersion
    (projectiveCompletionSectionSigma X hX.1 E bundle.rank_eq bundle)
    (projectiveCompletionSectionSigma_isClosedImmersion X hX.1 E bundle.rank_eq bundle)

end HodgeAtoms.Stack
