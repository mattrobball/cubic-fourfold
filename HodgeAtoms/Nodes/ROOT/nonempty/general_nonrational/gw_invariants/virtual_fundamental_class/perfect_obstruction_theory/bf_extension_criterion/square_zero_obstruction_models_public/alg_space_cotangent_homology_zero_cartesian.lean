module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.relative_differential_base_change
public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.alg_space_pullback_is_two_cartesian
import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.ringed_topos_cotangent_differential_of_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.ringed_topos_cotangent_map_homology_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_stage_equiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.degree_zero_augmentation_steps.generators

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "SpaceMap" m:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom m : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)

/-- Two left adjoints of one functor give isomorphic transposes, so a transpose
is an isomorphism for one adjunction if it is for the other. -/
private theorem isIso_homEquiv_symm_of_isIso {C D : Type*} [Category* C] [Category* D]
    {F F' : C ⥤ D} {G : D ⥤ C} (adj1 : F ⊣ G) (adj2 : F' ⊣ G) {X : C} {Y : D}
    (φ : X ⟶ G.obj Y) (h : IsIso ((adj1.homEquiv X Y).symm φ)) :
    IsIso ((adj2.homEquiv X Y).symm φ) := by
  have e : (adj1.homEquiv X Y).symm φ =
      (adj1.leftAdjointUniq adj2).hom.app X ≫ (adj2.homEquiv X Y).symm φ := by
    rw [Equiv.symm_apply_eq, Adjunction.homEquiv_unit, Functor.map_comp,
      ← Category.assoc, Adjunction.unit_leftAdjointUniq_hom_app,
      ← Adjunction.homEquiv_unit, Equiv.apply_symm_apply]
  rw [e] at h
  exact IsIso.of_isIso_comp_left ((adj1.leftAdjointUniq adj2).hom.app X) _

/-- Degree-zero cotangent base change for a Cartesian square of algebraic
spaces, with no flatness hypothesis: the small-étale ringed-topos cotangent
base-change map of the square induces an isomorphism on degree-zero
homology. On degree-zero homology the cotangent complexes are the sheaves of
relative differentials, and relative differentials commute with arbitrary
base change. -/
@[blueprint "alg_space_cotangent_homology_zero_cartesian"]
theorem algSpaceCotangentBaseChange_homology_zero_isIso_of_cartesian
    {U₀ V₀ Z₀ V'₀ : AlgSpace.{u}}
    (d : U₀ ⟶ V₀) (gZ : Z₀ ⟶ V'₀) (pr1 : Z₀ ⟶ U₀) (q : V'₀ ⟶ V₀)
    (hw : pr1 ≫ d = gZ ≫ q)
    (hcart : IsPullback pr1.hom gZ.hom d.hom q.hom)
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf
        (structureSheafCommRing (ofAlgSpace U₀).toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf
        (structureSheafCommRing (ofAlgSpace Z₀).toSchPseudofunctor)))] :
    let hU₀ := algebraicSpace_isDeligneMumford U₀
    let hV₀ := algebraicSpace_isDeligneMumford V₀
    let hZ₀ := algebraicSpace_isDeligneMumford Z₀
    let hV'₀ := algebraicSpace_isDeligneMumford V'₀
    let dm : (ofAlgSpace U₀).toSchPseudofunctor ⟶ (ofAlgSpace V₀).toSchPseudofunctor := SpaceMap d
    let gZm : (ofAlgSpace Z₀).toSchPseudofunctor ⟶ (ofAlgSpace V'₀).toSchPseudofunctor := SpaceMap gZ
    let pr1m : (ofAlgSpace Z₀).toSchPseudofunctor ⟶ (ofAlgSpace U₀).toSchPseudofunctor := SpaceMap pr1
    let qm : (ofAlgSpace V'₀).toSchPseudofunctor ⟶ (ofAlgSpace V₀).toSchPseudofunctor := SpaceMap q
    let f₁ : (ofAlgSpace Z₀).toSchPseudofunctor ⟶
        (ofAlgSpace V₀).toSchPseudofunctor := pr1m.vcomp dm
    let f₂ : (ofAlgSpace Z₀).toSchPseudofunctor ⟶
        (ofAlgSpace V₀).toSchPseudofunctor := gZm.vcomp qm
    let e₀ : f₁ ≅ f₂ :=
      CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq
        (congrArg (fun k : Z₀ ⟶ V₀ => k.hom) hw)
    let rd := inducedEtaleRingedToposMorphism dm hV₀ hU₀
    let rgZ := inducedEtaleRingedToposMorphism gZm hV'₀ hZ₀
    let rpr1 := inducedEtaleRingedToposMorphism pr1m hU₀ hZ₀
    let rq := inducedEtaleRingedToposMorphism qm hV₀ hV'₀
    let s₁ := etaleRingedToposCompositionIso dm pr1m hV₀ hU₀ hZ₀
    let s₂ := etaleRingedToposCompositionIso qm gZm hV₀ hV'₀ hZ₀
    let θ := etaleRingedToposTwoCellIso hV₀ hZ₀ e₀
    ∀ (δ₁ : Sheaf.RingedToposMorphism.Iso (rd.comp rpr1) (rq.comp rgZ)),
      (∀ A : Sheaf (etaleTopology (ofAlgSpace V₀).toSchPseudofunctor) (Type (u + 1)),
        δ₁.toGeometricIso.alpha.hom.app A =
          s₁.toGeometricIso.alpha.inv.app A ≫
          θ.toGeometricIso.alpha.hom.app A ≫
          s₂.toGeometricIso.alpha.hom.app A) →
      IsIso ((DerivedCategory.homologyFunctor _ 0).map
        (ringedToposCotangentBaseChange.{u + 1} rd rgZ rq rpr1 δ₁)) := by
  intro hU₀ hV₀ hZ₀ hV'₀ dm gZm pr1m qm f₁ f₂ e₀ rd rgZ rpr1 rq s₁ s₂ θ δ₁ hδ₁
  let φ₁ := rd.structureMap
  let φ₂ := rgZ.structureMap
  let η := rpr1
  let base := CategoryTheory.Sheaf.RingedToposMorphism.squareBaseRingMap rd rgZ rq rpr1 δ₁
  let a := base.1
  let comm : (Sheaf.ringedInverseImage η.geometric).map φ₁ ≫ η.structureMap = a ≫ φ₂ := base.2
  let F := Sheaf.modulePullback
    (structureSheafCommRing (ofAlgSpace U₀).toSchPseudofunctor)
    (structureSheafCommRing (ofAlgSpace Z₀).toSchPseudofunctor) η
  let LF := Sheaf.ringedToposTotalLeftPullback
    (structureSheafCommRing (ofAlgSpace U₀).toSchPseudofunctor)
    (structureSheafCommRing (ofAlgSpace Z₀).toSchPseudofunctor) η
  let adj := Sheaf.modulePullbackDirectImageAdjunction
    (structureSheafCommRing (ofAlgSpace U₀).toSchPseudofunctor)
    (structureSheafCommRing (ofAlgSpace Z₀).toSchPseudofunctor) η
  let Ω₁ := (sheafDifferentialPair φ₁).1
  let Ω₂ := (sheafDifferentialPair φ₂).1
  have hμdef : ringedToposCotangentBaseChange.{u + 1} rd rgZ rq rpr1 δ₁ =
      ringedToposCotangentMap φ₁ φ₂ η a comm :=
    ringedToposCotangentBaseChange_def rd rgZ rq rpr1 δ₁
  rw [hμdef]
  obtain ⟨diffMap, hdiffMap, hsections⟩ := exists_ringedToposCotangentDifferential φ₁ φ₂ η a comm
  have hcart2 : IsTwoCartesian pr1m gZm dm qm := algSpacePullbackIsTwoCartesian hcart
  obtain ⟨e, he, huniq⟩ := dmRelativeDifferentialBaseChange hV₀ hU₀ hV'₀ hZ₀ dm gZm qm pr1m hcart2
  let lDiffDm := ((HodgeAtoms.dmModulePullbackAdj pr1m hU₀ hZ₀).homEquiv Ω₁ Ω₂).symm diffMap
  have ht : (HodgeAtoms.dmModulePullbackAdj pr1m hU₀ hZ₀).homEquiv Ω₁ Ω₂ lDiffDm = diffMap :=
    Equiv.apply_symm_apply _ _
  have hlDiff_sec : DmRelativeDifferentialOnSections hV₀ hU₀ hV'₀ hZ₀ dm gZm pr1m lDiffDm := by
    refine (HodgeAtoms.dmRelativeDifferentialOnSections_iff _ _ _ _ _ _ _ _).mpr ?_
    intro V U p b
    show evaluateDirectImageSection (F := (SheafOfModules.toSheaf (ringCatSheaf
        (structureSheafCommRing (ofAlgSpace Z₀).toSchPseudofunctor)) ⋙
        sheafCompose (etaleTopology (ofAlgSpace Z₀).toSchPseudofunctor)
          (forget AddCommGrpCat.{u + 1})).obj Ω₂) η.geometric p
        (((HodgeAtoms.dmModulePullbackAdj pr1m hU₀ hZ₀).homEquiv Ω₁ Ω₂ lDiffDm).val.app
          (op V) ((sheafDifferentialPair φ₁).2.d b)) =
      (sheafDifferentialPair φ₂).2.d (cotangentPulledBackRingSections η.geometric η.structureMap p b)
    rw [ht]
    exact hsections V U p b
  have hunique : lDiffDm = e.hom := by
    apply (HodgeAtoms.dmModulePullbackAdj pr1m hU₀ hZ₀).homEquiv Ω₁ Ω₂ |>.injective
    rw [ht]
    haveI : Epi (cotangentDegreeZeroAugmentationMap φ₁) :=
      cotangentDegreeZeroAugmentationMap_epi φ₁
    apply (CategoryTheory.cancel_epi (cotangentDegreeZeroAugmentationMap φ₁)).mp
    apply cotangentDegreeZero_hom_ext φ₁
    intro V b
    have hy : (sheafDifferentialPair φ₁).2.d b =
        (cotangentDegreeZeroAugmentationMap φ₁).val.app (op V)
          (cotangentSheafGenerator φ₁ 0 V (MvPolynomial.X b)) :=
      Eq.symm ((cotangentDegreeZeroAugmentationMap_generator φ₁ V (MvPolynomial.X b)).trans
        (congrArg (fun z => (sheafDifferentialPair φ₁).2.d z)
          (presheafCotangentAugmentedStages_zero_hom_X _ _ b)))
    refine (congrArg (ConcreteCategory.hom (diffMap.val.app (op V))) hy).symm.trans (Eq.trans ?_
      (congrArg (ConcreteCategory.hom (((HodgeAtoms.dmModulePullbackAdj pr1m hU₀ hZ₀).homEquiv
        Ω₁ Ω₂ e.hom).val.app (op V))) hy))
    apply evaluateDirectImageSection_ext η.geometric
    intro U p
    exact (hsections V U p b).trans
      ((HodgeAtoms.dmRelativeDifferentialOnSections_iff _ _ _ _ _ _ _ _).mp he V U p b).symm
  have h1 : IsIso lDiffDm := by
    rw [hunique]
    infer_instance
  exact ringedToposCotangentMap_homology_zero_isIso_of_differential φ₁ φ₂ η a comm diffMap hdiffMap
    (isIso_homEquiv_symm_of_isIso (HodgeAtoms.dmModulePullbackAdj pr1m hU₀ hZ₀) adj diffMap h1)

end HodgeAtoms.Stack
