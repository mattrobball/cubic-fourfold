module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.degree_zero_augmentation
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_complex_public.cotangentCochainComplexOfSheafMap.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.degree_zero_augmentation_steps.generators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.derivedPullbackTopHomologyMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.derivedPullbackTopHomologyMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.homologyToSingleAddEquiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison.api

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {A B : Sheaf J CommRingCat.{w}} {A' B' : Sheaf K CommRingCat.{w}}
  (φ : A ⟶ B) (φ' : A' ⟶ B') (g : RingedToposMorphism B B')
  (a : (ringedInverseImage g.geometric).obj A ⟶ A')
  (comm : (ringedInverseImage g.geometric).map φ ≫ g.structureMap = a ≫ φ')

/-- The augmentation of the cotangent cochain complex in degree zero is the augmentation of
the degree-zero module of differentials. -/
private theorem extendXIso_cotangentDegreeZeroAugmentation :
    ∀ {E : Type w} [SmallCategory E] {τ : GrothendieckTopology E}
        [τ.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
        [HasWeakSheafify τ AddCommGrpCat.{w}]
        [τ.WEqualsLocallyBijective AddCommGrpCat.{w}]
        {R₀ S₀ : Sheaf τ CommRingCat.{w}} (φ : R₀ ⟶ S₀)
        [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S₀))],
        (((AlgebraicTopology.alternatingFaceMapComplex _).obj
            (cotangentSimplicialModuleOfSheafMap φ)).extendXIso ComplexShape.embeddingDownNat
              (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl)).inv ≫
          (cotangentDegreeZeroAugmentation_existsUnique φ).choose.f 0 ≫
          (singleObjXSelf (ComplexShape.up ℤ) 0 (sheafDifferentialPair φ).1).hom =
        cotangentDegreeZeroAugmentationMap φ := by
  intro E _ τ _ _ _ R₀ S₀ φ _
  apply cotangentDegreeZero_hom_ext φ
  intro V x
  have h1 := (cotangentDegreeZeroAugmentation_existsUnique φ).choose_spec.1 V x
  have h2 := cotangentDegreeZeroAugmentationMap_generator φ V (MvPolynomial.X x)
  rw [presheafCotangentAugmentedStages_zero_hom_X] at h2
  exact h1.trans h2.symm

/-- The cotangent map of a square of ringed topoi factors through the cochain comparison of
module pullback, and its cochain part commutes with the degree-zero augmentations. -/
private theorem exists_cotangentMap_cochain [(modulePullback B B' g).Additive]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B'))]
    (diffMap : (sheafDifferentialPair φ).1 ⟶
      (moduleDirectImage g).obj (sheafDifferentialPair φ').1)
    (hdiffMap : cotangentDegreeZeroAugmentationMap φ ≫ diffMap =
      (ringedToposCotangentSimplicialMap_exists φ φ' g a comm).choose.app
          (op (SimplexCategory.mk 0)) ≫
        (moduleDirectImage g).map (cotangentDegreeZeroAugmentationMap φ')) :
    ∃ n : ((modulePullback B B' g).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (cotangentCochainComplexOfSheafMap.{w} φ) ⟶ cotangentCochainComplexOfSheafMap.{w} φ',
      ringedToposCotangentMap φ φ' g a comm =
          (CategoryTheory.Sheaf.ringedToposPullbackCochainComparison B B' g).app
              (cotangentCochainComplexOfSheafMap.{w} φ) ≫ DerivedCategory.Q.map n ∧
        n ≫ (cotangentDegreeZeroAugmentation_existsUnique φ').choose =
          ((modulePullback B B' g).mapHomologicalComplex (ComplexShape.up ℤ)).map
              (cotangentDegreeZeroAugmentation_existsUnique φ).choose ≫
            ((modulePullback B B' g).mapCochainComplexSingleFunctor 0).hom.app
              (sheafDifferentialPair φ).1 ≫
            (CochainComplex.singleFunctor _ 0).map
              (((modulePullbackDirectImageAdjunction B B' g).homEquiv _ _).symm diffMap) := by
  let F := modulePullback B B' g
  let adj := modulePullbackDirectImageAdjunction B B' g
  let K₁ := cotangentCochainComplexOfSheafMap.{w} φ
  let K₂ := cotangentCochainComplexOfSheafMap.{w} φ'
  let aug₁ := (cotangentDegreeZeroAugmentation_existsUnique φ).choose
  let aug₂ := (cotangentDegreeZeroAugmentation_existsUnique φ').choose
  let μ := ringedToposCotangentMap φ φ' g a comm
  let k := (ringedToposCotangentSimplicialMap_exists φ φ' g a comm).choose
  let hdeg0 : (cotangentSimplicialModuleOfSheafMap φ).obj (op (SimplexCategory.mk 0)) ⟶
      (moduleDirectImage g).obj (sheafDifferentialPair φ').1 :=
    k.app (op (SimplexCategory.mk 0)) ≫
      (moduleDirectImage g).map (cotangentDegreeZeroAugmentationMap φ')
  let s := cotangentSimplicialModuleOfSheafMap.{w} φ
  let t := cotangentSimplicialModuleOfSheafMap.{w} φ'
  let lSimp : s ⋙ F ⟶ t := ((adj.whiskerRight _).homEquiv s t).symm k
  let lDiff : F.obj (sheafDifferentialPair φ).1 ⟶ (sheafDifferentialPair φ').1 :=
    (adj.homEquiv (sheafDifferentialPair φ).1 (sheafDifferentialPair φ').1).symm diffMap
  have haug_eq := @extendXIso_cotangentDegreeZeroAugmentation
  let E := AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso F
  let L := (AlgebraicTopology.alternatingFaceMapComplex _).obj s
  let mCh := (E.app s).hom ≫ (AlgebraicTopology.alternatingFaceMapComplex _).map lSimp
  let n : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K₁ ⟶ K₂ :=
    (HomologicalComplex.mapExtendCanonicalIso F L ComplexShape.embeddingDownNat).hom ≫
      (ComplexShape.embeddingDownNat.extendFunctor _).map mCh
  have hcochain : n ≫ aug₂ =
      (F.mapHomologicalComplex (ComplexShape.up ℤ)).map aug₁ ≫
        (F.mapCochainComplexSingleFunctor 0).hom.app (sheafDifferentialPair φ).1 ≫
        (CochainComplex.singleFunctor _ 0).map lDiff := by
    apply HomologicalComplex.Hom.ext
    funext i
    by_cases hi : i = 0
    · subst hi
      have h0 : ComplexShape.embeddingDownNat.f 0 = 0 := rfl
      let hL_iso := L.extendXIso ComplexShape.embeddingDownNat h0
      let hFL_iso := ((F.mapHomologicalComplex _).obj L).extendXIso
        ComplexShape.embeddingDownNat h0
      let hL2_iso := ((AlgebraicTopology.alternatingFaceMapComplex _).obj t).extendXIso
        ComplexShape.embeddingDownNat h0
      have hlSimp0 : lSimp.app (op (SimplexCategory.mk 0)) =
          (adj.homEquiv _ _).symm (k.app (op (SimplexCategory.mk 0))) := by
        dsimp only [lSimp]
        rw [Adjunction.homEquiv_counit]
        simp [Adjunction.whiskerRight]
        rfl
      have hn0 : n.f 0 = F.map hL_iso.hom ≫ lSimp.app (op (SimplexCategory.mk 0)) ≫
          hL2_iso.inv := by
        dsimp only [n, mCh, ComplexShape.Embedding.extendFunctor, K₁, K₂,
          cotangentCochainComplexOfSheafMap]
        rw [HomologicalComplex.comp_f, HomologicalComplex.mapExtendCanonicalIso_hom_f F L _ h0,
          HomologicalComplex.extendMap_f _ _ h0, Category.assoc]
        have hE0 : ((E.app s).hom).f 0 = 𝟙 _ :=
          AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso_hom_app_f F s 0
        rw [HomologicalComplex.comp_f, hE0]
        erw [Category.id_comp]
        change F.map hL_iso.hom ≫ hFL_iso.inv ≫ hFL_iso.hom ≫
          lSimp.app (op (SimplexCategory.mk 0)) ≫ hL2_iso.inv = _
        rw [Iso.inv_hom_id_assoc]
      have hdeg0_adj : lSimp.app (op (SimplexCategory.mk 0)) ≫
          cotangentDegreeZeroAugmentationMap φ' =
          F.map (cotangentDegreeZeroAugmentationMap φ) ≫ lDiff := by
        rw [hlSimp0, ← adj.homEquiv_naturality_right_symm]
        change (adj.homEquiv _ _).symm hdeg0 = _
        rw [show hdeg0 = cotangentDegreeZeroAugmentationMap φ ≫ diffMap from hdiffMap.symm,
          adj.homEquiv_naturality_left_symm]
      have haug1_0 : aug₁.f 0 = hL_iso.hom ≫ cotangentDegreeZeroAugmentationMap φ ≫
          (singleObjXSelf (ComplexShape.up ℤ) 0 (sheafDifferentialPair φ).1).inv := by
        have h := haug_eq φ
        dsimp only [K₁, cotangentCochainComplexOfSheafMap, hL_iso, L, s] at h ⊢
        erw [← h, ← Category.assoc, ← Category.assoc, Iso.hom_inv_id, Category.id_comp,
          Category.assoc, Iso.hom_inv_id, Category.comp_id]
        rfl
      have haug2_0 : aug₂.f 0 = hL2_iso.hom ≫ cotangentDegreeZeroAugmentationMap φ' ≫
          (singleObjXSelf (ComplexShape.up ℤ) 0 (sheafDifferentialPair φ').1).inv := by
        have h := haug_eq φ'
        dsimp only [K₂, cotangentCochainComplexOfSheafMap, hL2_iso, t] at h ⊢
        erw [← h, ← Category.assoc, ← Category.assoc, Iso.hom_inv_id, Category.id_comp,
          Category.assoc, Iso.hom_inv_id, Category.comp_id]
        rfl
      simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f]
      dsimp only [K₁, K₂, cotangentCochainComplexOfSheafMap, Functor.mapCochainComplexSingleFunctor]
      rw [hn0, haug2_0, haug1_0,
        singleMapHomologicalComplex_hom_app_self F (ComplexShape.up ℤ) 0 (sheafDifferentialPair φ).1,
        HomologicalComplex.single_map_f_self (ComplexShape.up ℤ) 0 lDiff]
      simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc]
      rw [← Category.assoc (lSimp.app (op (SimplexCategory.mk 0))), hdeg0_adj, Category.assoc,
        ← F.map_comp_assoc (singleObjXSelf (ComplexShape.up ℤ) 0 (sheafDifferentialPair φ).1).inv,
        Iso.inv_hom_id, F.map_id, Category.id_comp]
    · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (sheafDifferentialPair φ').1 i hi).eq_of_tgt _ _
  let α := CategoryTheory.Sheaf.ringedToposPullbackCochainComparison
    B
    B' g
  have hμα : μ = α.app K₁ ≫ DerivedCategory.Q.map n := by
    have hQh : DerivedCategory.Qh.map
          ((F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app K₁) =
        𝟙 (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K₁))) :=
      (congrArg DerivedCategory.Qh.map
        (show (F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app K₁ = 𝟙 _ from rfl)).trans
        (DerivedCategory.Qh.map_id _)
    dsimp only [μ, α]
    rw [ringedToposCotangentMap_def, CategoryTheory.Sheaf.ringedToposPullbackCochainComparison_app]
    dsimp only
    rw [hQh]
    erw [Category.id_comp]
    simp only [Category.assoc]
    repeat erw [Category.assoc]
    rfl
  exact ⟨n, hμα, hcochain⟩

/-- The cotangent map of a square commutes with the degree-zero augmentations, through the
comparison of derived and ordinary module pullback. No exactness of the pullback is needed. -/
theorem ringedToposCotangentMap_augmentation_of_differential
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B'))]
    (diffMap : (sheafDifferentialPair φ).1 ⟶
      (moduleDirectImage g).obj (sheafDifferentialPair φ').1)
    (hdiffMap : cotangentDegreeZeroAugmentationMap φ ≫ diffMap =
      (ringedToposCotangentSimplicialMap_exists φ φ' g a comm).choose.app
          (op (SimplexCategory.mk 0)) ≫
        (moduleDirectImage g).map (cotangentDegreeZeroAugmentationMap φ')) :
    (ringedToposTotalLeftPullback B B' g).map
        (DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique φ).choose) ≫
      ringedToposSinglePullbackComparison g 0 (sheafDifferentialPair φ).1 ≫
      (DerivedCategory.singleFunctor _ 0).map
        (((modulePullbackDirectImageAdjunction B B' g).homEquiv _ _).symm diffMap) =
    ringedToposCotangentMap φ φ' g a comm ≫
      DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique φ').choose := by
  letI : (modulePullback B B' g).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso B B' g).choose
  obtain ⟨n, hμ, hc⟩ := exists_cotangentMap_cochain φ φ' g a comm diffMap hdiffMap
  rw [hμ]
  exact derivedSingleCochainComparison_augmentation (modulePullback B B' g) (ringedToposTotalLeftPullback B B' g)
    (CategoryTheory.Sheaf.ringedToposPullbackCochainComparison B B' g) _ _ n _ hc

/-- The cotangent map of a square of ringed topoi is an isomorphism on degree-zero homology as
soon as the induced map of Kähler differentials is one. No exactness of the module pullback is
needed. -/
@[blueprint "ringed_topos_cotangent_map_homology_zero_isIso"]
theorem ringedToposCotangentMap_homology_zero_isIso_of_differential
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B'))]
    (diffMap : (sheafDifferentialPair φ).1 ⟶
      (moduleDirectImage g).obj (sheafDifferentialPair φ').1)
    (hdiffMap : cotangentDegreeZeroAugmentationMap φ ≫ diffMap =
      (ringedToposCotangentSimplicialMap_exists φ φ' g a comm).choose.app
          (op (SimplexCategory.mk 0)) ≫
        (moduleDirectImage g).map (cotangentDegreeZeroAugmentationMap φ'))
    (hiso : IsIso (((modulePullbackDirectImageAdjunction B B' g).homEquiv _ _).symm diffMap)) :
    IsIso ((DerivedCategory.homologyFunctor _ 0).map
      (ringedToposCotangentMap φ φ' g a comm)) := by
  let : (modulePullback B B' g).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso B B' g).choose
  obtain ⟨n, hμα, hcochain⟩ := exists_cotangentMap_cochain φ φ' g a comm diffMap hdiffMap
  let F := modulePullback B B' g
  let LF := ringedToposTotalLeftPullback B B' g
  let K₁ := cotangentCochainComplexOfSheafMap.{w} φ
  let K₂ := cotangentCochainComplexOfSheafMap.{w} φ'
  let Ω₁ := (sheafDifferentialPair φ).1
  let Ω₂ := (sheafDifferentialPair φ').1
  let aug₁ := (cotangentDegreeZeroAugmentation_existsUnique φ).choose
  let aug₂ := (cotangentDegreeZeroAugmentation_existsUnique φ').choose
  let γ₁ := (DerivedCategory.homologyFunctor _ 0).map (DerivedCategory.Q.map aug₁) ≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).hom.app Ω₁
  let γ₂ := (DerivedCategory.homologyFunctor _ 0).map (DerivedCategory.Q.map aug₂) ≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).hom.app Ω₂
  let μ := ringedToposCotangentMap φ φ' g a comm
  let lDiff : F.obj Ω₁ ⟶ Ω₂ :=
    ((modulePullbackDirectImageAdjunction B B' g).homEquiv Ω₁ Ω₂).symm diffMap
  let α := CategoryTheory.Sheaf.ringedToposPullbackCochainComparison B B' g
  have hK1le : (DerivedCategory.Q.obj K₁).IsLE 0 := by
    have : K₁.IsStrictlyLE 0 := by
      dsimp only [K₁, cotangentCochainComplexOfSheafMap]
      infer_instance
    rw [DerivedCategory.isLE_Q_obj_iff]
    infer_instance
  let θK := derivedPullbackTopHomologyIso g (DerivedCategory.Q.obj K₁) 0 hK1le
  have hinter : θK.hom ≫ F.map γ₁ ≫ lDiff =
      (DerivedCategory.homologyFunctor _ 0).map μ ≫ γ₂ := by
    let q := (homologyToSingleAddEquiv (DerivedCategory.Q.obj K₁) 0 hK1le
      ((DerivedCategory.homologyFunctor _ 0).obj (DerivedCategory.Q.obj K₁))).symm (𝟙 _)
    have hq : (DerivedCategory.homologyFunctor _ 0).map q ≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).hom.app _ = 𝟙 _ := by
      rw [← homologyToSingleAddEquiv_apply (DerivedCategory.Q.obj K₁) 0 hK1le]
      exact AddEquiv.apply_symm_apply _ _
    have hθ : θK.hom = (DerivedCategory.homologyFunctor _ 0).map
          (LF.map q ≫ derivedSingleCochainComparison F LF α 0 _) ≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).hom.app _ := by
      refine (derivedPullbackTopHomologyIso_def g (DerivedCategory.Q.obj K₁) 0 hK1le).trans ?_
      refine (derivedPullbackTopHomologyMap_def g (DerivedCategory.Q.obj K₁) 0 hK1le _).trans ?_
      refine (homologyToSingleAddEquiv_apply _ _ _ _ _).trans ?_
      rfl
    have hμα' : μ = α.app K₁ ≫ DerivedCategory.Q.map n := hμα
    rw [hθ, hμα']
    exact derivedSingleCochainComparison_augmentation_homology F LF α aug₁ aug₂ n lDiff
      hcochain q hq (homologyToSingle_bijective (DerivedCategory.Q.obj K₁) 0 hK1le Ω₁).injective
  have hγ₁ : IsIso γ₁ := CategoryTheory.IsIso.comp_isIso'
    (cotangentDegreeZeroAugmentation_existsUnique φ).choose_spec.2.1
    (NatIso.isIso_app_of_isIso _ _)
  haveI := hγ₁
  have hγ₂ : IsIso γ₂ := CategoryTheory.IsIso.comp_isIso'
    (cotangentDegreeZeroAugmentation_existsUnique φ').choose_spec.2.1
    (NatIso.isIso_app_of_isIso _ _)
  haveI := hγ₂
  haveI : IsIso lDiff := hiso
  haveI : IsIso θK.hom := ⟨⟨θK.inv, θK.hom_inv_id, θK.inv_hom_id⟩⟩
  have hinterIso : IsIso ((DerivedCategory.homologyFunctor _ 0).map μ ≫ γ₂) := by
    rw [← hinter]
    infer_instance
  exact @CategoryTheory.IsIso.of_isIso_comp_right _ _ _ _ _ _ γ₂ hγ₂ hinterIso

end HodgeAtoms.Stack
