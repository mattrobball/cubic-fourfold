module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.degree_zero_augmentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image_adjunction_public.moduleDirectImage_comp_underlying
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_stage_equiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.degree_zero_augmentation_steps.generators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.derived_homology_lift_iso_natural
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.exact_functor_single_augmentation_homology

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

private theorem mapDerivedCategoryFactorsh_comp_quotientCompQhIso
    {𝒜 ℬ : Type (u + 2)} [Category.{u + 1} 𝒜] [Category.{u + 1} ℬ]
    [Abelian 𝒜] [Abelian ℬ]
    [HasDerivedCategory.{u + 1} 𝒜] [HasDerivedCategory.{u + 1} ℬ]
    (F : 𝒜 ⥤ ℬ) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (K : CochainComplex 𝒜 ℤ) :
    F.mapDerivedCategoryFactorsh.hom.app ((HomotopyCategory.quotient 𝒜 (ComplexShape.up ℤ)).obj K) ≫
        (DerivedCategory.quotientCompQhIso ℬ).hom.app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) =
      F.mapDerivedCategory.map ((DerivedCategory.quotientCompQhIso 𝒜).hom.app K) ≫
        F.mapDerivedCategoryFactors.hom.app K := by
  have hQh : DerivedCategory.Qh.map
        ((F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app K) =
      𝟙 (DerivedCategory.Qh.obj ((HomotopyCategory.quotient ℬ (ComplexShape.up ℤ)).obj
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K))) :=
    (congrArg DerivedCategory.Qh.map
      (show (F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app K = 𝟙 _ from rfl)).trans
      (DerivedCategory.Qh.map_id _)
  have hfac := F.mapDerivedCategoryFactorsh_hom_app K
  rw [hQh] at hfac
  erw [Category.comp_id] at hfac
  rw [hfac, Category.assoc, Category.assoc, Iso.inv_hom_id_app]
  erw [Category.comp_id]

private theorem thetaObjPreimage_eq_thetaRaw
    {𝒜 ℬ : Type (u + 2)} [Category.{u + 1} 𝒜] [Category.{u + 1} ℬ]
    [Abelian 𝒜] [Abelian ℬ]
    [HasDerivedCategory.{u + 1} 𝒜] [HasDerivedCategory.{u + 1} ℬ]
    (F : 𝒜 ⥤ ℬ) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (D : DerivedCategory 𝒜 ⥤ DerivedCategory ℬ)
    (lift : F.mapDerivedCategory ⟶ D) [IsIso lift]
    (θPre : ∀ M : CochainComplex 𝒜 ℤ,
      (DerivedCategory.homologyFunctor ℬ 0).obj (D.obj (DerivedCategory.Q.obj M)) ≅
        F.obj (M.homology 0))
    (hθPre_eq : ∀ M : CochainComplex 𝒜 ℤ,
      (θPre M).hom =
        (DerivedCategory.homologyFunctor ℬ 0).map (inv (lift.app (DerivedCategory.Q.obj M))) ≫
          (DerivedCategory.homologyFunctor ℬ 0).map (F.mapDerivedCategoryFactors.hom.app M) ≫
          (DerivedCategory.homologyFunctorFactors ℬ 0).hom.app
            ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M) ≫
          ((M.sc 0).mapHomologyIso F).hom)
    (M : CochainComplex 𝒜 ℤ) :
    let K := DerivedCategory.Q.obj M
    let C := DerivedCategory.Q.objPreimage K
    let k := DerivedCategory.Q.objObjPreimageIso K
    let θK : (DerivedCategory.homologyFunctor ℬ 0).obj (D.obj K) ≅
        F.obj ((DerivedCategory.homologyFunctor 𝒜 0).obj K) :=
      ((DerivedCategory.homologyFunctor ℬ 0).mapIso (D.mapIso k)).symm ≪≫ θPre C ≪≫
        F.mapIso (((DerivedCategory.homologyFunctorFactors 𝒜 0).app C).symm ≪≫
          (DerivedCategory.homologyFunctor 𝒜 0).mapIso k)
    let θRaw : (DerivedCategory.homologyFunctor ℬ 0).obj (D.obj K) ≅
        F.obj ((DerivedCategory.homologyFunctor 𝒜 0).obj K) :=
      θPre M ≪≫ F.mapIso ((DerivedCategory.homologyFunctorFactors 𝒜 0).app M).symm
    θK.inv = θRaw.inv := by
  intro K C k θK θRaw
  suffices h : θK.hom = θRaw.hom from congrArg Iso.inv (Iso.ext h)
  let θRawAll (N : CochainComplex 𝒜 ℤ) :
      (DerivedCategory.homologyFunctor ℬ 0).obj (D.obj (DerivedCategory.Q.obj N)) ≅
        F.obj ((DerivedCategory.homologyFunctor 𝒜 0).obj (DerivedCategory.Q.obj N)) :=
    θPre N ≪≫ F.mapIso ((DerivedCategory.homologyFunctorFactors 𝒜 0).app N).symm
  have hθRawAll_eq (N : CochainComplex 𝒜 ℤ) :
      (θRawAll N).hom =
        (DerivedCategory.homologyFunctor ℬ 0).map (inv (lift.app (DerivedCategory.Q.obj N))) ≫
          (DerivedCategory.homologyFunctor ℬ 0).map (F.mapDerivedCategoryFactors.hom.app N) ≫
          (DerivedCategory.homologyFunctorFactors ℬ 0).hom.app
            ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj N) ≫
          ((N.sc 0).mapHomologyIso F).hom ≫
          F.map ((DerivedCategory.homologyFunctorFactors 𝒜 0).inv.app N) := by
    simp only [θRawAll, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv, Functor.mapIso_symm,
      hθPre_eq N, Category.assoc]
    rfl
  have hnat := derivedHomologyLiftIso_natural F D lift θRawAll hθRawAll_eq k.hom
  have hK : θK.hom = (DerivedCategory.homologyFunctor ℬ 0).map (D.map k.inv) ≫
      (θRawAll C).hom ≫ F.map ((DerivedCategory.homologyFunctor 𝒜 0).map k.hom) := by
    simp only [θK, θRawAll, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_inv,
      Functor.map_comp, Category.assoc]
  rw [hK, ← hnat, ← Category.assoc, ← CategoryTheory.Functor.map_comp, ← D.map_comp, Iso.inv_hom_id,
    D.map_id, (DerivedCategory.homologyFunctor ℬ 0).map_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- Degree-zero compatibility of `ringedToposCotangentMap` under exact module pullback:
the adjoint cohomology map intertwines the canonical degree-zero augmentations via a
differential map sending `d₁ y` to `η_*(d₂)` of the pulled-back ring section `y`. -/
@[blueprint "ringed_topos_cotangent_map_degree_zero_compat"]
theorem ringedToposCotangentMap_degreeZero_compat
    {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasWeakSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {A B : Sheaf J CommRingCat.{u + 1}} {A' B' : Sheaf K CommRingCat.{u + 1}}
    (φ₁ : A ⟶ B) (φ₂ : A' ⟶ B') (η : Sheaf.RingedToposMorphism B B')
    (a : (Sheaf.ringedInverseImage η.geometric).obj A ⟶ A')
    (comm : (Sheaf.ringedInverseImage η.geometric).map φ₁ ≫ η.structureMap = a ≫ φ₂)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf B))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf B'))]
    (hLim : PreservesFiniteLimits (Sheaf.modulePullback B B' η))
    (hColim : PreservesFiniteColimits (Sheaf.modulePullback B B' η)) :
    letI := hLim
    letI := hColim
    let F := Sheaf.modulePullback B B' η
    let LF := Sheaf.ringedToposTotalLeftPullback B B' η
    let adj := Sheaf.modulePullbackDirectImageAdjunction B B' η
    let K₁ := cotangentCochainComplexOfSheafMap.{u + 1} φ₁
    let K₂ := cotangentCochainComplexOfSheafMap.{u + 1} φ₂
    let Ω₁ := (sheafDifferentialPair φ₁).1
    let Ω₂ := (sheafDifferentialPair φ₂).1
    let aug₁ := (cotangentDegreeZeroAugmentation_existsUnique φ₁).choose
    let aug₂ := (cotangentDegreeZeroAugmentation_existsUnique φ₂).choose
    let γ₁ := (DerivedCategory.homologyFunctor _ 0).map (DerivedCategory.Q.map aug₁) ≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).hom.app Ω₁
    let γ₂ := (DerivedCategory.homologyFunctor _ 0).map (DerivedCategory.Q.map aug₂) ≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).hom.app Ω₂
    let C₀ := DerivedCategory.Q.objPreimage (DerivedCategory.Q.obj K₁)
    let k₀ := DerivedCategory.Q.objObjPreimageIso (DerivedCategory.Q.obj K₁)
    let h₀ := (Sheaf.ringedToposTotalLeftPullback_structures B B' η).2.2.choose_spec C₀ 0
    let θK : (DerivedCategory.homologyFunctor _ 0).obj (LF.obj (DerivedCategory.Q.obj K₁)) ≅
        F.obj ((DerivedCategory.homologyFunctor _ 0).obj (DerivedCategory.Q.obj K₁)) :=
      ((DerivedCategory.homologyFunctor _ 0).mapIso (LF.mapIso k₀)).symm ≪≫ h₀.choose ≪≫
        F.mapIso (((DerivedCategory.homologyFunctorFactors _ 0).app C₀).symm ≪≫
          (DerivedCategory.homologyFunctor _ 0).mapIso k₀)
    let μ := ringedToposCotangentMap φ₁ φ₂ η a comm
    let m := adj.homEquiv _ _ (θK.inv ≫ (DerivedCategory.homologyFunctor _ 0).map μ)
    let ηTypes := eqToIso (Sheaf.moduleDirectImage_comp_underlying η)
    let rRing :=
      (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction η.geometric).homEquiv _ _
        η.structureMap
    let d₂_sh : (sheafCompose K (forget CommRingCat.{u + 1})).obj B' ⟶
        (SheafOfModules.toSheaf (ringCatSheaf B') ⋙
          sheafCompose K (forget AddCommGrpCat.{u + 1})).obj Ω₂ :=
      ⟨{ app := fun U => TypeCat.ofHom (fun x => (sheafDifferentialPair φ₂).2.d x)
         naturality := fun _ _ f => by
           ext x
           exact (sheafDifferentialPair φ₂).2.d_map f x }⟩
    ∃ diffMap : Ω₁ ⟶ (Sheaf.moduleDirectImage η).obj Ω₂,
      m ≫ (Sheaf.moduleDirectImage η).map γ₂ = γ₁ ≫ diffMap ∧
      ∀ (V : C) (y : B.obj.obj (op V)),
        (ηTypes.hom.app Ω₂).hom.app (op V)
            (diffMap.val.app (op V) ((sheafDifferentialPair φ₁).2.d y)) =
          (η.geometric.R.map d₂_sh).hom.app (op V) (rRing.hom.app (op V) y) := by
  intro F LF adj K₁ K₂ Ω₁ Ω₂ aug₁ aug₂ γ₁ γ₂ C₀ k₀ h₀ θK μ m ηTypes rRing d₂_sh
  let α := (sheafCompose K (forget₂ CommRingCat RingCat.{u + 1})).map η.structureMap ≫
    (Functor.sheafPushforwardContinuousId RingCat.{u + 1} K).inv.app (ringCatSheaf B')
  let : (PresheafOfModules.pushforward.{u + 1} (F := 𝟭 D) α.hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 D) α.hom)
  let : (SheafOfModules.pushforward.{u + 1} (F := 𝟭 D) (J := K) (K := K) α).IsRightAdjoint :=
    (SheafOfModules.PullbackConstruction.adjunction.{u + 1} (F := 𝟭 D) (J := K) (K := K) α).isRightAdjoint
  let : PreservesFiniteLimits F := hLim
  let : PreservesFiniteColimits F := hColim
  let : F.Additive :=
    Classical.choose (Sheaf.modulePullback_preserves_kflat_and_quasi_iso B B' η)
  let : Functor.HasLeftDerivedFunctor
      (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso (SheafOfModules.{u + 1} (ringCatSheaf B)) (ComplexShape.up ℤ)) :=
    (Classical.choose_spec (Sheaf.modulePullback_preserves_kflat_and_quasi_iso B B' η)).2
  let W := HomotopyCategory.quasiIso (SheafOfModules.{u + 1} (ringCatSheaf B)) (ComplexShape.up ℤ)
  let LF₀ := Functor.totalLeftDerived
    (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) DerivedCategory.Qh W
  let lift : F.mapDerivedCategory ⟶ LF₀ :=
    Functor.leftDerivedLift LF₀ (Functor.totalLeftDerivedCounit _ _ _) W
      F.mapDerivedCategory F.mapDerivedCategoryFactorsh.hom
  have : IsIso lift := (Sheaf.ringedToposTotalLeftPullback_structures B B' η).2.2.choose
  -- Step 1: Build diffMap : Ω₁ ⟶ η_* Ω₂ from the simplicial map k
  let k := (ringedToposCotangentSimplicialMap_exists φ₁ φ₂ η a comm).choose
  let hdeg0 : (cotangentSimplicialModuleOfSheafMap φ₁).obj (op (SimplexCategory.mk 0)) ⟶
      (Sheaf.moduleDirectImage η).obj Ω₂ :=
    k.app (op (SimplexCategory.mk 0)) ≫
      (Sheaf.moduleDirectImage η).map (cotangentDegreeZeroAugmentationMap φ₂)
  have hδ : (cotangentSimplicialModuleOfSheafMap φ₁).δ 0 ≫ hdeg0 =
      (cotangentSimplicialModuleOfSheafMap φ₁).δ 1 ≫ hdeg0 := by
    have hstep : ∀ i : Fin 2,
        (cotangentSimplicialModuleOfSheafMap φ₁).δ i ≫ hdeg0 =
          k.app (op (SimplexCategory.mk 1)) ≫
            (Sheaf.moduleDirectImage η).map
              ((cotangentSimplicialModuleOfSheafMap φ₂).δ i ≫
                cotangentDegreeZeroAugmentationMap φ₂) := fun i => by
      dsimp only [hdeg0, SimplicialObject.δ]
      rw [← Category.assoc, k.naturality (SimplexCategory.δ i).op, Category.assoc]
      dsimp only [Functor.comp_map]
      rw [← (Sheaf.moduleDirectImage η).map_comp]
    rw [hstep 0, hstep 1, cotangentDegreeZeroAugmentationMap_δ φ₂ 0,
      cotangentDegreeZeroAugmentationMap_δ φ₂ 1]
  obtain ⟨diffMap, hdiffMap⟩ := cotangentDegreeZeroAugmentationMap_desc φ₁ hdeg0 hδ
  refine ⟨diffMap, ?_, ?_⟩
  · -- Step 2: Show m ≫ η_* γ₂ = γ₁ ≫ diffMap via exactFunctorSingleAugmentation_homology
    have haug_eq :
        ∀ {E : Type (u + 1)} [SmallCategory E] {τ : GrothendieckTopology E}
          [τ.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
          [HasWeakSheafify τ AddCommGrpCat.{u + 1}]
          [τ.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
          {R₀ S₀ : Sheaf τ CommRingCat.{u + 1}} (φ : R₀ ⟶ S₀)
          [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf S₀))],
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
    let s := cotangentSimplicialModuleOfSheafMap.{u + 1} φ₁
    let t := cotangentSimplicialModuleOfSheafMap.{u + 1} φ₂
    let lSimp : s ⋙ F ⟶ t := ((adj.whiskerRight _).homEquiv s t).symm k
    let E := AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso F
    let L := (AlgebraicTopology.alternatingFaceMapComplex _).obj s
    let mCh := (E.app s).hom ≫ (AlgebraicTopology.alternatingFaceMapComplex _).map lSimp
    let n : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K₁ ⟶ K₂ :=
      (HomologicalComplex.mapExtendCanonicalIso F L ComplexShape.embeddingDownNat).hom ≫
        (ComplexShape.embeddingDownNat.extendFunctor _).map mCh
    let lDiff : F.obj Ω₁ ⟶ Ω₂ := (adj.homEquiv Ω₁ Ω₂).symm diffMap
    have hcochain : n ≫ aug₂ =
        (F.mapHomologicalComplex (ComplexShape.up ℤ)).map aug₁ ≫
          (F.mapCochainComplexSingleFunctor 0).hom.app Ω₁ ≫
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
            cotangentDegreeZeroAugmentationMap φ₂ =
            F.map (cotangentDegreeZeroAugmentationMap φ₁) ≫ lDiff := by
          rw [hlSimp0, ← adj.homEquiv_naturality_right_symm]
          change (adj.homEquiv _ _).symm hdeg0 = _
          rw [← hdiffMap, adj.homEquiv_naturality_left_symm]
        have haug1_0 : aug₁.f 0 = hL_iso.hom ≫ cotangentDegreeZeroAugmentationMap φ₁ ≫
            (singleObjXSelf (ComplexShape.up ℤ) 0 Ω₁).inv := by
          have h := haug_eq φ₁
          dsimp only [K₁, cotangentCochainComplexOfSheafMap, hL_iso, L, s, Ω₁] at h ⊢
          erw [← h, ← Category.assoc, ← Category.assoc, Iso.hom_inv_id, Category.id_comp,
            Category.assoc, Iso.hom_inv_id, Category.comp_id]
        have haug2_0 : aug₂.f 0 = hL2_iso.hom ≫ cotangentDegreeZeroAugmentationMap φ₂ ≫
            (singleObjXSelf (ComplexShape.up ℤ) 0 Ω₂).inv := by
          have h := haug_eq φ₂
          dsimp only [K₂, cotangentCochainComplexOfSheafMap, hL2_iso, t, Ω₂] at h ⊢
          erw [← h, ← Category.assoc, ← Category.assoc, Iso.hom_inv_id, Category.id_comp,
            Category.assoc, Iso.hom_inv_id, Category.comp_id]
        simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f]
        dsimp only [K₁, K₂, cotangentCochainComplexOfSheafMap, Functor.mapCochainComplexSingleFunctor]
        rw [hn0, haug2_0, haug1_0,
          singleMapHomologicalComplex_hom_app_self F (ComplexShape.up ℤ) 0 Ω₁,
          HomologicalComplex.single_map_f_self (ComplexShape.up ℤ) 0 lDiff]
        simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc]
        rw [← Category.assoc (lSimp.app (op (SimplexCategory.mk 0))), hdeg0_adj, Category.assoc,
          ← F.map_comp_assoc (singleObjXSelf (ComplexShape.up ℤ) 0 Ω₁).inv,
          Iso.inv_hom_id, F.map_id, Category.id_comp]
      · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 Ω₂ i hi).eq_of_tgt _ _
    have hμ : lift.app (DerivedCategory.Q.obj K₁) ≫ μ =
        F.mapDerivedCategoryFactors.hom.app K₁ ≫ DerivedCategory.Q.map n := by
      have hμ_def : μ = LF₀.map ((DerivedCategory.quotientCompQhIso _).inv.app K₁) ≫
          ((F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalLeftDerivedCounit
            DerivedCategory.Qh W).app ((HomotopyCategory.quotient _ _).obj K₁) ≫
          (DerivedCategory.quotientCompQhIso _).hom.app
            ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K₁) ≫
          DerivedCategory.Q.map n :=
        ringedToposCotangentMap_def φ₁ φ₂ η a comm
      rw [hμ_def, ← Category.assoc, ← Category.assoc]
      have hnat_lift := (lift.naturality ((DerivedCategory.quotientCompQhIso _).inv.app K₁)).symm
      rw [hnat_lift, Category.assoc]
      have hfac := Functor.leftDerived_fac_app LF₀
        ((F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalLeftDerivedCounit
          DerivedCategory.Qh W) W F.mapDerivedCategory F.mapDerivedCategoryFactorsh.hom
        ((HomotopyCategory.quotient _ _).obj K₁)
      rw [Category.assoc (F.mapDerivedCategory.map _), ← Category.assoc (lift.app _)]
      dsimp only [Functor.comp_obj]
      rw [hfac, ← Category.assoc (F.mapDerivedCategoryFactorsh.hom.app _),
        mapDerivedCategoryFactorsh_comp_quotientCompQhIso F K₁,
        ← Category.assoc, ← Category.assoc (F.mapDerivedCategory.map _),
        ← F.mapDerivedCategory.map_comp, Iso.inv_hom_id_app,
        F.mapDerivedCategory.map_id, Category.id_comp]
    let θPre (M : CochainComplex (SheafOfModules.{u + 1} (ringCatSheaf B)) ℤ) :=
      ((Sheaf.ringedToposTotalLeftPullback_structures B B' η).2.2.choose_spec M 0).choose
    have hθPre_eq (M : CochainComplex (SheafOfModules.{u + 1} (ringCatSheaf B)) ℤ) :
        (θPre M).hom =
          (DerivedCategory.homologyFunctor _ 0).map (inv (lift.app (DerivedCategory.Q.obj M))) ≫
            (DerivedCategory.homologyFunctor _ 0).map (F.mapDerivedCategoryFactors.hom.app M) ≫
            (DerivedCategory.homologyFunctorFactors _ 0).hom.app
              ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M) ≫
            ((M.sc 0).mapHomologyIso F).hom := by
      dsimp only [θPre]
      rw [((Sheaf.ringedToposTotalLeftPullback_structures B B' η).2.2.choose_spec M 0).choose_spec]
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
      rfl
    let θRaw : (DerivedCategory.homologyFunctor _ 0).obj (LF₀.obj (DerivedCategory.Q.obj K₁)) ≅
        F.obj ((DerivedCategory.homologyFunctor _ 0).obj (DerivedCategory.Q.obj K₁)) :=
      θPre K₁ ≪≫ F.mapIso ((DerivedCategory.homologyFunctorFactors _ 0).app K₁).symm
    have hθRaw_eq :
        θRaw.hom =
          (DerivedCategory.homologyFunctor _ 0).map (inv (lift.app (DerivedCategory.Q.obj K₁))) ≫
            (DerivedCategory.homologyFunctor _ 0).map (F.mapDerivedCategoryFactors.hom.app K₁) ≫
            (DerivedCategory.homologyFunctorFactors _ 0).hom.app
              ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K₁) ≫
            ((K₁.sc 0).mapHomologyIso F).hom ≫
            F.map ((DerivedCategory.homologyFunctorFactors _ 0).inv.app K₁) := by
      simp only [θRaw, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv, Functor.mapIso_symm,
        hθPre_eq K₁, Category.assoc]
      rfl
    have hθ_eq : θK.inv = θRaw.inv :=
      thetaObjPreimage_eq_thetaRaw F LF₀ lift θPre hθPre_eq K₁
    have hhom := exactFunctorSingleAugmentation_homology F LF₀ lift K₁ K₂ Ω₁ Ω₂ aug₁ aug₂ n lDiff
      hcochain μ hμ θRaw hθRaw_eq
    dsimp only [m, γ₁, γ₂]
    rw [← adj.homEquiv_naturality_right, Category.assoc, hθ_eq]
    have hhom' : θRaw.inv ≫ (DerivedCategory.homologyFunctor _ 0).map μ ≫
          ((DerivedCategory.homologyFunctor _ 0).map (DerivedCategory.Q.map aug₂) ≫
            (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).hom.app Ω₂) =
        F.map ((DerivedCategory.homologyFunctor _ 0).map (DerivedCategory.Q.map aug₁) ≫
          (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).hom.app Ω₁) ≫ lDiff := by
      simpa only [Category.assoc] using hhom
    rw [hhom', adj.homEquiv_naturality_left]
    dsimp only [lDiff, Functor.id_obj]
    rw [Equiv.apply_symm_apply]
  · -- Step 3: Evaluate diffMap on d₁(y) via evaluateDirectImageSection_ext
    intro V y
    apply evaluateDirectImageSection_ext η.geometric
    intro U p
    let T₂ := SheafOfModules.toSheaf (ringCatSheaf B') ⋙
      sheafCompose K (forget AddCommGrpCat.{u + 1})
    have hy : (sheafDifferentialPair φ₁).2.d y =
        (cotangentDegreeZeroAugmentationMap φ₁).val.app (op V)
          (cotangentSheafGenerator φ₁ 0 V (MvPolynomial.X y)) := by
      rw [cotangentDegreeZeroAugmentationMap_generator φ₁ V (MvPolynomial.X y),
        presheafCotangentAugmentedStages_zero_hom_X]
    rw [hy]
    have hdiff_app :
        diffMap.val.app (op V) ((cotangentDegreeZeroAugmentationMap φ₁).val.app (op V)
          (cotangentSheafGenerator φ₁ 0 V (MvPolynomial.X y))) =
        ((Sheaf.moduleDirectImage η).map (cotangentDegreeZeroAugmentationMap φ₂)).val.app (op V)
          ((k.app (op (SimplexCategory.mk 0))).val.app (op V)
            (cotangentSheafGenerator φ₁ 0 V (MvPolynomial.X y))) :=
      congrArg (fun f => f.val.app (op V) (cotangentSheafGenerator φ₁ 0 V (MvPolynomial.X y)))
        hdiffMap
    rw [hdiff_app]
    have hnat_ηTypes := ηTypes.hom.naturality (cotangentDegreeZeroAugmentationMap φ₂)
    have hη_app := congrArg (fun f => f.hom.app (op V)
      ((k.app (op (SimplexCategory.mk 0))).val.app (op V)
        (cotangentSheafGenerator φ₁ 0 V (MvPolynomial.X y)))) hnat_ηTypes
    change (ηTypes.hom.app Ω₂).hom.app (op V)
        (((Sheaf.moduleDirectImage η).map (cotangentDegreeZeroAugmentationMap φ₂)).val.app (op V)
          ((k.app (op (SimplexCategory.mk 0))).val.app (op V)
            (cotangentSheafGenerator φ₁ 0 V (MvPolynomial.X y)))) =
      (η.geometric.R.map (T₂.map (cotangentDegreeZeroAugmentationMap φ₂))).hom.app (op V)
        ((ηTypes.hom.app ((cotangentSimplicialModuleOfSheafMap φ₂).obj (op (SimplexCategory.mk 0)))).hom.app (op V)
          ((k.app (op (SimplexCategory.mk 0))).val.app (op V)
            (cotangentSheafGenerator φ₁ 0 V (MvPolynomial.X y)))) at hη_app
    rw [hη_app, evaluateDirectImageSection_map η.geometric
      (T₂.map (cotangentDegreeZeroAugmentationMap φ₂)) p,
      evaluateDirectImageSection_map η.geometric d₂_sh p,
      evaluateDirectImageSection_ring η.geometric η.structureMap p y]
    have hk0 := (ringedToposCotangentSimplicialMap_exists φ₁ φ₂ η a comm).choose_spec.1
      0 V U p (MvPolynomial.X y)
    have hηTypes_id :
        (ηTypes.hom.app ((cotangentSimplicialModuleOfSheafMap φ₂).obj (op (SimplexCategory.mk 0)))).hom.app (op V)
          ((k.app (op (SimplexCategory.mk 0))).val.app (op V)
            (cotangentSheafGenerator φ₁ 0 V (MvPolynomial.X y))) =
        (k.app (op (SimplexCategory.mk 0))).val.app (op V)
          (cotangentSheafGenerator φ₁ 0 V (MvPolynomial.X y)) := rfl
    rw [hηTypes_id, hk0]
    change (cotangentDegreeZeroAugmentationMap φ₂).val.app (op U)
        (cotangentSheafGenerator φ₂ 0 U
          ((PresheafPolynomial.stageEquiv φ₂.hom (op U) 1).symm
            (TauCeti.PolynomialResolution.map
              (cotangentPulledBackRingSections η.geometric a p)
              (cotangentPulledBackRingSections η.geometric η.structureMap p) 1
              (PresheafPolynomial.stageEquiv φ₁.hom (op V) 1 (MvPolynomial.X y))))) =
      (sheafDifferentialPair φ₂).2.d
        (cotangentPulledBackRingSections η.geometric η.structureMap p y)
    rw [PresheafPolynomial.stageEquiv_one_X φ₁.hom (op V) y,
      TauCeti.PolynomialResolution.map_stage_succ, TauCeti.PolynomialResolution.map_stage_zero]
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.rename_X, MvPolynomial.map_X]
    have hsymm := (PresheafPolynomial.stageEquiv φ₂.hom (op U) 1).symm_apply_eq.mpr
      (PresheafPolynomial.stageEquiv_one_X φ₂.hom (op U)
        (cotangentPulledBackRingSections η.geometric η.structureMap p y)).symm
    rw [hsymm, cotangentDegreeZeroAugmentationMap_generator φ₂ U _,
      presheafCotangentAugmentedStages_zero_hom_X]

end HodgeAtoms.Stack
