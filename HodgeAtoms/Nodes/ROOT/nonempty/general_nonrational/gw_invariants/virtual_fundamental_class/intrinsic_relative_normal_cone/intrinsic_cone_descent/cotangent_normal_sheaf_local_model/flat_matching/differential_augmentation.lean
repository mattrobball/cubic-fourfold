module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.degree_zero_augmentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image_adjunction_public.moduleDirectImage_comp_underlying
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_stage_equiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.degree_zero_augmentation_steps.generators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.ringed_topos_cotangent_map_homology_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_ext
public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u
set_option backward.isDefEq.respectTransparency false in
/-- The derived augmentation commutes with change of rings and sites,
with the ordinary map specified on pulled differentials at every point. -/
theorem chartDifferential_augmentation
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
    : ∃ E : (Sheaf.modulePullback B B' η).obj (sheafDifferentialPair φ₁).1 ⟶
        (sheafDifferentialPair φ₂).1,
      (Sheaf.ringedToposTotalLeftPullback B B' η).map
          (DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique φ₁).choose) ≫
        ringedToposSinglePullbackComparison η 0 (sheafDifferentialPair φ₁).1 ≫
        (DerivedCategory.singleFunctor _ 0).map E =
      ringedToposCotangentMap φ₁ φ₂ η a comm ≫
        DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique φ₂).choose ∧
      ∀ (V : C) (U : D) (p : (η.geometric.L.obj
          ((presheafToSheaf J (Type (u+1))).obj (yoneda.obj V))).obj.obj (op U))
          (y : B.obj.obj (op V)),
        (E.val.app (op U)).hom (modulePullbackPointValue η (sheafDifferentialPair φ₁).1 p
          ((sheafDifferentialPair φ₁).2.d y)) =
          (sheafDifferentialPair φ₂).2.d
            (cotangentPulledBackRingSections η.geometric η.structureMap p y) := by
  let Ω₂ := (sheafDifferentialPair φ₂).1
  let ηTypes := eqToIso (Sheaf.moduleDirectImage_comp_underlying η)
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
  refine ⟨_, ringedToposCotangentMap_augmentation_of_differential φ₁ φ₂ η a comm diffMap hdiffMap, ?_⟩
  intro V U p y
  rw [← evaluateDirectImageSection_homEquiv, Equiv.apply_symm_apply]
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
  change evaluateDirectImageSection (F := T₂.obj Ω₂) η.geometric p
    ((ηTypes.hom.app Ω₂).hom.app (op V)
      (((Sheaf.moduleDirectImage η).map (cotangentDegreeZeroAugmentationMap φ₂)).val.app (op V)
        ((k.app (op (SimplexCategory.mk 0))).val.app (op V)
          (cotangentSheafGenerator φ₁ 0 V (MvPolynomial.X y))))) = _
  rw [hη_app, evaluateDirectImageSection_map η.geometric
    (T₂.map (cotangentDegreeZeroAugmentationMap φ₂)) p]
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
