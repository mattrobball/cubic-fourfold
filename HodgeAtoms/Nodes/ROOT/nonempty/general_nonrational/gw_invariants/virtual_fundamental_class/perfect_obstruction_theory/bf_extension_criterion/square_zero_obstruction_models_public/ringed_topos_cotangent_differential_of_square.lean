module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.degree_zero_augmentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_stage_equiv.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.degree_zero_augmentation_steps.generators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image_adjunction_public.moduleDirectImage_comp_underlying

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

/-- The degree-zero part of the simplicial cotangent comparison of a square of ringed topoi
descends to a map of Kähler differentials, which carries `d b` to `d` of the pulled-back
section. No exactness of the module pullback is needed. -/
@[blueprint "ringed_topos_cotangent_differential_of_square"]
theorem exists_ringedToposCotangentDifferential :
    ∃ diffMap : (sheafDifferentialPair φ).1 ⟶
        (moduleDirectImage g).obj (sheafDifferentialPair φ').1,
      cotangentDegreeZeroAugmentationMap φ ≫ diffMap =
        (ringedToposCotangentSimplicialMap_exists φ φ' g a comm).choose.app
            (op (SimplexCategory.mk 0)) ≫
          (moduleDirectImage g).map (cotangentDegreeZeroAugmentationMap φ') ∧
      ∀ (V : C) (U : D)
        (p : (g.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
        (b : B.obj.obj (op V)),
        evaluateDirectImageSection (F := (SheafOfModules.toSheaf (ringCatSheaf B') ⋙
              sheafCompose K (forget AddCommGrpCat.{w})).obj (sheafDifferentialPair φ').1)
            g.geometric p (diffMap.val.app (op V) ((sheafDifferentialPair φ).2.d b)) =
          (sheafDifferentialPair φ').2.d
            (cotangentPulledBackRingSections g.geometric g.structureMap p b) := by
  let k := (ringedToposCotangentSimplicialMap_exists φ φ' g a comm).choose
  let hdeg0 : (cotangentSimplicialModuleOfSheafMap φ).obj (op (SimplexCategory.mk 0)) ⟶
      (moduleDirectImage g).obj (sheafDifferentialPair φ').1 :=
    k.app (op (SimplexCategory.mk 0)) ≫
      (moduleDirectImage g).map (cotangentDegreeZeroAugmentationMap φ')
  have hδ : (cotangentSimplicialModuleOfSheafMap φ).δ 0 ≫ hdeg0 =
      (cotangentSimplicialModuleOfSheafMap φ).δ 1 ≫ hdeg0 := by
    have hstep : ∀ i : Fin 2,
        (cotangentSimplicialModuleOfSheafMap φ).δ i ≫ hdeg0 =
          k.app (op (SimplexCategory.mk 1)) ≫
            (moduleDirectImage g).map
              ((cotangentSimplicialModuleOfSheafMap φ').δ i ≫
                cotangentDegreeZeroAugmentationMap φ') := fun i => by
      dsimp only [hdeg0, SimplicialObject.δ]
      rw [← Category.assoc, k.naturality (SimplexCategory.δ i).op, Category.assoc]
      dsimp only [Functor.comp_map]
      rw [← (moduleDirectImage g).map_comp]
    rw [hstep 0, hstep 1, cotangentDegreeZeroAugmentationMap_δ φ' 0,
      cotangentDegreeZeroAugmentationMap_δ φ' 1]
  obtain ⟨diffMap, hdiffMap⟩ := cotangentDegreeZeroAugmentationMap_desc φ hdeg0 hδ
  have hstep3 : ∀ (V : C) (U : D)
      (p : (g.geometric.L.obj
        ((presheafToSheaf J (Type w)).obj
          (yoneda.obj V))).obj.obj (op U))
      (b : B.obj.obj (op V)),
      evaluateDirectImageSection (F := (SheafOfModules.toSheaf (ringCatSheaf
          B') ⋙
          sheafCompose (K)
            (forget AddCommGrpCat.{w})).obj (sheafDifferentialPair φ').1) g.geometric p
        (((moduleDirectImage g).map (cotangentDegreeZeroAugmentationMap φ')).val.app (op V)
          ((k.app (op (SimplexCategory.mk 0))).val.app (op V)
            (cotangentSheafGenerator φ 0 V (MvPolynomial.X b)))) =
      (sheafDifferentialPair φ').2.d (cotangentPulledBackRingSections g.geometric g.structureMap p b) := by
    intro V U p b
    let T₂ := (SheafOfModules.toSheaf (ringCatSheaf
        B') ⋙
        sheafCompose (K)
          (forget AddCommGrpCat.{w}))
    let ηTypes := eqToIso (moduleDirectImage_comp_underlying g)
    have hηTypes_id : (ηTypes.hom.app (sheafDifferentialPair φ').1).hom.app (op V)
        (((moduleDirectImage g).map (cotangentDegreeZeroAugmentationMap φ')).val.app (op V)
          ((k.app (op (SimplexCategory.mk 0))).val.app (op V)
            (cotangentSheafGenerator φ 0 V (MvPolynomial.X b)))) =
        (((moduleDirectImage g).map (cotangentDegreeZeroAugmentationMap φ')).val.app (op V)
          ((k.app (op (SimplexCategory.mk 0))).val.app (op V)
            (cotangentSheafGenerator φ 0 V (MvPolynomial.X b)))) := rfl
    change evaluateDirectImageSection (F := T₂.obj (sheafDifferentialPair φ').1) g.geometric p
      ((ηTypes.hom.app (sheafDifferentialPair φ').1).hom.app (op V)
        (((moduleDirectImage g).map (cotangentDegreeZeroAugmentationMap φ')).val.app (op V)
          ((k.app (op (SimplexCategory.mk 0))).val.app (op V)
            (cotangentSheafGenerator φ 0 V (MvPolynomial.X b))))) = _
    have hnat_ηTypes := ηTypes.hom.naturality (cotangentDegreeZeroAugmentationMap φ')
    have hη_app := congrArg (fun f => f.hom.app (op V)
      ((k.app (op (SimplexCategory.mk 0))).val.app (op V)
        (cotangentSheafGenerator φ 0 V (MvPolynomial.X b)))) hnat_ηTypes
    change ((ηTypes.hom.app (sheafDifferentialPair φ').1).hom.app (op V)
        (((moduleDirectImage g).map (cotangentDegreeZeroAugmentationMap φ')).val.app (op V)
          ((k.app (op (SimplexCategory.mk 0))).val.app (op V)
            (cotangentSheafGenerator φ 0 V (MvPolynomial.X b)))) =
      ((g.geometric.R.map (T₂.map (cotangentDegreeZeroAugmentationMap φ'))).hom.app (op V)
        ((ηTypes.hom.app ((cotangentSimplicialModuleOfSheafMap φ').obj
            (op (SimplexCategory.mk 0)))).hom.app (op V)
          ((k.app (op (SimplexCategory.mk 0))).val.app (op V)
            (cotangentSheafGenerator φ 0 V (MvPolynomial.X b)))))) at hη_app
    rw [hη_app, evaluateDirectImageSection_map g.geometric
      (T₂.map (cotangentDegreeZeroAugmentationMap φ')) p]
    have hηTypes_id0 : (ηTypes.hom.app ((cotangentSimplicialModuleOfSheafMap φ').obj
          (op (SimplexCategory.mk 0)))).hom.app (op V)
        ((k.app (op (SimplexCategory.mk 0))).val.app (op V)
          (cotangentSheafGenerator φ 0 V (MvPolynomial.X b))) =
        ((k.app (op (SimplexCategory.mk 0))).val.app (op V)
          (cotangentSheafGenerator φ 0 V (MvPolynomial.X b))) := rfl
    rw [hηTypes_id0]
    have hk0 := (ringedToposCotangentSimplicialMap_exists φ φ' g a comm).choose_spec.1
      0 V U p (MvPolynomial.X b)
    refine (congrArg
      (ConcreteCategory.hom ((T₂.map (cotangentDegreeZeroAugmentationMap φ')).hom.app (op U)))
      hk0).trans ?_
    change (cotangentDegreeZeroAugmentationMap φ').val.app (op U)
        (cotangentSheafGenerator φ' 0 U
          ((PresheafPolynomial.stageEquiv φ'.hom (op U) 1).symm
            (TauCeti.PolynomialResolution.map
              (cotangentPulledBackRingSections g.geometric a p)
              (cotangentPulledBackRingSections g.geometric g.structureMap p) 1
              (PresheafPolynomial.stageEquiv φ.hom (op V) 1 (MvPolynomial.X b))))) =
      (sheafDifferentialPair φ').2.d
        (cotangentPulledBackRingSections g.geometric g.structureMap p b)
    rw [PresheafPolynomial.stageEquiv_one_X φ.hom (op V) b,
      TauCeti.PolynomialResolution.map_stage_succ, TauCeti.PolynomialResolution.map_stage_zero]
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.rename_X, MvPolynomial.map_X]
    have hsymm := (PresheafPolynomial.stageEquiv φ'.hom (op U) 1).symm_apply_eq.mpr
      (PresheafPolynomial.stageEquiv_one_X φ'.hom (op U)
        (cotangentPulledBackRingSections g.geometric g.structureMap p b)).symm
    rw [hsymm]
    exact (cotangentDegreeZeroAugmentationMap_generator φ' U _).trans
      (congrArg (fun z => (sheafDifferentialPair φ').2.d z)
        (presheafCotangentAugmentedStages_zero_hom_X _ _ _))
  have hy' : ∀ (V : C)
      (b : B.obj.obj (op V)),
      (sheafDifferentialPair φ).2.d b =
        (cotangentDegreeZeroAugmentationMap φ).val.app (op V)
          (cotangentSheafGenerator φ 0 V (MvPolynomial.X b))   := fun V b => by
    refine Eq.symm ((cotangentDegreeZeroAugmentationMap_generator φ V
      (MvPolynomial.X b)).trans ?_)
    exact congrArg (fun z => (sheafDifferentialPair φ).2.d z)
      (presheafCotangentAugmentedStages_zero_hom_X _ _ b)
  refine ⟨diffMap, hdiffMap, fun V U p b => ?_⟩
  rw [hy' V b]
  have hdiff_app : diffMap.val.app (op V)
        ((cotangentDegreeZeroAugmentationMap φ).val.app (op V)
          (cotangentSheafGenerator φ 0 V (MvPolynomial.X b))) =
      ((moduleDirectImage g).map (cotangentDegreeZeroAugmentationMap φ')).val.app (op V)
        ((k.app (op (SimplexCategory.mk 0))).val.app (op V)
          (cotangentSheafGenerator φ 0 V (MvPolynomial.X b))) :=
    congrArg (fun f => f.val.app (op V) (cotangentSheafGenerator φ 0 V (MvPolynomial.X b)))
      hdiffMap
  rw [hdiff_app]
  exact hstep3 V U p b

end HodgeAtoms.Stack
