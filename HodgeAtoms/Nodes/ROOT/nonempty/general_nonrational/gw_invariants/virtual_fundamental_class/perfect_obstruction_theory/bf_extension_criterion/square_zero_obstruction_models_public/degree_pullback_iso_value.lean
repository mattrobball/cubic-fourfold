module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialDegreeRingedRestriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.restriction_pullback_point_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointPaste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.module_pullback_point_value_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.cotangent_etale_augmentation_square_chart_compat.simplicialDegreeCell_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialDegreeRingedRestriction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.degreeInclusionCocontinuousAux

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open SimplicialSpaceEtaleSite
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "Level" X:arg => StackInGroupoids.toSchPseudofunctor (ofAlgSpace X)
local notation "Chart" X:arg => AlgebraicSpaceEtaleObject (Level X)
local notation "Ring" X:arg => structureSheafCommRing (Level X)
local notation "Incl" D:arg n:arg => SimplicialSpaceEtaleSite.degreeInclusion D n
local notation "SpaceMap" f:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom f : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)
local notation "EtMap" src:arg tgt:arg f:arg =>
  inducedEtaleRingedToposMorphism (X := ofAlgSpace tgt) (X' := ofAlgSpace src) (SpaceMap f)
    (algebraicSpace_isDeligneMumford tgt) (algebraicSpace_isDeligneMumford src)
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

set_option backward.isDefEq.respectTransparency false in
/-- The degree restriction ringed morphism is restriction along the degree inclusion, with an
identification which does not move values. -/
private theorem exists_restrictionUnderlyingIso
    (D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}) (j : SemiSimplexCategoryᵒᵖ)
    [(Incl D j).IsContinuous (etaleTopology (Level (D.obj j))) (topology D)] :
    ∃ θ : (simplicialDegreeRingedRestriction D j).geometric.L ≅
        (Incl D j).sheafPushforwardContinuous (Type (u + 1))
          (etaleTopology (Level (D.obj j))) (topology D),
      θ.hom.app ((sheafCompose (topology D) (forget CommRingCat.{u + 1})).obj
          (SimplicialSpaceEtaleSite.structureSheaf D)) =
        (sheafCompose (etaleTopology (Level (D.obj j))) (forget CommRingCat.{u + 1})).map
          ((simplicialDegreeRingedRestriction D j).structureMap ≫
            (⟨(simplicialDegreeStructureSheafIso (X := D) j).hom⟩ :
              Ring (D.obj j) ⟶
                ((Incl D j).sheafPushforwardContinuous CommRingCat.{u + 1}
                  (etaleTopology (Level (D.obj j))) (topology D)).obj
                  (SimplicialSpaceEtaleSite.structureSheaf D))) ∧
      ∀ (G : Sheaf (topology D) (Type (u + 1))) (W : Chart (D.obj j))
        (y : ((simplicialDegreeRingedRestriction D j).geometric.L.obj G).obj.obj (op W)),
        HEq ((θ.hom.app G).hom.app (op W) y) y := by
  have : (Incl D j).IsCocontinuous (etaleTopology (Level (D.obj j))) (topology D) :=
    simplicial_degreeInclusion_isCocontinuous_aux D j
  obtain ⟨p, hp⟩ : ∃ p, p = simplicialDegreeRingedRestriction D j := ⟨_, rfl⟩
  rw [← hp]
  rw [simplicialDegreeRingedRestriction_eq] at hp
  subst hp
  refine ⟨Iso.refl _, ?_, fun _ _ _ => HEq.rfl⟩
  let F := Incl D j
  let J := topology D
  let K := etaleTopology (Level (D.obj j))
  let B := SimplicialSpaceEtaleSite.structureSheaf D
  let Bn := Ring (D.obj j)
  let geo : GeometricMorphism J K :=
    { L := F.sheafPushforwardContinuous (Type (u + 1)) K J
      R := F.sheafPushforwardCocontinuous (Type (u + 1)) K J
      adj := F.sheafAdjunctionCocontinuous (Type (u + 1)) K J
      preservesFiniteLimits := inferInstance }
  let β : Bn ≅ (F.sheafPushforwardContinuous CommRingCat.{u + 1} K J).obj B :=
    ObjectProperty.isoMk _ (simplicialDegreeStructureSheafIso (X := D) j)
  let α := ringedInverseImageIsoOfIso geo F B (Iso.refl _)
  have hα : (sheafCompose K (forget CommRingCat.{u + 1})).map α.hom = 𝟙 _ := by
    apply Sheaf.hom_ext
    ext U s
    exact ringedInverseImageIsoOfIso_hom_app geo F B (Iso.refl _) U s
  change 𝟙 _ = (sheafCompose K (forget CommRingCat.{u + 1})).map
    ((α ≪≫ β.symm).hom ≫ β.hom)
  rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, β.inv_hom_id,
    Category.comp_id, hα]

set_option backward.isDefEq.respectTransparency false in
/-- The degreewise comparison of module pullback with degree restriction, with its value on
the point of a section pair: it is the unit point of an explicit arrow of the total site. -/
theorem exists_degreePullbackIso_pointValue
    {U U' : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (p : U' ⟶ U)
    (j : SemiSimplexCategoryᵒᵖ) :
    ∃ θ : (degreeModuleRestriction U j ⋙
          modulePullback (Ring (U.obj j)) (Ring (U'.obj j))
            (EtMap (U'.obj j) (U.obj j) (p.app j))) ≅
        (modulePullback (SimplicialSpaceEtaleSite.structureSheaf U)
          (SimplicialSpaceEtaleSite.structureSheaf U') (Ringed p) ⋙
          degreeModuleRestriction U' j),
      ∀ (V : Chart (U.obj j)) (W : Chart (U'.obj j))
        (s : (sectionPairPresheaf (X := ofAlgSpace (U.obj j)) (X' := ofAlgSpace (U'.obj j))
          (SpaceMap (p.app j)) V (algebraicSpace_isDeligneMumford (U.obj j))
          (algebraicSpace_isDeligneMumford (U'.obj j))).obj (op W)),
        ∃ h : (Incl U' j).obj W ⟶ (pullbackFunctor p).obj ((Incl U j).obj V),
          h.hom.right = 𝟙 j ∧
          HEq (h.hom.left.hom ≫ CategoryTheory.Limits.pullback.snd (p.app j).hom
            ((Incl U j).obj V).obj.hom.hom) s.1.hom ∧
          ∀ (M : SheafOfModules.{u + 1}
              (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf U)))
            (m : M.val.obj (op ((Incl U j).obj V))),
            ((θ.hom.app M).val.app (op W)).hom
                (modulePullbackPointValue (inducedEtaleRingedToposMorphism
                    (X := ofAlgSpace (U.obj j)) (X' := ofAlgSpace (U'.obj j))
                    (SpaceMap (p.app j)) (algebraicSpace_isDeligneMumford (U.obj j))
                    (algebraicSpace_isDeligneMumford (U'.obj j)))
                  ((degreeModuleRestriction U j).obj M)
                  ((sectionPairsToEtaleInverseImage (X := ofAlgSpace (U.obj j))
                    (X' := ofAlgSpace (U'.obj j))
                    (algebraicSpace_isDeligneMumford (U.obj j))
                    (algebraicSpace_isDeligneMumford (U'.obj j)) (SpaceMap (p.app j))
                    V).hom.app (op W) s)
                  ((((eqToIso (degreeModuleRestriction_eq U j)).app M).inv.val.app
                    (op V)).hom m)) =
              (((eqToIso (degreeModuleRestriction_eq U' j)).app
                  ((modulePullback (SimplicialSpaceEtaleSite.structureSheaf U)
                    (SimplicialSpaceEtaleSite.structureSheaf U') (Ringed p)).obj M)).inv.val.app
                  (op W)).hom
                (modulePullbackPointValue (Ringed p) M
                  (((Ringed p).geometric.L.obj ((presheafToSheaf (topology U)
                      (Type (u + 1))).obj (yoneda.obj ((Incl U j).obj V)))).obj.map h.op
                    (((Ringed p).geometric.adj.unit.app ((presheafToSheaf (topology U)
                      (Type (u + 1))).obj (yoneda.obj ((Incl U j).obj V)))).hom.app
                        (op ((Incl U j).obj V))
                      (((sheafificationAdjunction (topology U) (Type (u + 1))).unit.app
                        (yoneda.obj ((Incl U j).obj V))).app
                          (op ((Incl U j).obj V)) (𝟙 _))))
                  m) := by
  have : (Incl U j).IsContinuous (etaleTopology (Level (U.obj j))) (topology U) :=
    ⟨fun H => (isSheaf_iff_isSheaf_of_type _ _).1 (degreeInclusion_isSheaf U j H)⟩
  have : (Incl U' j).IsContinuous (etaleTopology (Level (U'.obj j))) (topology U') :=
    ⟨fun H => (isSheaf_iff_isSheaf_of_type _ _).1 (degreeInclusion_isSheaf U' j H)⟩
  obtain ⟨Θ, e, he, hΘ⟩ := exists_restrictionPullbackIso U j
  obtain ⟨Θ', e', he', hΘ'⟩ := exists_restrictionPullbackIso U' j
  obtain ⟨θU, hθU, vU⟩ := exists_restrictionUnderlyingIso U j
  obtain ⟨θU', hθU', vU'⟩ := exists_restrictionUnderlyingIso U' j
  obtain ⟨δ, hδ⟩ := exists_simplicialDegreeCell_value p j
    (simplicialDegreeRingedRestriction U' j) (simplicialDegreeRingedRestriction U j)
    θU' θU hθU' hθU
  let δ' : RingedToposMorphism.Iso
      ((Ringed p).comp (simplicialDegreeRingedRestriction U' j))
      ((simplicialDegreeRingedRestriction U j).comp
        (EtMap (U'.obj j) (U.obj j) (p.app j))) := δ
  refine ⟨Functor.isoWhiskerRight Θ.symm (modulePullback (Ring (U.obj j)) (Ring (U'.obj j))
        (EtMap (U'.obj j) (U.obj j) (p.app j))) ≪≫
      (modulePullbackCompIso (simplicialDegreeRingedRestriction U j)
        (EtMap (U'.obj j) (U.obj j) (p.app j))).symm ≪≫
      (modulePullbackTwoIso.{u + 1} δ').symm ≪≫
      modulePullbackCompIso (Ringed p) (simplicialDegreeRingedRestriction U' j) ≪≫
      Functor.isoWhiskerLeft (modulePullback (SimplicialSpaceEtaleSite.structureSheaf U)
        (SimplicialSpaceEtaleSite.structureSheaf U') (Ringed p)) Θ', ?_⟩
  intro V W s
  obtain ⟨h, hr, hs, hval⟩ := hδ V W s
  refine ⟨h, hr, hs, fun M m => ?_⟩
  let G := (presheafToSheaf (topology U) (Type (u + 1))).obj (yoneda.obj ((Incl U j).obj V))
  let u₀ := ((sheafificationAdjunction (topology U) (Type (u + 1))).unit.app
    (yoneda.obj ((Incl U j).obj V))).app (op ((Incl U j).obj V)) (𝟙 _)
  -- the point of the restriction morphism over `V` is the unit point
  have hu : (θU.hom.app G).hom.app (op V) (e V) = u₀ := by
    apply eq_of_heq
    refine (vU G V (e V)).trans ?_
    have h1 := he G V u₀
    have h2 : ((sheafificationAdjunction (topology U) (Type (u + 1))).homEquiv _ _).symm
        (yonedaEquiv.symm u₀) = 𝟙 G := by
      rw [Equiv.symm_apply_eq]
      apply yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, Adjunction.homEquiv_id]
      rfl
    rw [h2, CategoryTheory.Functor.map_id] at h1
    exact h1
  have hpnt := hval (e V) hu
  have hs0 : ((Θ.inv.app M).val.app (op V)).hom
      ((((eqToIso (degreeModuleRestriction_eq U j)).app M).inv.val.app (op V)).hom m) =
      modulePullbackPointValue (simplicialDegreeRingedRestriction U j) M (e V) m := by
    have h1 := hΘ M V m
    have h2 := congrArg ((Θ.inv.app M).val.app (op V)).hom h1
    refine h2.symm.trans ?_
    exact congrArg (fun k => (k.val.app (op V)).hom
      (modulePullbackPointValue (simplicialDegreeRingedRestriction U j) M (e V) m))
      (Θ.hom_inv_id_app M)
  refine modulePullbackDegreeIso_hom_pointValue
    (simplicialDegreeRingedRestriction U j) (simplicialDegreeRingedRestriction U' j)
    (Ringed p) (EtMap (U'.obj j) (U.obj j) (p.app j)) δ'
    (degreeModuleRestriction U j) (degreeModuleRestriction U' j) Θ Θ' e e'
    (fun N V0 t => (((eqToIso (degreeModuleRestriction_eq U j)).app N).hom.val.app (op V0)).hom t)
    (fun N W0 t => (((eqToIso (degreeModuleRestriction_eq U' j)).app N).inv.val.app (op W0)).hom t)
    ?_ (fun N W0 y => hΘ' N W0 y) M V W
    ((sectionPairsToEtaleInverseImage (X := ofAlgSpace (U.obj j))
      (X' := ofAlgSpace (U'.obj j)) (algebraicSpace_isDeligneMumford (U.obj j))
      (algebraicSpace_isDeligneMumford (U'.obj j)) (SpaceMap (p.app j)) V).hom.app (op W) s)
    (((Ringed p).geometric.L.obj G).obj.map h.op
      (((Ringed p).geometric.adj.unit.app G).hom.app (op ((Incl U j).obj V)) u₀))
    ((((eqToIso (degreeModuleRestriction_eq U j)).app M).inv.val.app (op V)).hom m)
    ?_ |>.trans ?_
  · intro N V0 s0
    have h1 := hΘ N V0 ((((eqToIso (degreeModuleRestriction_eq U j)).app N).hom.val.app
      (op V0)).hom s0)
    have h2 : (((eqToIso (degreeModuleRestriction_eq U j)).app N).inv.val.app (op V0)).hom
        ((((eqToIso (degreeModuleRestriction_eq U j)).app N).hom.val.app (op V0)).hom s0) = s0 :=
      congrArg (fun k => (k.val.app (op V0)).hom s0)
        (((eqToIso (degreeModuleRestriction_eq U j)).app N).hom_inv_id)
    have h3 := congrArg ((Θ.inv.app N).val.app (op V0)).hom (h1.trans h2)
    refine h3.symm.trans ?_
    exact congrArg (fun k => (k.val.app (op V0)).hom
      (modulePullbackPointValue (simplicialDegreeRingedRestriction U j) N (e V0)
        ((((eqToIso (degreeModuleRestriction_eq U j)).app N).hom.val.app (op V0)).hom s0)))
      (Θ.hom_inv_id_app N)
  · have hinj : Function.Injective ((θU'.hom.app ((Ringed p).geometric.L.obj G)).hom.app (op W)) := by
      intro a b hab
      have hc : ∀ z, (θU'.inv.app ((Ringed p).geometric.L.obj G)).hom.app (op W)
          ((θU'.hom.app ((Ringed p).geometric.L.obj G)).hom.app (op W) z) = z := fun z =>
        congrArg (fun k => k.hom.app (op W) z)
          (θU'.hom_inv_id_app ((Ringed p).geometric.L.obj G))
      rw [← hc a, ← hc b, hab]
    apply hinj
    refine hpnt.trans ?_
    symm
    apply eq_of_heq
    exact (vU' _ W _).trans (he' _ W _)
  · exact congrArg (fun t => (((eqToIso (degreeModuleRestriction_eq U' j)).app
        ((modulePullback (SimplicialSpaceEtaleSite.structureSheaf U)
          (SimplicialSpaceEtaleSite.structureSheaf U') (Ringed p)).obj M)).inv.val.app
        (op W)).hom (modulePullbackPointValue (Ringed p) M _ t))
      (congrArg (fun k => (k.val.app (op V)).hom m)
        (((eqToIso (degreeModuleRestriction_eq U j)).app M).inv_hom_id))

end HodgeAtoms.Stack
