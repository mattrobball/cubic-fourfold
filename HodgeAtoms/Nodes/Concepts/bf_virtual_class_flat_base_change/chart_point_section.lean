module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.isChartModulePullbackMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_values
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.module_pullback_unit_underlying_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image_adjunction_public.moduleDirectImage_comp_underlying
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageTwoIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.module_square_underlying
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.evaluation_point
public import HodgeAtoms.Nodes.def.chern_operations_dm_stacks.whitney_formula.segre_whitney_etale_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.map_app

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

universe u

local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

set_option quotPrecheck false in
local notation "OpenAt" P:arg W:arg =>
  let Y := (schemeStack P).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
  (zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale).obj W

set_option backward.isDefEq.respectTransparency false in
/-- The canonical point evaluating the inverse of the étale-Zariski square on sections. -/
theorem exists_chartPullbackPoint {U P : Scheme.{u}} (i : U ⟶ P) (W : P.Opens) :
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let g := inducedEtaleRingedToposMorphism (schemeStackMap i) hP hU
    let V := (TopologicalSpace.Opens.map i.base).obj W
    let W₀ := OpenAt P W
    let V₀ := OpenAt U V
    let eP : P.Opens ≌ AsSmall.{u+1} P.Opens := AsSmall.equiv
    let W' := op (eP.functor.obj W)
    let I := etaleTopology (schemeStack P).toSchPseudofunctor
    let J := etaleTopology (schemeStack U).toSchPseudofunctor
    let sq := (schemeEtaleZariskiRingedSquare i).choose.toGeometricIso.beta
    ∃ p : (g.geometric.L.obj ((presheafToSheaf I (Type (u+1))).obj (yoneda.obj W₀))).obj.obj (op V₀),
      ∀ (F : Sheaf J (Type (u+1))) (x : (g.geometric.R.obj F).obj.obj (op W₀)),
        (sq.inv.app F).hom.app W' x = evaluateDirectImageSection g.geometric p x := by
  intro hP hU g V W₀ V₀ eP W' I J sq
  obtain ⟨p, hp⟩ := exists_evaluationPoint_of_natural g.geometric W₀ V₀
    (fun F x => (sq.inv.app F).hom.app W' x)
    (by
      intro F G f x
      exact congrArg (fun k => k.hom.app W' x) (sq.inv.naturality f))
  exact ⟨p, fun F x => hp F x⟩

set_option backward.isDefEq.respectTransparency false
/-- On the chart open, the étale-Zariski geometric direct image of a module map acts
as the map itself, with the type identifications made explicit. -/
theorem etaleZariski_directImage_map_app (P : Scheme.{u})
    {A B : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing P))} (c : A ⟶ B)
    (W : P.Opens)
    (m : ((etaleZariskiRingedToposMorphism P).geometric.R.obj
      ((SheafOfModules.toSheaf (ringCatSheaf (EtaleRing P)) ⋙
        sheafCompose (etaleTopology (schemeStack P).toSchPseudofunctor)
          (forget AddCommGrpCat.{u+1})).obj A)).obj.obj
        (op (AsSmall.equiv.functor.obj W))) :
    (((etaleZariskiRingedToposMorphism P).geometric.R.map
        ((SheafOfModules.toSheaf (ringCatSheaf (EtaleRing P)) ⋙
          sheafCompose (etaleTopology (schemeStack P).toSchPseudofunctor)
            (forget AddCommGrpCat.{u+1})).map c)).hom.app
          (op (AsSmall.equiv.functor.obj W))) m =
      cast (etaleZariskiDirectImage_obj_eq_top P B W).symm
        (c.val.app (op (OpenAt P W))
          (cast (etaleZariskiDirectImage_obj_eq_top P A W) m)) := by
  have h1 := (moduleDirectImage_map_app (etaleZariskiRingedToposMorphism P) c
    (op (AsSmall.equiv.functor.obj W)) m).symm
  have h2 := etaleZariskiDirectImage_map_app_cast_open P c W
    (cast (etaleZariskiDirectImage_obj_eq_top P A W) m)
  have hc : cast (etaleZariskiDirectImage_obj_eq_top P A W).symm
      (cast (etaleZariskiDirectImage_obj_eq_top P A W) m) = m := by
    simp
  rw [hc] at h2
  exact h1.trans h2

set_option backward.isDefEq.respectTransparency false in
/-- The transported mate on sections equals the underlying mate after the needed
type identification on the étale-Zariski chart open. -/
theorem chartPullbackPoint_section_mate (P : Scheme.{u}) {U : Scheme.{u}}
    (A : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing P)))
    (B : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U)))
    (g : RingedToposMorphism (EtaleRing P) (EtaleRing U))
    (c : (Sheaf.modulePullback _ _ g).obj A ⟶ B)
    (W : P.Opens) (m : A.val.obj (op (OpenAt P W))) :
    (((etaleZariskiRingedToposMorphism P).geometric.R.map
        ((eqToIso (Sheaf.moduleDirectImage_comp_underlying g)).hom.app B)).hom.app
          (op (AsSmall.equiv.functor.obj W)))
        ((((etaleZariskiRingedToposMorphism P).geometric.R.map
          ((SheafOfModules.toSheaf (ringCatSheaf (EtaleRing P)) ⋙
            sheafCompose (etaleTopology (schemeStack P).toSchPseudofunctor)
              (forget AddCommGrpCat.{u+1})).map
            ((modulePullbackDirectImageAdjunction _ _ g).homEquiv A B c))).hom.app
              (op (AsSmall.equiv.functor.obj W)))
          (cast (etaleZariskiDirectImage_obj_eq_top P A W).symm m)) =
      (modulePullbackMateOnTypes g A B c).hom.app (op (OpenAt P W)) m := by
  have hD : (eqToIso (Sheaf.moduleDirectImage_comp_underlying g)).hom.app B = 𝟙 _ := by
    ext Vv x
    rfl
  have hmid : ∀ X : ((etaleZariskiRingedToposMorphism P).geometric.R.obj
      ((SheafOfModules.toSheaf (ringCatSheaf (EtaleRing P)) ⋙
        sheafCompose (etaleTopology (schemeStack P).toSchPseudofunctor)
          (forget AddCommGrpCat.{u+1})).obj ((moduleDirectImage g).obj B))).obj.obj
        (op (AsSmall.equiv.functor.obj W)),
      (((etaleZariskiRingedToposMorphism P).geometric.R.map
        ((eqToIso (Sheaf.moduleDirectImage_comp_underlying g)).hom.app B)).hom.app
          (op (AsSmall.equiv.functor.obj W))) X = X := by
    intro X
    rw [hD]
    exact (congrArg (fun k => k.hom.app (op (AsSmall.equiv.functor.obj W)) X)
      ((etaleZariskiRingedToposMorphism P).geometric.R.map_id _)).trans rfl
  have hinner := hmid ((((etaleZariskiRingedToposMorphism P).geometric.R.map
      ((SheafOfModules.toSheaf (ringCatSheaf (EtaleRing P)) ⋙
        sheafCompose (etaleTopology (schemeStack P).toSchPseudofunctor)
          (forget AddCommGrpCat.{u+1})).map
        ((modulePullbackDirectImageAdjunction _ _ g).homEquiv A B c))).hom.app
          (op (AsSmall.equiv.functor.obj W)))
      (cast (etaleZariskiDirectImage_obj_eq_top P A W).symm m))
  have hcast : cast (etaleZariskiDirectImage_obj_eq_top P A W)
      (cast (etaleZariskiDirectImage_obj_eq_top P A W).symm m) = m := by simp
  have hs1 := etaleZariski_directImage_map_app P
    ((modulePullbackDirectImageAdjunction _ _ g).homEquiv A B c) W
    (cast (etaleZariskiDirectImage_obj_eq_top P A W).symm m)
  rw [hcast] at hs1
  have hm1 := modulePullbackMateOnTypes_homEquiv_section g A B c (OpenAt P W) m
  rw [hinner, hs1]
  have h1 := congrArg (fun z =>
    cast (etaleZariskiDirectImage_obj_eq_top P ((moduleDirectImage g).obj B) W).symm z) hm1.symm
  have h2 : cast (etaleZariskiDirectImage_obj_eq_top P ((moduleDirectImage g).obj B) W).symm
      ((modulePullbackMateOnTypes g A B c).hom.app (op (OpenAt P W)) m) =
      (modulePullbackMateOnTypes g A B c).hom.app (op (OpenAt P W)) m := rfl
  exact h1.trans h2

set_option backward.isDefEq.respectTransparency false
/-- The direct image functor on Zariski sites evaluates at a small open by evaluation
at its preimage. -/
theorem zariskiLifted_R_map_app {U P : Scheme.{u}} (i : U ⟶ P)
    {F G : Sheaf ((AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology U)))
      (Type (u+1))}
    (f : F ⟶ G) (W : P.Opens)
    (s : ((zariskiLiftedRingedToposMorphism.{u,u+1} i).geometric.R.obj F).obj.obj
        (op (AsSmall.equiv.functor.obj W))) :
    ((zariskiLiftedRingedToposMorphism.{u,u+1} i).geometric.R.map f).hom.app
        (op (AsSmall.equiv.functor.obj W)) s =
      f.hom.app (op (AsSmall.equiv.functor.obj
        ((TopologicalSpace.Opens.map i.base).obj W))) s := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The chart module pullback condition is the pointwise formula at the canonical
point of the étale-Zariski square. -/
theorem chartPullbackPoint_section {U P : Scheme.{u}} (i : U ⟶ P)
    (A : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing P)))
    (B : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U))) :
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let g := inducedEtaleRingedToposMorphism (schemeStackMap i) hP hU
    let sq := (schemeEtaleZariskiRingedSquare i).choose.toGeometricIso.beta
    ∀ c : (Sheaf.modulePullback _ _ g).obj A ⟶ B,
    ∀ (W : P.Opens),
      ∀ p : (g.geometric.L.obj ((presheafToSheaf
        (etaleTopology (schemeStack P).toSchPseudofunctor) (Type (u+1))).obj
        (yoneda.obj (OpenAt P W)))).obj.obj
          (op (OpenAt U ((TopologicalSpace.Opens.map i.base).obj W))),
      (∀ (F : Sheaf (etaleTopology (schemeStack U).toSchPseudofunctor) (Type (u+1)))
        (x : (g.geometric.R.obj F).obj.obj (op (OpenAt P W))),
        (sq.inv.app F).hom.app (op (AsSmall.equiv.functor.obj W)) x =
          evaluateDirectImageSection g.geometric p x) →
      ∀ m : A.val.obj (op (OpenAt P W)),
      ((eqToIso (Sheaf.moduleDirectImage_comp_underlying
          (etaleZariskiRingedToposMorphism U))).inv.app B).hom.app
          (op (AsSmall.equiv.functor.obj ((TopologicalSpace.Opens.map i.base).obj W)))
        ((sq.inv.app ((SheafOfModules.toSheaf (ringCatSheaf (EtaleRing U)) ⋙
          sheafCompose (etaleTopology (schemeStack U).toSchPseudofunctor)
            (forget AddCommGrpCat.{u+1})).obj B)).hom.app
          (op (AsSmall.equiv.functor.obj W))
          (((etaleZariskiRingedToposMorphism P).geometric.R.map
            ((eqToIso (Sheaf.moduleDirectImage_comp_underlying g)).hom.app B)).hom.app
            (op (AsSmall.equiv.functor.obj W))
            (((etaleZariskiRingedToposMorphism P).geometric.R.map
              ((SheafOfModules.toSheaf (ringCatSheaf (EtaleRing P)) ⋙
                sheafCompose (etaleTopology (schemeStack P).toSchPseudofunctor)
                  (forget AddCommGrpCat.{u+1})).map
                ((modulePullbackDirectImageAdjunction _ _ g).homEquiv A B c))).hom.app
              (op (AsSmall.equiv.functor.obj W))
              (cast (etaleZariskiDirectImage_obj_eq_top P A W).symm m)))) =
        ((eqToIso (Sheaf.moduleDirectImage_comp_underlying
          (etaleZariskiRingedToposMorphism U))).inv.app B).hom.app
          (op (AsSmall.equiv.functor.obj ((TopologicalSpace.Opens.map i.base).obj W)))
          ((c.val.app (op (OpenAt U ((TopologicalSpace.Opens.map i.base).obj W)))).hom
            (modulePullbackPointValue g A p m)) := by
  intro hP hU g sq c W p hp m
  have hm := chartPullbackPoint_section_mate P A B g c W m
  have hv := congrArg (fun z =>
    (sq.inv.app ((SheafOfModules.toSheaf (ringCatSheaf (EtaleRing U)) ⋙
      sheafCompose (etaleTopology (schemeStack U).toSchPseudofunctor)
        (forget AddCommGrpCat.{u+1})).obj B)).hom.app
        (op (AsSmall.equiv.functor.obj W)) z) hm
  have ev := (hp ((SheafOfModules.toSheaf (ringCatSheaf (EtaleRing U)) ⋙
      sheafCompose (etaleTopology (schemeStack U).toSchPseudofunctor)
        (forget AddCommGrpCat.{u+1})).obj B)
      ((modulePullbackMateOnTypes g A B c).hom.app (op (OpenAt P W)) m)).trans
    (modulePullbackPointValue_app g A B c p m).symm
  have hv' := congrArg (fun z => ((eqToIso (Sheaf.moduleDirectImage_comp_underlying
      (etaleZariskiRingedToposMorphism U))).inv.app B).hom.app
      (op (AsSmall.equiv.functor.obj ((TopologicalSpace.Opens.map i.base).obj W))) z) hv
  have ev' := congrArg (fun z => ((eqToIso (Sheaf.moduleDirectImage_comp_underlying
      (etaleZariskiRingedToposMorphism U))).inv.app B).hom.app
      (op (AsSmall.equiv.functor.obj ((TopologicalSpace.Opens.map i.base).obj W))) z) ev
  exact hv'.trans ev'

end HodgeAtoms.Stack
