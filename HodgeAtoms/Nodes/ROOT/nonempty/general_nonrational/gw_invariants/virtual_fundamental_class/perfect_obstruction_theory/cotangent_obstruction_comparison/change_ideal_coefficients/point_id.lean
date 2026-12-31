module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_ext

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageIdIso.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.id_mate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.id_eval

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

/-- Inverse identity comparison evaluates a module pullback at the point
represented by the identity of the chart. -/
theorem modulePullbackIdIso_inv_point {C : Type (u+1)} [SmallCategory C]
    {J : GrothendieckTopology C} [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasSheafify J AddCommGrpCat.{u+1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    (R : Sheaf J CommRingCat.{u+1}) (M : SheafOfModules.{u+1} (ringCatSheaf R))
    (V : C) (x : M.val.obj (op V)) :
    (((modulePullbackIdIso R).inv.app M).val.app (op V)).hom x =
      modulePullbackPointValue (RingedToposMorphism.id R) M
        (((sheafificationAdjunction J (Type (u+1))).unit.app (yoneda.obj V)).app (op V) (𝟙 V)) x := by
  have hmate := modulePullbackIdIso_mate_apply R M V x
  have hev := evaluateDirectImageSection_id_self R
    ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
      sheafCompose J (forget AddCommGrpCat.{u+1})).obj M) V x
  have ht := evaluateDirectImageSection_homEquiv (RingedToposMorphism.id R) M M
    ((modulePullbackIdIso R).hom.app M) (V := V) (U := V)
    (((sheafificationAdjunction J (Type (u+1))).unit.app (yoneda.obj V)).app (op V) (𝟙 V)) x
  have hr := congrArg
    (evaluateDirectImageSection
      (F := (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
        sheafCompose J (forget AddCommGrpCat.{u+1})).obj M)
      (RingedToposMorphism.id R).geometric
      (((sheafificationAdjunction J (Type (u+1))).unit.app (yoneda.obj V)).app (op V) (𝟙 V)))
    hmate
  have hval : x = (((modulePullbackIdIso R).hom.app M).val.app (op V)).hom
      (modulePullbackPointValue (RingedToposMorphism.id R) M
        (((sheafificationAdjunction J (Type (u+1))).unit.app (yoneda.obj V)).app (op V) (𝟙 V)) x) :=
    hev.symm.trans (hr.symm.trans ht)
  have h1 : (((modulePullbackIdIso R).inv.app M).val.app (op V)).hom x =
      (((modulePullbackIdIso R).inv.app M).val.app (op V)).hom
        ((((modulePullbackIdIso R).hom.app M).val.app (op V)).hom
          (modulePullbackPointValue (RingedToposMorphism.id R) M
            (((sheafificationAdjunction J (Type (u+1))).unit.app (yoneda.obj V)).app (op V) (𝟙 V)) x)) :=
    congrArg (fun y : M.val.obj (op V) =>
      (((modulePullbackIdIso R).inv.app M).val.app (op V)).hom y) hval
  have hinv : ((modulePullbackIdIso R).hom.app M) ≫ ((modulePullbackIdIso R).inv.app M) =
      𝟙 ((modulePullback R R (RingedToposMorphism.id R)).obj M) :=
    (modulePullbackIdIso R).hom_inv_id_app M
  have hstep1 : (((((modulePullbackIdIso R).hom.app M) ≫
        ((modulePullbackIdIso R).inv.app M)).val.app (op V)).hom
      (modulePullbackPointValue (RingedToposMorphism.id R) M
        (((sheafificationAdjunction J (Type (u+1))).unit.app (yoneda.obj V)).app (op V) (𝟙 V)) x)) =
      ((((modulePullbackIdIso R).inv.app M).val.app (op V)).hom
        ((((modulePullbackIdIso R).hom.app M).val.app (op V)).hom
          (modulePullbackPointValue (RingedToposMorphism.id R) M
            (((sheafificationAdjunction J (Type (u+1))).unit.app (yoneda.obj V)).app (op V) (𝟙 V)) x))) := by
    rfl
  refine h1.trans ?_
  rw [← hstep1, hinv, SheafOfModules.id_val, PresheafOfModules.id_app, ModuleCat.hom_id]
  rfl

end HodgeAtoms.Stack
