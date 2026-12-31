module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_ext

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageIdIso.api

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

/-- On sections the adjoint of the module pullback identity comparison acts by the identity. -/
theorem modulePullbackIdIso_mate_apply {C : Type (u+1)} [SmallCategory C]
    {J : GrothendieckTopology C} [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasSheafify J AddCommGrpCat.{u+1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    (R : Sheaf J CommRingCat.{u+1}) (M : SheafOfModules.{u+1} (ringCatSheaf R))
    (V : C) (x : M.val.obj (op V)) :
    (((modulePullbackDirectImageAdjunction R R (RingedToposMorphism.id R)).homEquiv M M
      ((modulePullbackIdIso R).hom.app M)).val.app (op V)).hom x = x := by
  let adj := modulePullbackDirectImageAdjunction R R (RingedToposMorphism.id R)
  let f := adj.homEquiv M M ((modulePullbackIdIso R).hom.app M)
  have he : f ≫ (moduleDirectImageIdIso R).hom.app M = 𝟙 M := by
    rw [show f = _ from adj.homEquiv_unit M M ((modulePullbackIdIso R).hom.app M), Category.assoc]
    exact modulePullbackIdIso_unit_pub R M
  have hx := congrArg (fun k : M ⟶ M => (k.val.app (op V)).hom x) he
  exact (moduleDirectImageIdIso_hom_app_apply R M (op V) ((f.val.app (op V)).hom x)).symm.trans hx

end HodgeAtoms.Stack
