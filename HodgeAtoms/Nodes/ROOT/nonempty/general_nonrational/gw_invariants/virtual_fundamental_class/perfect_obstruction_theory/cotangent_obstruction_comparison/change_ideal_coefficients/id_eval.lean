module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_ext

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageIdIso.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

/-- For the identity ringed topos morphism, evaluating a section of a sheaf of sets at the point supplied by the chart identity returns the same section. -/
theorem evaluateDirectImageSection_id_self {C : Type (u+1)} [SmallCategory C]
    {J : GrothendieckTopology C} (R : Sheaf J CommRingCat.{u+1})
    (F : Sheaf J (Type (u+1))) (V : C) (x : F.obj.obj (op V)) :
    evaluateDirectImageSection (F := F) (RingedToposMorphism.id R).geometric
      (((sheafificationAdjunction J (Type (u+1))).unit.app (yoneda.obj V)).app (op V) (𝟙 V)) x = x := by
  let a := sheafificationAdjunction J (Type (u+1))
  let y : yoneda.obj V ⟶ F.obj := yonedaEquiv.symm x
  have h := (a.homEquiv (yoneda.obj V) F).apply_symm_apply y
  rw [Adjunction.homEquiv_unit] at h
  exact (congrArg (fun k : yoneda.obj V ⟶ F.obj => k.app (op V) (𝟙 V)) h).trans
    (yonedaEquiv.apply_symm_apply x)

end HodgeAtoms.Stack
