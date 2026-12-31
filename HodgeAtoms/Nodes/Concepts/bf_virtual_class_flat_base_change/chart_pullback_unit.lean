module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_values
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_ring_map.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api

public section

open CategoryTheory CategoryTheory.Sheaf Opposite MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

variable {C D : Type (u+1)} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [HasSheafify J AddCommGrpCat.{u+1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
  [HasSheafify K AddCommGrpCat.{u+1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
  {R : Sheaf J CommRingCat.{u+1}} {S : Sheaf K CommRingCat.{u+1}}

set_option backward.isDefEq.respectTransparency false in
theorem modulePullback_eta_point (g : RingedToposMorphism R S)
    {V : C} {W : D}
    (p : (g.geometric.L.obj ((presheafToSheaf J (Type (u+1))).obj (yoneda.obj V))).obj.obj (op W))
    (x : R.obj.obj (op V)) :
    letI := modulePullbackMonoidal R S g
    ((Functor.OplaxMonoidal.η (modulePullback R S g)).val.app (op W)).hom
      (modulePullbackPointValue g (SheafOfModules.unit (ringCatSheaf R)) p x) =
      cotangentPulledBackRingSections g.geometric g.structureMap p x := by
  let := modulePullbackMonoidal R S g
  let a := Functor.OplaxMonoidal.η (modulePullback R S g)
  let M := SheafOfModules.unit.{u+1} (ringCatSheaf R)
  let N := SheafOfModules.unit.{u+1} (ringCatSheaf S)
  let e := (modulePullbackDirectImageAdjunction R S g).homEquiv M N
  have ha : e a = moduleDirectImageLaxMonoidalEpsilon g :=
    e.apply_symm_apply (moduleDirectImageLaxMonoidalEpsilon g)
  have hx : (modulePullbackMateOnTypes g M N a).hom.app (op V) x =
      (((RingedToposMorphism.ringedInverseDirectAdjunction g.geometric).homEquiv R S
        g.structureMap).hom.app (op V) x) := by
    refine (modulePullbackMateOnTypes_homEquiv_section g M N a V x).trans ?_
    change ((e a).val.app (op V)).hom x = _
    rw [ha]
    change ((moduleDirectImageRingMap g).hom.app (op V)).hom x = _
    rw [moduleDirectImageRingMap_def]
    rfl
  exact (modulePullbackPointValue_app g M N a p x).trans
    ((congrArg (evaluateDirectImageSection (F := (sheafCompose K (forget CommRingCat.{u+1})).obj S)
      g.geometric p) hx).trans (evaluateDirectImageSection_ring g.geometric g.structureMap p x))

set_option backward.isDefEq.respectTransparency false in
theorem modulePullback_toUnit_point (g : RingedToposMorphism R S)
    {M : SheafOfModules.{u+1} (ringCatSheaf R)} (a : M ⟶ SheafOfModules.unit (ringCatSheaf R))
    {V : C} {W : D}
    (p : (g.geometric.L.obj ((presheafToSheaf J (Type (u+1))).obj (yoneda.obj V))).obj.obj (op W))
    (x : M.val.obj (op V)) :
    letI := modulePullbackMonoidal R S g
    (((modulePullback R S g).map a ≫ Functor.OplaxMonoidal.η (modulePullback R S g)).val.app
      (op W)).hom (modulePullbackPointValue g M p x) =
      cotangentPulledBackRingSections g.geometric g.structureMap p (a.val.app (op V) x) := by
  let := modulePullbackMonoidal R S g
  exact (congrArg ((Functor.OplaxMonoidal.η (modulePullback R S g)).val.app (op W)).hom
    (modulePullbackPointValue_naturality g a p x)).trans (modulePullback_eta_point g p _)

end HodgeAtoms.Stack
