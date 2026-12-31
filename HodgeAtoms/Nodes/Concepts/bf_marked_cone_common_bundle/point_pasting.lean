module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_ext
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.chart_section.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_values
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_values
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.module_pullback_point_value_iso
public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

variable {C D C' D' : Type (u+1)}
  [SmallCategory C] [SmallCategory D] [SmallCategory C'] [SmallCategory D']
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [HasSheafify K AddCommGrpCat.{u+1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
  [J'.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [HasSheafify J' AddCommGrpCat.{u+1}] [J'.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
  [K'.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [HasSheafify K' AddCommGrpCat.{u+1}] [K'.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
  {R : Sheaf J CommRingCat.{u+1}} {S : Sheaf K CommRingCat.{u+1}}
  {R' : Sheaf J' CommRingCat.{u+1}} {S' : Sheaf K' CommRingCat.{u+1}}
  (f : RingedToposMorphism R S) (f' : RingedToposMorphism R' S')
  (h : RingedToposMorphism R R') (g : RingedToposMorphism S S')
  (e : RingedToposMorphism.Iso (f.comp g) (h.comp f'))
open Opposite

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation on a represented chart is the counit on the corresponding
point, also after restricting to a further test. -/
theorem markedCounitPoint (B : C) (W : D) {W' : D} (k : W' ⟶ W)
    (r : f.geometric.L.obj ((presheafToSheaf J (Type (u+1))).obj (yoneda.obj B)) ≅
      (presheafToSheaf K (Type (u+1))).obj (yoneda.obj W))
    (M : SheafOfModules.{u+1} (ringCatSheaf S))
    (x : ((moduleDirectImage f).obj M).val.obj (op B)) :
    let Y := (presheafToSheaf J (Type (u+1))).obj (yoneda.obj B)
    let p := (f.geometric.L.obj Y).obj.map k.op
      (r.inv.hom.app (op W) ((toSheafify K (yoneda.obj W)).app (op W) (𝟙 W)))
    ((modulePullbackDirectImageAdjunction R S f).counit.app M).val.app (op W')
      (modulePullbackPointValue f ((moduleDirectImage f).obj M) p x) =
      M.val.map k.op (chartFlatModuleSection R S f B W r M x) := by
  intro Y p
  let a := modulePullbackDirectImageAdjunction R S f
  have hc : (a.homEquiv _ M) (a.counit.app M) = 𝟙 _ := by
    rw [Adjunction.homEquiv_unit, Adjunction.right_triangle_components]
  have h := evaluateDirectImageSection_homEquiv f _ M (a.counit.app M) p x
  rw [show (modulePullbackDirectImageAdjunction R S f) = a from rfl, hc] at h
  exact h.symm.trans (chartFlatModuleSection_restrict R S f B W k r M x).symm

set_option backward.isDefEq.respectTransparency false in
/-- On a subterminal test the comparison of the two composites carries
successive point values to successive point values without a choice of path. -/
theorem markedPointPasting (M : SheafOfModules.{u+1} (ringCatSheaf R))
    {V : C} {W : D} {Y : C'} {Z : D'}
    (p : (f.geometric.L.obj ((presheafToSheaf J (Type (u+1))).obj (yoneda.obj V))).obj.obj (op W))
    (q : (g.geometric.L.obj ((presheafToSheaf K (Type (u+1))).obj (yoneda.obj W))).obj.obj (op Z))
    (r : (h.geometric.L.obj ((presheafToSheaf J (Type (u+1))).obj (yoneda.obj V))).obj.obj (op Y))
    (s : (f'.geometric.L.obj ((presheafToSheaf J' (Type (u+1))).obj (yoneda.obj Y))).obj.obj (op Z))
    (hu : Subsingleton (((h.comp f').geometric.L.obj
      ((presheafToSheaf J (Type (u+1))).obj (yoneda.obj V))).obj.obj (op Z)))
    (x : M.val.obj (op V)) :
    let a := (modulePullbackCompIso f g).inv.app M ≫ (modulePullbackTwoIso e).hom.app M ≫
      (modulePullbackCompIso h f').hom.app M
    a.val.app (op Z) (modulePullbackPointValue g _ q (modulePullbackPointValue f M p x)) =
      modulePullbackPointValue f' _ s (modulePullbackPointValue h M r x) := by
  intro a
  let A := (presheafToSheaf J (Type (u+1))).obj (yoneda.obj V)
  let t := (g.geometric.L.map (((sheafificationAdjunction K (Type (u+1))).homEquiv _ _).symm
    (yonedaEquiv.symm p))).hom.app (op Z) q
  let u := (f'.geometric.L.map (((sheafificationAdjunction J' (Type (u+1))).homEquiv _ _).symm
    (yonedaEquiv.symm r))).hom.app (op Z) s
  have ht := modulePullbackPointValue_twoIso e M t x
  have he : (e.toGeometricIso.alpha.hom.app A).hom.app (op Z) t = u := hu.elim _ _
  rw [he] at ht
  refine Eq.trans ?_ (modulePullbackPointValue_compIso h f' M r s x)
  refine congrArg (((modulePullbackCompIso h f').hom.app M).val.app (op Z)).hom ?_
  exact (congrArg (((modulePullbackTwoIso e).hom.app M).val.app (op Z)).hom
    (modulePullbackPointValue_compIso_inv f g M p q x)).trans ht

end HodgeAtoms.Stack
