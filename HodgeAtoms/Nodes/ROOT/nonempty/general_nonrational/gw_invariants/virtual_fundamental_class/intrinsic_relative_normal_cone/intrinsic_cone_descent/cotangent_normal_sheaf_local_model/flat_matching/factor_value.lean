module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_values
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_ext
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.module_pullback_point_value_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.identity_point
public section
namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

universe u
/-- Evaluate a factorized module map on a point supplied by its two factors. -/
theorem chartFactor_point {C D : Type (u+1)} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasSheafify K AddCommGrpCat.{u+1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    {R : Sheaf J CommRingCat.{u+1}} {B S : Sheaf K CommRingCat.{u+1}}
    (p : RingedToposMorphism R S) (f : RingedToposMorphism R B) (g : RingedToposMorphism B S)
    (e : RingedToposMorphism.Iso (f.comp g) p)
    {M : SheafOfModules.{u+1} (ringCatSheaf R)} {G : SheafOfModules.{u+1} (ringCatSheaf S)}
    {N : SheafOfModules.{u+1} (ringCatSheaf B)}
    (E : (modulePullback R B f).obj M ⟶ N)
    (k : (modulePullback B S g).obj N ⟶ G)
    {V : C} {U : D}
    (q : (f.geometric.L.obj ((presheafToSheaf J (Type (u+1))).obj (yoneda.obj V))).obj.obj (op U))
    (q' : (p.geometric.L.obj ((presheafToSheaf J (Type (u+1))).obj (yoneda.obj V))).obj.obj (op U))
    (u : (g.geometric.L.obj ((presheafToSheaf K (Type (u+1))).obj (yoneda.obj U))).obj.obj (op U))
    (hq : (e.toGeometricIso.alpha.hom.app ((presheafToSheaf J (Type (u+1))).obj
      (yoneda.obj V))).hom.app (op U) ((g.geometric.L.map
        (((sheafificationAdjunction K (Type (u+1))).homEquiv _ _).symm
          (yonedaEquiv.symm q))).hom.app (op U) u) = q') (m : M.val.obj (op V)) :
    let ψ := (modulePullbackTwoIso e).inv.app M ≫ (modulePullbackCompIso f g).hom.app M ≫
      (modulePullback B S g).map E ≫ k
    (ψ.val.app (op U)).hom (modulePullbackPointValue p M q' m) =
      (k.val.app (op U)).hom (modulePullbackPointValue g N u
        ((E.val.app (op U)).hom (modulePullbackPointValue f M q m))) := by
  intro ψ
  let r := (g.geometric.L.map (((sheafificationAdjunction K (Type (u+1))).homEquiv _ _).symm
    (yonedaEquiv.symm q))).hom.app (op U) u
  subst q'
  have h₂ := modulePullbackPointValue_twoIso_inv e M r m
  have h₃ := modulePullbackPointValue_compIso f g M q u m
  have h₄ := modulePullbackPointValue_naturality g E u (modulePullbackPointValue f M q m)
  have h₈ := (congrArg (((modulePullbackCompIso f g).hom.app M).val.app (op U)).hom h₂).trans h₃
  have h₉ := (congrArg (((modulePullback B S g).map E).val.app (op U)).hom h₈).trans h₄
  exact congrArg (k.val.app (op U)).hom h₉
end HodgeAtoms.Stack
