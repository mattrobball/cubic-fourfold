module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.composite_points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_ext
public section
namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

universe u
variable {C D B : Type (u + 1)} [SmallCategory C] [SmallCategory D] [SmallCategory B]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology B}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [H.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [HasSheafify H AddCommGrpCat.{u + 1}] [H.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  {R : Sheaf J CommRingCat.{u + 1}} {S : Sheaf K CommRingCat.{u + 1}}
  {T : Sheaf H CommRingCat.{u + 1}}

set_option backward.isDefEq.respectTransparency false in
/-- Compute the value of a map from a double module pullback on a
generalized point of the composite, by testing successive points. -/
theorem chartComposite_value (f : RingedToposMorphism R S) (g : RingedToposMorphism S T)
    {M : SheafOfModules.{u+1} (ringCatSheaf R)} {N : SheafOfModules.{u+1} (ringCatSheaf T)}
    (ψ : (modulePullback S T g).obj ((modulePullback R S f).obj M) ⟶ N)
    {V : C} (m : M.val.obj (op V))
    (a : (f.comp g).geometric.L.obj ((presheafToSheaf J (Type (u+1))).obj (yoneda.obj V)) ⟶
      (SheafOfModules.toSheaf _ ⋙ sheafCompose H (forget AddCommGrpCat.{u+1})).obj N)
    (h : ∀ (U : D) (W : B)
      (p : (f.geometric.L.obj ((presheafToSheaf J (Type (u+1))).obj (yoneda.obj V))).obj.obj (op U))
      (q : (g.geometric.L.obj ((presheafToSheaf K (Type (u+1))).obj (yoneda.obj U))).obj.obj (op W)),
      let r := (g.geometric.L.map (((sheafificationAdjunction K (Type (u+1))).homEquiv _ _).symm
        (yonedaEquiv.symm p))).hom.app (op W) q
      a.hom.app (op W) r = (ψ.val.app (op W)).hom
        (modulePullbackPointValue g _ q (modulePullbackPointValue f M p m))) :
    ∀ (W : B) (r : ((f.comp g).geometric.L.obj
      ((presheafToSheaf J (Type (u+1))).obj (yoneda.obj V))).obj.obj (op W)),
      a.hom.app (op W) r =
        ((((modulePullbackCompIso f g).hom.app M ≫ ψ).val.app (op W))).hom
          (modulePullbackPointValue (f.comp g) M r m) := by
  let t := (modulePullbackCompIso f g).hom.app M ≫ ψ
  let z := (((modulePullbackDirectImageAdjunction R T (f.comp g)).homEquiv M N t).val.app (op V)).hom m
  have e := chartComposite_points f.geometric g.geometric a z
  intro W r
  rw [← evaluateDirectImageSection_homEquiv]
  refine e ?_ W r
  intro U W' p q
  let v := (g.geometric.L.map (((sheafificationAdjunction K (Type (u+1))).homEquiv _ _).symm
    (yonedaEquiv.symm p))).hom.app (op W') q
  refine (h U W' p q).trans (Eq.trans ?_
    (evaluateDirectImageSection_homEquiv (f.comp g) M N t v m).symm)
  exact congrArg (ψ.val.app (op W')).hom (modulePullbackPointValue_compIso f g M p q m).symm
end HodgeAtoms.Stack
