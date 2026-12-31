module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_ext

public section

open CategoryTheory CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

theorem modulePullbackPointValue_change_models
    {C D : Type (u+1)} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasSheafify J AddCommGrpCat.{u+1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    [HasSheafify K AddCommGrpCat.{u+1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    {R : Sheaf J CommRingCat.{u+1}} {S : Sheaf K CommRingCat.{u+1}}
    (g : RingedToposMorphism R S)
    {Q M : SheafOfModules.{u+1} (ringCatSheaf R)}
    {Q' M' : SheafOfModules.{u+1} (ringCatSheaf S)}
    (e : Q ≅ M) (e' : Q' ≅ M') (c : (modulePullback R S g).obj Q ⟶ Q')
    {V : C} {W : D}
    (p : (g.geometric.L.obj ((presheafToSheaf J (Type (u+1))).obj (yoneda.obj V))).obj.obj (op W))
    (s : Q.val.obj (op V)) (s' : Q'.val.obj (op W))
    (hc : c.val.app (op W) (modulePullbackPointValue g Q p s) = s') :
    (((modulePullback R S g).map e.inv ≫ c ≫ e'.hom).val.app (op W))
      (modulePullbackPointValue g M p (e.hom.val.app (op V) s)) = e'.hom.val.app (op W) s' := by
  have he : e.inv.val.app (op V) (e.hom.val.app (op V) s) = s :=
    ((SheafOfModules.evaluation _ (op V)).mapIso e).hom_inv_id_apply s
  have he' := (modulePullbackPointValue_naturality g e.inv p (e.hom.val.app (op V) s)).trans
    (congrArg (modulePullbackPointValue g Q p) he)
  exact congrArg (fun z => e'.hom.val.app (op W) z)
    ((congrArg (fun z => c.val.app (op W) z) he').trans hc)

end HodgeAtoms.Stack
