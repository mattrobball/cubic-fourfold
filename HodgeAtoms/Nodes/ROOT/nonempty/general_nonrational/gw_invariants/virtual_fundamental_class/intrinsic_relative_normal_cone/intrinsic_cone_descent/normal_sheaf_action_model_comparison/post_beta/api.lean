module

import all HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.post_maps
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.post_maps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.post_projections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_mul_comparison.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_mul_comparison

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map ι cartesianLift)
namespace HodgeAtoms.Stack
open Pseudofunctor.CoGrothendieck (map_comp_eq)


set_option quotPrecheck false in
local notation "RR(" B ")" => (commRingSheafUniverseLift.{1, 0, 0, 1}
  (AlgebraicGeometry.Scheme.bigStructureSheaf B)).obj

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
theorem normalPostMapIsoApp
    {C : Type*} [Category* C]
    {X Y Z W : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{1, 2}}
    (A : X ⟶ Y) (u : Y ⟶ W) (v : X ⟶ Z) (B : Z ⟶ W)
    (e e' : A ≫ u ≅ v ≫ B) (he : e = e') (d : X.CoGrothendieck) :
    (eqToIso (map_comp_eq A u).symm ≪≫ coGrothendieckMapIso e ≪≫
      eqToIso (map_comp_eq v B)).hom.app d = (coGrothendieckMapIso e').hom.app d := by
  subst e'
  simp only [Iso.trans_hom, NatTrans.comp_app, eqToIso.hom, eqToHom_app]
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
theorem normalPostMulBetaApp {Base : Scheme.{0}}
    {Fbig : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {Pic Pic' : Pseudofunctor (LocallyDiscrete Fbig.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {Jbig : GrothendieckTopology Fbig.CoGrothendieck}
    {hR : Presheaf.IsSheaf Jbig ((Pseudofunctor.CoGrothendieck.forget Fbig).op ⋙
      (commRingSheafUniverseLift.{1, 0, 0, 1} (AlgebraicGeometry.Scheme.bigStructureSheaf Base)).obj)}
    (L : StructureSheafLinearPicardStack Jbig ⟨_, hR⟩ Pic)
    (L' : StructureSheafLinearPicardStack Jbig ⟨_, hR⟩ Pic')
    (G : PicardStackMorphism Pic Pic'
      (fun z => L.monoidal z.as.unop) (fun z => L'.monoidal z.as.unop)
      (fun z => L.symmetric z.as.unop) (fun z => L'.symmetric z.as.unop)
      (fun f => L.restrictionMonoidal f) (fun f => L'.restrictionMonoidal f))
    (k : PicardStackScalarCompatibility L L' G)
    (a : (TauCeti.Stack.twoFiberProduct.{2, 1, 0, 1}
      (scalarProdSnd (RR(Base)) Fbig) (totalStackProj Pic)).CoGrothendieck) :
    (eqToIso (map_comp_eq (nativeScalarAction L)
        (totalStackMorphism G.toStrongTrans)).symm ≪≫
      coGrothendieckMapIso (totalStackScalarFunctoriality L L' G k).val.1 ≪≫
      eqToIso (map_comp_eq (scalarDomainMorphism (R := RR(Base)) G.toStrongTrans)
        (nativeScalarAction L'))).hom.app a =
    (coGrothendieckMapIso (totalStackEquivariance L L' G k)).hom.app a := by
  have he : (totalStackScalarFunctoriality L L' G k).val.1 =
      totalStackEquivariance L L' G k := by
    unfold totalStackScalarFunctoriality
    rfl
  with_reducible
    exact normalPostMapIsoApp (nativeScalarAction L) (totalStackMorphism G.toStrongTrans)
      (scalarDomainMorphism (R := RR(Base)) G.toStrongTrans) (nativeScalarAction L')
      (totalStackScalarFunctoriality L L' G k).val.1
      (totalStackEquivariance L L' G k) he a

set_option backward.isDefEq.respectTransparency false in
theorem normalPostMulSigmaApp {Base : Scheme.{0}}
    {Fbig : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {Pic Pic' : Pseudofunctor (LocallyDiscrete Fbig.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    (α : Pseudofunctor.StrongTrans Pic Pic')
    (a : (TauCeti.Stack.twoFiberProduct.{2, 1, 0, 1}
      (scalarProdSnd (RR(Base)) Fbig) (totalStackProj Pic)).CoGrothendieck) :
    (eqToIso (normalPostProjections (Base := Base) (Fbig := Fbig) α).2.symm).hom.app a =
      𝟙 ((map (totalStackMorphism α)).obj
        ((map (TauCeti.Stack.twoFiberProduct.snd.{2, 1, 0, 1}
          (scalarProdSnd (RR(Base)) Fbig) (totalStackProj Pic))).obj a)) := by
  simp only [eqToIso.hom, eqToHom_app]
  rfl

end HodgeAtoms.Stack
