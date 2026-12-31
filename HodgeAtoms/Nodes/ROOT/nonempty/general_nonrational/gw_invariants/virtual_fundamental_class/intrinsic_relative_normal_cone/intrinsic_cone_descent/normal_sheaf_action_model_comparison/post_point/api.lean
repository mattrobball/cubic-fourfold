module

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

set_option hygiene false in
set_option quotPrecheck false in
local notation "RR" => (commRingSheafUniverseLift.{1, 0, 0, 1} (AlgebraicGeometry.Scheme.bigStructureSheaf Base)).obj

set_option hygiene false in
set_option quotPrecheck false in
local notation "TSND" => Pseudofunctor.CoGrothendieck.map
  (TauCeti.Stack.twoFiberProduct.snd.{2, 1, 0, 1} (scalarProdSnd RR Fbig) (totalStackProj Pic'))

set_option hygiene false in
set_option quotPrecheck false in
local notation "TACT" => Pseudofunctor.CoGrothendieck.map (nativeScalarAction L')

set_option hygiene false in
set_option quotPrecheck false in
local notation "TSEC(" b ")" => (Pseudofunctor.CoGrothendieck.map (scalarSection (R := RR) (P := Pic') b)).obj

private theorem normalPostWhiskerApp
    {B X D E D' E' : Type*} [Category* B] [Category* X] [Category* D] [Category* E]
    [Category* D'] [Category* E']
    {F : B ⥤ X} {M : X ⥤ E} {H : B ⥤ D} {P : D ⥤ E} {P' : D' ⥤ E'}
    {S : D ⥤ D'} {T : E ⥤ E'}
    (e : F ⋙ M ≅ H ⋙ P) (σ : P ⋙ T ≅ S ⋙ P') (d : B) :
    ((Functor.associator F M T).symm ≪≫ Functor.isoWhiskerRight e T ≪≫
      Functor.associator H P T ≪≫ Functor.isoWhiskerLeft H σ ≪≫
      (Functor.associator H S P').symm).app d =
      T.mapIso (e.app d) ≪≫ σ.app (H.obj d) := by
  ext
  simp

set_option backward.isDefEq.respectTransparency false in
theorem normalPostCompareAt {Base : Scheme.{0}} {X N : StackInGroupoids.{0}}
    {baseMap : StackInGroupoids.Hom X (schemeStack Base)}
    {πN : StackInGroupoids.Hom N X}
    (actN : HodgeAtoms.Cones.PointedContractingA1Action X N πN baseMap)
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
    (hG : (map (totalStackMorphism G.toStrongTrans)).IsEquivalence)
    (E : X.toSchPseudofunctor.CoGrothendieck ⥤ Fbig.CoGrothendieck)
    (m : N.toSchPseudofunctor.CoGrothendieck ≌ (totalStack Pic).CoGrothendieck)
    (C : IntrinsicConeActionComparisonMaps actN L E m)
    (hD : (map (scalarDomainMorphism (R := RR(Base)) G.toStrongTrans)).IsEquivalence)
    (U : Scheme.{0}) (s : Γ(U, ⊤)) (z : N.toSchPseudofunctor.obj ⟨op U⟩) :
    intrinsicConeActionCompareAt (normalPostMaps actN L L' G k hG E m C hD) U s z =
      ⟨(Pseudofunctor.CoGrothendieck.map
          (scalarDomainMorphism (R := RR(Base)) G.toStrongTrans)).obj
          (intrinsicConeActionCompareAt C U s z).point,
        (Pseudofunctor.CoGrothendieck.map (totalStackMorphism G.toStrongTrans)).mapIso
            (intrinsicConeActionCompareAt C U s z).projection ≪≫
          (eqToIso (normalPostProjections G.toStrongTrans).2.symm).app
            (intrinsicConeActionCompareAt C U s z).point,
        (Pseudofunctor.CoGrothendieck.map (totalStackMorphism G.toStrongTrans)).mapIso
            (intrinsicConeActionCompareAt C U s z).action ≪≫
          (eqToIso (map_comp_eq (nativeScalarAction L)
              (totalStackMorphism G.toStrongTrans)).symm ≪≫
            coGrothendieckMapIso (totalStackScalarFunctoriality L L' G k).val.1 ≪≫
            eqToIso (map_comp_eq (scalarDomainMorphism (R := RR(Base)) G.toStrongTrans)
              (nativeScalarAction L'))).app
            (intrinsicConeActionCompareAt C U s z).point⟩ := by
  apply congrArg₂ (ScalarActionComparisonAt.mk
    ((Pseudofunctor.CoGrothendieck.map
      (scalarDomainMorphism (R := RR(Base)) G.toStrongTrans)).obj
      (intrinsicConeActionCompareAt C U s z).point))
  let d := (ι (HodgeAtoms.Cones.actionDomain X N πN baseMap) U).obj
    ((HodgeAtoms.Cones.scalarSectionOnTest πN baseMap U s).obj z)
  exact normalPostWhiskerApp C.actedOn
    (eqToIso (normalPostProjections G.toStrongTrans).2.symm) d
  exact normalPostWhiskerApp C.action
    (eqToIso (map_comp_eq (nativeScalarAction L)
        (totalStackMorphism G.toStrongTrans)).symm ≪≫
      coGrothendieckMapIso (totalStackScalarFunctoriality L L' G k).val.1 ≪≫
      eqToIso (map_comp_eq (scalarDomainMorphism (R := RR(Base)) G.toStrongTrans)
        (nativeScalarAction L')))
    ((ι (HodgeAtoms.Cones.actionDomain X N πN baseMap) U).obj
      ((HodgeAtoms.Cones.scalarSectionOnTest πN baseMap U s).obj z))

end HodgeAtoms.Stack
