module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.post_maps
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.post_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.post_square.key.api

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

theorem normalPostUnit {Base : Scheme.{0}} {X N : StackInGroupoids.{0}}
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
    (h1 : intrinsicConeScalarUnitZeroComparison C) :
    let post := normalPostMaps actN L L' G k hG E m C hD
    HodgeAtoms.UnitClauseFor (A := actN) (m.trans (map (totalStackMorphism G.toStrongTrans)).asEquivalence).functor post.domain.functor
    (TACT) (TSND) TSEC(true) (HodgeAtoms.sectionSigma true) (HodgeAtoms.scalarEta L')
    post.action post.actedOn :=
  normalPostUnitKey actN L L' G k hG E m C hD h1

end HodgeAtoms.Stack
