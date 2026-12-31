module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.post_maps
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.post_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.clause_postcompose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.post_square.api

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map ι)
namespace HodgeAtoms.Stack
open Pseudofunctor.CoGrothendieck (map_comp_eq)

set_option quotPrecheck false in
local notation "RR(" B ")" => (commRingSheafUniverseLift.{1, 0, 0, 1}
  (AlgebraicGeometry.Scheme.bigStructureSheaf B)).obj

theorem normalPostUnitKey {Base : Scheme.{0}} {X N : StackInGroupoids.{0}}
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
    HodgeAtoms.UnitClauseFor (A := actN)
      (m.trans (map (totalStackMorphism G.toStrongTrans)).asEquivalence).functor
      (normalPostMaps actN L L' G k hG E m C hD).domain.functor
      (map (nativeScalarAction L'))
      (map (TauCeti.Stack.twoFiberProduct.snd.{2, 1, 0, 1}
        (scalarProdSnd (RR(Base)) Fbig) (totalStackProj Pic')))
      (map (scalarSection (R := RR(Base)) (P := Pic') true)).obj
      (HodgeAtoms.sectionSigma (Base := Base) (Fbig := Fbig) (Pic := Pic') true)
      (HodgeAtoms.scalarEta L')
      (normalPostMaps actN L L' G k hG E m C hD).action
      (normalPostMaps actN L L' G k hG E m C hD).actedOn := by
  refine UnitClauseFor.postcompose h1.unit (map (totalStackMorphism G.toStrongTrans))
    (map (scalarDomainMorphism (R := RR(Base)) G.toStrongTrans))
    (qA' := map (nativeScalarAction L'))
    (qS' := map (TauCeti.Stack.twoFiberProduct.snd.{2, 1, 0, 1}
      (scalarProdSnd (RR(Base)) Fbig) (totalStackProj Pic')))
    (sec' := (map (scalarSection (R := RR(Base)) (P := Pic') true)).obj)
    (σ' := HodgeAtoms.sectionSigma (Base := Base) (Fbig := Fbig) (Pic := Pic') true)
    (η' := HodgeAtoms.scalarEta L')
    (eqToIso (map_comp_eq (nativeScalarAction L) (totalStackMorphism G.toStrongTrans)).symm ≪≫
      coGrothendieckMapIso (totalStackScalarFunctoriality L L' G k).val.1 ≪≫
      eqToIso (map_comp_eq (scalarDomainMorphism (R := RR(Base)) G.toStrongTrans)
        (nativeScalarAction L')))
    (eqToIso (normalPostProjections (Base := Base) (Fbig := Fbig) G.toStrongTrans).2.symm)
    (normalPostSectionSquare G.toStrongTrans true) ?_ ?_
  · intro z
    with_reducible exact normalPostSigma G.toStrongTrans rfl true z
  · intro z
    with_reducible exact normalPostEta L L' G k rfl z

end HodgeAtoms.Stack
