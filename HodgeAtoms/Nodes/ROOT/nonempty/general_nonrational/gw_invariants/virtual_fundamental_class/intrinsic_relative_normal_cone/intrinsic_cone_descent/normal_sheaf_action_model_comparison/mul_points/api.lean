module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.post_maps

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.mul_square.api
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

set_option backward.isDefEq.respectTransparency false in
theorem normalPostMulOfPoints {Base : Scheme.{0}} {X N : StackInGroupoids.{0}}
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
    (hm : intrinsicConeScalarMulComparison C) :
    ∀ (σ : Pseudofunctor.CoGrothendieck.map
        (TauCeti.Stack.twoFiberProduct.snd.{2, 1, 0, 1}
          (scalarProdSnd (RR(Base)) Fbig) (totalStackProj Pic)) ⋙
        Pseudofunctor.CoGrothendieck.map (totalStackMorphism G.toStrongTrans) ≅
      Pseudofunctor.CoGrothendieck.map
        (scalarDomainMorphism (R := RR(Base)) G.toStrongTrans) ⋙
        Pseudofunctor.CoGrothendieck.map
          (TauCeti.Stack.twoFiberProduct.snd.{2, 1, 0, 1}
            (scalarProdSnd (RR(Base)) Fbig) (totalStackProj Pic')))
      (β : Pseudofunctor.CoGrothendieck.map (nativeScalarAction L) ⋙
        Pseudofunctor.CoGrothendieck.map (totalStackMorphism G.toStrongTrans) ≅
      Pseudofunctor.CoGrothendieck.map
        (scalarDomainMorphism (R := RR(Base)) G.toStrongTrans) ⋙
        Pseudofunctor.CoGrothendieck.map (nativeScalarAction L')),
    (∀ a, σ.hom.app a = 𝟙
      ((Pseudofunctor.CoGrothendieck.map (totalStackMorphism G.toStrongTrans)).obj
        ((Pseudofunctor.CoGrothendieck.map
          (TauCeti.Stack.twoFiberProduct.snd.{2, 1, 0, 1}
            (scalarProdSnd (RR(Base)) Fbig) (totalStackProj Pic))).obj a))) →
    (∀ a, β.hom.app a =
      (coGrothendieckMapIso (totalStackEquivariance L L' G k)).hom.app a) →
    ∀ (D : IntrinsicConeActionComparisonMaps actN L' E
        (m.trans (Pseudofunctor.CoGrothendieck.map (totalStackMorphism G.toStrongTrans)).asEquivalence)),
      (∀ (U : Scheme.{0}) (s : Γ(U, ⊤)) (z : N.toSchPseudofunctor.obj ⟨op U⟩),
        intrinsicConeActionCompareAt D U s z =
          ⟨(Pseudofunctor.CoGrothendieck.map
              (scalarDomainMorphism (R := RR(Base)) G.toStrongTrans)).obj
              (intrinsicConeActionCompareAt C U s z).point,
            (Pseudofunctor.CoGrothendieck.map (totalStackMorphism G.toStrongTrans)).mapIso
                (intrinsicConeActionCompareAt C U s z).projection ≪≫
              σ.app (intrinsicConeActionCompareAt C U s z).point,
            (Pseudofunctor.CoGrothendieck.map (totalStackMorphism G.toStrongTrans)).mapIso
                (intrinsicConeActionCompareAt C U s z).action ≪≫
              β.app (intrinsicConeActionCompareAt C U s z).point⟩) →
      intrinsicConeScalarMulComparison D := by
  intro σ β hs hb D he
  refine intrinsicConeScalarMul_of_clauseAt D fun U z s t => ?_
  rw [he, he, he]
  constructor
  intro hU
  obtain ⟨r, hr, h⟩ := (intrinsicConeScalarMul_clauseAt C hm U z s t).out hU
  refine ⟨r, hr, ?_⟩
  refine normalPostMulSquare L L' G k σ β hs hb
    (intrinsicConeActionCompareAt C U t z) (intrinsicConeActionCompareAt C U (s * t) z)
    (intrinsicConeActionCompareAt C U s ((actN.m U t).obj z))
    (m.functor.map ((ι N.toSchPseudofunctor U).map ((actN.assocIso U s t).hom.app z))) r h

end HodgeAtoms.Stack
