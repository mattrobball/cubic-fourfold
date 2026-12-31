module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_unit_zero_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_mul_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.post_projections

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

theorem normalDomainOverTests {A B C : Type*} [Category* A] [Category* B] [Category* C]
    {P Q : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat}
    (f : A ⥤ P.CoGrothendieck) (α : P ⟶ Q) (u : B ⥤ C) (v : A ⥤ C)
    (h : f ⋙ Pseudofunctor.CoGrothendieck.forget P ⋙ u = v) :
    (f ⋙ map α) ⋙ Pseudofunctor.CoGrothendieck.forget Q ⋙ u = v := by
  rw [Functor.assoc, ← Functor.assoc (map α), Pseudofunctor.CoGrothendieck.map_comp_forget, h]

def normalPostMaps {Base : Scheme.{0}} {X N : StackInGroupoids.{0}}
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
    (hD : (map (scalarDomainMorphism (R := RR(Base)) G.toStrongTrans)).IsEquivalence) :
    IntrinsicConeActionComparisonMaps actN L' E
        (m.trans (map (totalStackMorphism G.toStrongTrans)).asEquivalence) := by
  let T := map (totalStackMorphism G.toStrongTrans)
  let D := map (scalarDomainMorphism (R := RR(Base)) G.toStrongTrans)
  have hp := normalPostProjections (Base := Base) G.toStrongTrans
  have ho : T ⋙ map (totalStackProj Pic') = map (totalStackProj Pic) := by
    exact (map_comp_eq (totalStackMorphism G.toStrongTrans) (totalStackProj Pic')).symm.trans
      (congrArg map (scalarDomainMorphism_laws (R := RR(Base)) G.toStrongTrans).1)
  let β := coGrothendieckMapIso (totalStackScalarFunctoriality L L' G k).val.1
  let ζ := coGrothendieckMapIso (totalStackScalarFunctoriality L L' G k).val.2
  let a := totalStackMorphism G.toStrongTrans
  let b := scalarDomainMorphism (R := RR(Base)) G.toStrongTrans
  let ac := eqToIso (map_comp_eq (nativeScalarAction L) a).symm ≪≫ β ≪≫
    eqToIso (map_comp_eq b (nativeScalarAction L'))
  let zc := eqToIso (map_comp_eq (scalarZeroSection L) a).symm ≪≫ ζ
  let z := (Functor.associator (map actN.zeroSection) m.functor T).symm ≪≫
    Functor.isoWhiskerRight C.zero T ≪≫
    Functor.associator E (map (scalarZeroSection L)) T ≪≫ Functor.isoWhiskerLeft E zc
  let act := (Functor.associator (map actN.action) m.functor T).symm ≪≫
    Functor.isoWhiskerRight C.action T ≪≫
    Functor.associator C.domain.functor (map (nativeScalarAction L)) T ≪≫
    Functor.isoWhiskerLeft C.domain.functor ac ≪≫
    (Functor.associator C.domain.functor D (map (nativeScalarAction L'))).symm
  let f := scalarProdSnd (RR(Base)) Fbig
  let p := TauCeti.Stack.twoFiberProduct.snd.{2,1,0,1} f (totalStackProj Pic)
  let p' := TauCeti.Stack.twoFiberProduct.snd.{2,1,0,1} f (totalStackProj Pic')
  let j' := TauCeti.Stack.twoFiberProduct.fst.{2,1,0,1} f (totalStackProj Pic')
  let snd := (Functor.associator
      (map (TauCeti.Stack.twoFiberProduct.snd.{1,0} (TauCeti.Stack.twoFiberProduct.snd.{1,0}
        (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{1} Base ↘ Base)) baseMap) πN)) m.functor T).symm ≪≫
    Functor.isoWhiskerRight C.actedOn T ≪≫ Functor.associator C.domain.functor (map p) T ≪≫
    Functor.isoWhiskerLeft C.domain.functor (eqToIso hp.2.symm) ≪≫
    (Functor.associator C.domain.functor D (map p')).symm
  let fst := C.scalarProjection ≪≫
    Functor.isoWhiskerLeft C.domain.functor (eqToIso hp.1.symm) ≪≫
    (Functor.associator C.domain.functor D (map j')).symm
  let pr := C.projection ≪≫ Functor.isoWhiskerLeft m.functor (eqToIso ho.symm) ≪≫
    (Functor.associator m.functor T (map (totalStackProj Pic'))).symm
  exact {
    domain := C.domain.trans D.asEquivalence
    scalars := C.scalars
    scalarOverBase := C.scalarOverBase
    scalarsOverTests := C.scalarsOverTests
    coordinate := C.coordinate
    scalarProjection := fst
    projection := pr
    zero := z
    action := act
    actedOn := snd
    domainOverTests := normalDomainOverTests C.domain.functor b (Over.forget Base) _ C.domainOverTests }

end HodgeAtoms.Stack
