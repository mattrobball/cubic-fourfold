module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.equivariant_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The selected two-stage equivariant factorization for one chart change. -/
@[blueprint "HodgeAtoms.Stack.NormalChartEquivariantTransitionFactorization"]
structure NormalChartEquivariantTransitionFactorization
    {S U V : Scheme.{u}} {X N ZU ZV : StackInGroupoids.{u}}
    {π : N.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {pX : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (action : HodgeAtoms.Cones.PointedContractingA1Action X N π pX)
    (sourceU : (schemeStack U).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (sourceV : (schemeStack V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (hMap : (schemeStack V).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor)
    (pU : (schemeStack U).toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (pV : (schemeStack V).toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (baseOverU : sourceU ≫ pX ≅ pU) (baseOverV : sourceV ≫ pX ≅ pV)
    (overXCell : sourceV ≅ hMap ≫ sourceU)
    {qU : ZU.toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor}
    {qV : ZV.toSchPseudofunctor ⟶ (schemeStack V).toSchPseudofunctor}
    (BU : HodgeAtoms.Cones.PointedContractingA1Action (schemeStack U) ZU qU pU)
    (BV : HodgeAtoms.Cones.PointedContractingA1Action (schemeStack V) ZV qV pV)
    (αU : HodgeAtoms.Cones.EquivariantMorphism BU (action.pullback sourceU pU baseOverU))
    (g : ZV.toSchPseudofunctor ⟶ ZU.toSchPseudofunctor)
    (composite : HodgeAtoms.Cones.EquivariantMorphism BV
      (action.pullback sourceV pV baseOverV)) where
  lift : HodgeAtoms.Cones.EquivariantMorphism BV
    (BU.pullback hMap pV
      ((whiskerLeftIso hMap baseOverU).symm ≪≫ (associator hMap sourceU pX).symm ≪≫
        whiskerRightIso overXCell.symm pX ≪≫ baseOverV))
  αPull : HodgeAtoms.Cones.EquivariantMorphism
    (BU.pullback hMap pV
      ((whiskerLeftIso hMap baseOverU).symm ≪≫ (associator hMap sourceU pX).symm ≪≫
        whiskerRightIso overXCell.symm pX ≪≫ baseOverV))
    (action.pullback sourceV pV baseOverV)
  gFst : lift.φ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qU hMap ≅ g
  αFst : αPull.φ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} π sourceV ≅
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qU hMap ≫
      (αU.φ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} π sourceU)
  compEq : composite.φ = lift.φ ≫ αPull.φ

set_option backward.isDefEq.respectTransparency false in
/-- Equivariant transition predicate for a chart change with a fixed selected
factorization. It records the scalar, zero, base-projection and geometric comparison
coherences for those same lift and pullback witnesses. -/
structure NormalChartEquivariantTransitionDataWithFactorization
    {S U V : Scheme.{u}} {X N ZU ZV : StackInGroupoids.{u}}
    {π : N.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {pX : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (action : HodgeAtoms.Cones.PointedContractingA1Action X N π pX)
    (sourceU : (schemeStack U).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (sourceV : (schemeStack V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (hMap : (schemeStack V).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor)
    (pU : (schemeStack U).toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (pV : (schemeStack V).toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (baseOverU : sourceU ≫ pX ≅ pU) (baseOverV : sourceV ≫ pX ≅ pV)
    (overXCell : sourceV ≅ hMap ≫ sourceU)
    {qU : ZU.toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor}
    {qV : ZV.toSchPseudofunctor ⟶ (schemeStack V).toSchPseudofunctor}
    (BU : HodgeAtoms.Cones.PointedContractingA1Action (schemeStack U) ZU qU pU)
    (BV : HodgeAtoms.Cones.PointedContractingA1Action (schemeStack V) ZV qV pV)
    (αU : HodgeAtoms.Cones.EquivariantMorphism BU (action.pullback sourceU pU baseOverU))
    (βV : HodgeAtoms.Cones.EquivariantMorphism BV (action.pullback sourceV pV baseOverV))
    (g : ZV.toSchPseudofunctor ⟶ ZU.toSchPseudofunctor)
    (gZero : BV.zeroSection ≫ g ≅ hMap ≫ BU.zeroSection)
    (gScalar : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
      BV.m T s ⋙ (g.app ⟨op T⟩).toFunctor ≅ (g.app ⟨op T⟩).toFunctor ⋙ BU.m T s)
    (composite : HodgeAtoms.Cones.EquivariantMorphism BV (action.pullback sourceV pV baseOverV))
    (geometricIso : HodgeAtoms.Cones.EquivariantIso composite βV)
    (routeProjection : composite.φ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} π sourceV ≅
      g ≫ (αU.φ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} π sourceU))
    (nZero : (action.pullback sourceU pU baseOverU).zeroSection ≫
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} π sourceU ≅ sourceU ≫ action.zeroSection)
    (nScalar : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
      (action.pullback sourceU pU baseOverU).m T s ⋙
        ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} π sourceU).app ⟨op T⟩).toFunctor ≅
      ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} π sourceU).app ⟨op T⟩).toFunctor ⋙ action.m T s)
    (nZero' : (action.pullback sourceV pV baseOverV).zeroSection ≫
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} π sourceV ≅ sourceV ≫ action.zeroSection)
    (nScalar' : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
      (action.pullback sourceV pV baseOverV).m T s ⋙
        ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} π sourceV).app ⟨op T⟩).toFunctor ≅
      ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} π sourceV).app ⟨op T⟩).toFunctor ⋙ action.m T s)
    (qZero : (BU.pullback hMap pV
        ((whiskerLeftIso hMap baseOverU).symm ≪≫ (associator hMap sourceU pX).symm ≪≫
          whiskerRightIso overXCell.symm pX ≪≫ baseOverV)).zeroSection ≫
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qU hMap ≅ hMap ≫ BU.zeroSection)
    (qScalar : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
      (BU.pullback hMap pV
        ((whiskerLeftIso hMap baseOverU).symm ≪≫ (associator hMap sourceU pX).symm ≪≫
          whiskerRightIso overXCell.symm pX ≪≫ baseOverV)).m T s ⋙
        ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qU hMap).app ⟨op T⟩).toFunctor ≅
      ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qU hMap).app ⟨op T⟩).toFunctor ⋙ BU.m T s)
    (factors : NormalChartEquivariantTransitionFactorization
      action sourceU sourceV hMap pU pV baseOverU baseOverV overXCell BU BV αU g composite)
    {comparisonFrom comparisonTo : ZV.toSchPseudofunctor ⟶ N.toSchPseudofunctor}
    (comparison : comparisonFrom ≅ comparisonTo) : Prop where
  transport :
    let normalFstU := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} π sourceU
    let normalSndU := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π sourceU
    let normalFstV := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} π sourceV
    let normalSndV := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π sourceV
    let intoNormalU := αU.φ ≫ normalFstU
    let qFst := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qU hMap
    let qSnd := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qU hMap
    let qComm := twoFibreProductComm.{u, u + 1} qU hMap
    let hGround := (whiskerLeftIso hMap baseOverU).symm ≪≫
      (associator hMap sourceU pX).symm ≪≫
      whiskerRightIso overXCell.symm pX ≪≫ baseOverV
    let qPull := BU.pullback hMap pV hGround
    let nPull := action.pullback sourceV pV baseOverV
    let lift := factors.lift
    let αPull := factors.αPull
    let gFst := factors.gFst
    let αFst := factors.αFst
    let compEq := factors.compEq
    let fstComp := whiskerRightIso (eqToIso compEq) normalFstV ≪≫
      associator lift.φ αPull.φ normalFstV ≪≫
      whiskerLeftIso lift.φ αFst ≪≫ (associator lift.φ qFst intoNormalU).symm ≪≫
      whiskerRightIso gFst intoNormalU
    routeProjection = fstComp ∧
    comparisonFrom = g ≫ intoNormalU ∧
    comparisonTo = βV.φ ≫ normalFstV ∧
    HEq comparison (routeProjection.symm ≪≫ whiskerRightIso geometricIso.iso normalFstV) ∧
    (let chartUOverX := associator αU.φ normalFstU π ≪≫
       whiskerLeftIso αU.φ (twoFibreProductComm.{u, u + 1} π sourceU) ≪≫
       (associator αU.φ normalSndU sourceU).symm ≪≫
       whiskerRightIso αU.overX sourceU
     let throughChartU := whiskerRightIso αFst π ≪≫ associator qFst intoNormalU π ≪≫
       whiskerLeftIso qFst chartUOverX ≪≫ (associator qFst qU sourceU).symm ≪≫
       whiskerRightIso qComm sourceU ≪≫ associator qSnd hMap sourceU ≪≫
       whiskerLeftIso qSnd overXCell.symm
     let throughNormalV := associator αPull.φ normalFstV π ≪≫
       whiskerLeftIso αPull.φ (twoFibreProductComm.{u, u + 1} π sourceV) ≪≫
       (associator αPull.φ normalSndV sourceV).symm ≪≫
       whiskerRightIso αPull.overX sourceV
     throughChartU = throughNormalV) ∧
    composite.overX =
      eqToIso (congrArg (fun φ => φ ≫ normalSndV) compEq) ≪≫
        associator lift.φ αPull.φ normalSndV ≪≫
        whiskerLeftIso lift.φ αPull.overX ≪≫ lift.overX ∧
    composite.zeroMod =
      whiskerLeftIso BV.zeroSection (eqToIso compEq) ≪≫
        (associator BV.zeroSection lift.φ αPull.φ).symm ≪≫
        whiskerRightIso lift.zeroMod αPull.φ ≪≫ αPull.zeroMod ∧
    (whiskerRightIso lift.zeroMod qFst ≪≫ qZero =
      associator BV.zeroSection lift.φ qFst ≪≫ whiskerLeftIso BV.zeroSection gFst ≪≫ gZero) ∧
    (∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (z : ZV.toSchPseudofunctor.obj ⟨op T⟩),
      let e := (Pseudofunctor.StrongTrans.isoApp gFst ⟨op T⟩).hom.toNatTrans
      let first := (qFst.app ⟨op T⟩).toFunctor
      e.app ((BV.m T s).obj z) ≫ (gScalar T s).hom.app z =
        first.map ((lift.actMod T s).hom.app z) ≫
          (qScalar T s).hom.app ((lift.φ.app ⟨op T⟩).toFunctor.obj z) ≫
          (BU.m T s).map (e.app z)) ∧
    (let αZero := (associator BU.zeroSection αU.φ normalFstU).symm ≪≫
       whiskerRightIso αU.zeroMod normalFstU ≪≫ nZero
     whiskerRightIso αPull.zeroMod normalFstV ≪≫ nZero' =
       associator qPull.zeroSection αPull.φ normalFstV ≪≫
       whiskerLeftIso qPull.zeroSection αFst ≪≫
       (associator qPull.zeroSection qFst intoNormalU).symm ≪≫
       whiskerRightIso qZero intoNormalU ≪≫
       associator hMap BU.zeroSection intoNormalU ≪≫
       whiskerLeftIso hMap αZero ≪≫ (associator hMap sourceU action.zeroSection).symm ≪≫
       whiskerRightIso overXCell.symm action.zeroSection) ∧
    (∀ (T : Scheme.{u}) (s : Γ(T, ⊤))
        (z : (TauCeti.Stack.twoFiberProduct.{u + 1, u} qU hMap).obj ⟨op T⟩),
      let C := (Pseudofunctor.StrongTrans.isoApp αFst ⟨op T⟩).hom.toNatTrans
      let first := (qFst.app ⟨op T⟩).toFunctor
      let αTest := (αU.φ.app ⟨op T⟩).toFunctor
      let αPullTest := (αPull.φ.app ⟨op T⟩).toFunctor
      (normalFstV.app ⟨op T⟩).toFunctor.map ((αPull.actMod T s).hom.app z) ≫
          (nScalar' T s).hom.app (αPullTest.obj z) ≫ (action.m T s).map (C.app z) =
        C.app ((qPull.m T s).obj z) ≫
          (intoNormalU.app ⟨op T⟩).toFunctor.map ((qScalar T s).hom.app z) ≫
          (normalFstU.app ⟨op T⟩).toFunctor.map ((αU.actMod T s).hom.app (first.obj z)) ≫
          (nScalar T s).hom.app (αTest.obj (first.obj z))) ∧
    (∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (z : ZV.toSchPseudofunctor.obj ⟨op T⟩),
      let C := (Pseudofunctor.StrongTrans.isoApp
        (eqToIso compEq : composite.φ ≅ lift.φ ≫ αPull.φ) ⟨op T⟩).hom.toNatTrans
      (composite.actMod T s).hom.app z ≫ (nPull.m T s).map (C.app z) =
        C.app ((BV.m T s).obj z) ≫
          (αPull.φ.app ⟨op T⟩).toFunctor.map ((lift.actMod T s).hom.app z) ≫
          (αPull.actMod T s).hom.app ((lift.φ.app ⟨op T⟩).toFunctor.obj z)) ∧
    whiskerRightIso geometricIso.iso normalSndV ≪≫ βV.overX = composite.overX

end HodgeAtoms.Stack
