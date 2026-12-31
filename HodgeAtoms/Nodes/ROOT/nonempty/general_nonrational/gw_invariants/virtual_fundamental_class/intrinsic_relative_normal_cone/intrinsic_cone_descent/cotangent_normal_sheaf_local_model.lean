module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.equivariant_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Group
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Module
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model_public.NormalSheafChartChange
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.total_proj
public import Mathlib.Topology.Sheaves.Abelian

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (mapCompIso)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack

attribute [local instance] HasDerivedCategory.standard


set_option backward.isDefEq.respectTransparency false in
/-- The chart map factors equivariantly through the pulled-back chart action.
The comparison to `βV` over `N` is the inverse of `compositeToChart`, which
runs from `composite.φ ≫ normalFstV` to `g ≫ intoNormalU`, followed by
`geometricIso` projected to `N`. The pasting identities test the projection to
`X`, the composite over `V`, the zero sections and scalar actions, and
`geometricIso` projected to `V`. -/
structure NormalChartEquivariantTransition
    {S U V : Scheme.{0}} {X N ZU ZV : StackInGroupoids.{0}}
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
    {comparisonFrom comparisonTo : ZV.toSchPseudofunctor ⟶ N.toSchPseudofunctor}
    (comparison : comparisonFrom ≅ comparisonTo) : Prop where
  transport :
    let normalFstU := TauCeti.Stack.twoFiberProduct.fst.{1, 0} π sourceU
    let normalSndU := TauCeti.Stack.twoFiberProduct.snd.{1, 0} π sourceU
    let normalFstV := TauCeti.Stack.twoFiberProduct.fst.{1, 0} π sourceV
    let normalSndV := TauCeti.Stack.twoFiberProduct.snd.{1, 0} π sourceV
    let intoNormalU := αU.φ ≫ normalFstU
    let qFst := TauCeti.Stack.twoFiberProduct.fst.{1, 0} qU hMap
    let qSnd := TauCeti.Stack.twoFiberProduct.snd.{1, 0} qU hMap
    let qComm := twoFibreProductComm.{0, 1} qU hMap
    let hGround := (whiskerLeftIso hMap baseOverU).symm ≪≫
      (associator hMap sourceU pX).symm ≪≫
      whiskerRightIso overXCell.symm pX ≪≫ baseOverV
    let qPull := BU.pullback hMap pV hGround
    let nPull := action.pullback sourceV pV baseOverV
    ∃ (lift : HodgeAtoms.Cones.EquivariantMorphism BV qPull)
      (αPull : HodgeAtoms.Cones.EquivariantMorphism qPull nPull)
      (gFst : lift.φ ≫ qFst ≅ g)
      (αFst : αPull.φ ≫ normalFstV ≅ qFst ≫ intoNormalU)
      (composite : HodgeAtoms.Cones.EquivariantMorphism BV nPull)
      (compEq : composite.φ = lift.φ ≫ αPull.φ)
      (geometricIso : HodgeAtoms.Cones.EquivariantIso composite βV),
    let compositeToChart := whiskerRightIso (eqToIso compEq) normalFstV ≪≫
      associator lift.φ αPull.φ normalFstV ≪≫
      whiskerLeftIso lift.φ αFst ≪≫ (associator lift.φ qFst intoNormalU).symm ≪≫
      whiskerRightIso gFst intoNormalU
    comparisonFrom = g ≫ intoNormalU ∧
    comparisonTo = βV.φ ≫ normalFstV ∧
    HEq comparison (compositeToChart.symm ≪≫ whiskerRightIso geometricIso.iso normalFstV) ∧
    (let chartUOverX := associator αU.φ normalFstU π ≪≫
       whiskerLeftIso αU.φ (twoFibreProductComm.{0, 1} π sourceU) ≪≫
       (associator αU.φ normalSndU sourceU).symm ≪≫
       whiskerRightIso αU.overX sourceU
     let throughChartU := whiskerRightIso αFst π ≪≫ associator qFst intoNormalU π ≪≫
       whiskerLeftIso qFst chartUOverX ≪≫ (associator qFst qU sourceU).symm ≪≫
       whiskerRightIso qComm sourceU ≪≫ associator qSnd hMap sourceU ≪≫
       whiskerLeftIso qSnd overXCell.symm
     let throughNormalV := associator αPull.φ normalFstV π ≪≫
       whiskerLeftIso αPull.φ (twoFibreProductComm.{0, 1} π sourceV) ≪≫
       (associator αPull.φ normalSndV sourceV).symm ≪≫
       whiskerRightIso αPull.overX sourceV
     throughChartU = throughNormalV) ∧
    -- Both pullbacks along maps out of V have their second projection to V.
    composite.overX =
      eqToIso (congrArg (fun φ => φ ≫ normalSndV) compEq) ≪≫
        associator lift.φ αPull.φ normalSndV ≪≫
        whiskerLeftIso lift.φ αPull.overX ≪≫ lift.overX ∧
    composite.zeroMod =
      whiskerLeftIso BV.zeroSection (eqToIso compEq) ≪≫
        (associator BV.zeroSection lift.φ αPull.φ).symm ≪≫
        whiskerRightIso lift.zeroMod αPull.φ ≪≫ αPull.zeroMod ∧
    -- Zero and scalar projection cells are those supplied by the pullback construction.
    let alphaComparisons := (action.pullbackComparisons sourceU pU baseOverU).choose_spec.2
    let betaComparisons := (action.pullbackComparisons sourceV pV baseOverV).choose_spec.2
    let qPullComparisons :=
      (BU.pullbackComparisons hMap pV hGround).choose_spec.2
    (let qZero := qPullComparisons.choose
     let nZero := alphaComparisons.choose
     let nZero' := betaComparisons.choose
     let αZero := (associator BU.zeroSection αU.φ normalFstU).symm ≪≫
       whiskerRightIso αU.zeroMod normalFstU ≪≫ nZero
     whiskerRightIso αPull.zeroMod normalFstV ≪≫ nZero' =
       associator qPull.zeroSection αPull.φ normalFstV ≪≫
       whiskerLeftIso qPull.zeroSection αFst ≪≫
       (associator qPull.zeroSection qFst intoNormalU).symm ≪≫
       whiskerRightIso qZero intoNormalU ≪≫
       associator hMap BU.zeroSection intoNormalU ≪≫
       whiskerLeftIso hMap αZero ≪≫ (associator hMap sourceU action.zeroSection).symm ≪≫
       whiskerRightIso overXCell.symm action.zeroSection) ∧
    (∀ (T : Scheme.{0}) (s : Γ(T, ⊤))
        (z : (TauCeti.Stack.twoFiberProduct.{1, 0} qU hMap).obj ⟨op T⟩),
      let C := (Pseudofunctor.StrongTrans.isoApp αFst ⟨op T⟩).hom.toNatTrans
      let qScalar := qPullComparisons.choose_spec.choose T s
      let nScalar := alphaComparisons.choose_spec.choose T s
      let nScalar' := betaComparisons.choose_spec.choose T s
      let first := (qFst.app ⟨op T⟩).toFunctor
      let αTest := (αU.φ.app ⟨op T⟩).toFunctor
      let αPullTest := (αPull.φ.app ⟨op T⟩).toFunctor
      (normalFstV.app ⟨op T⟩).toFunctor.map ((αPull.actMod T s).hom.app z) ≫
          nScalar'.hom.app (αPullTest.obj z) ≫ (action.m T s).map (C.app z) =
        C.app ((qPull.m T s).obj z) ≫
          (intoNormalU.app ⟨op T⟩).toFunctor.map (qScalar.hom.app z) ≫
          (normalFstU.app ⟨op T⟩).toFunctor.map ((αU.actMod T s).hom.app (first.obj z)) ≫
          nScalar.hom.app (αTest.obj (first.obj z))) ∧
    (∀ (T : Scheme.{0}) (s : Γ(T, ⊤)) (z : ZV.toSchPseudofunctor.obj ⟨op T⟩),
      let C := (Pseudofunctor.StrongTrans.isoApp
        (eqToIso compEq : composite.φ ≅ lift.φ ≫ αPull.φ) ⟨op T⟩).hom.toNatTrans
      (composite.actMod T s).hom.app z ≫ (nPull.m T s).map (C.app z) =
        C.app ((BV.m T s).obj z) ≫
          (αPull.φ.app ⟨op T⟩).toFunctor.map ((lift.actMod T s).hom.app z) ≫
          (αPull.actMod T s).hom.app ((lift.φ.app ⟨op T⟩).toFunctor.obj z)) ∧
    whiskerRightIso geometricIso.iso normalSndV ≪≫ βV.overX = composite.overX

/-- Predicate on the supplied quotient, model, and transition isomorphisms: they satisfy
the normal/Picard compatibility condition when, at every object, the normal-model image
of the modification induced by `geomComparison`, transported by `alphaTransportV`, is
the composite through `alphaTransportU`, `geomTransition`, `sliceTransport`, and the
inverse and forward comparison components. This is a condition on the data; it does not
assert that arbitrary transition isomorphisms satisfy it. -/
def normalPicardModificationAgrees
    {B D E : Type*} [Category* B] [Category* D] [Category* E]
    {ZU ZV N : SchPseudofunctor.{0}}
    {QU : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat} {QV L P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat}
    (g : ZV ⟶ ZU) (αU : ZU ⟶ N) (αV : ZV ⟶ N)
    (geomComparison : g ≫ αU ≅ αV) (localMap : QV ⟶ L)
    (pulledComparison : L ⟶ P) (cmpV : QV ⟶ P)
    (comparison : localMap ≫ pulledComparison ≅ cmpV)
    (quotientU : ZU.CoGrothendieck ⥤ QU.CoGrothendieck)
    (quotientV : ZV.CoGrothendieck ⥤ QV.CoGrothendieck)
    (normalModel : N.CoGrothendieck ⥤ E) (picardModel : QU.CoGrothendieck ⥤ E)
    (post : L.CoGrothendieck ⥤ QU.CoGrothendieck) (forgetSlice : P.CoGrothendieck ⥤ E)
    (alphaTransportU : Pseudofunctor.CoGrothendieck.map αU ⋙ normalModel ≅ quotientU ⋙ picardModel)
    (alphaTransportV : Pseudofunctor.CoGrothendieck.map αV ⋙ normalModel ≅
      quotientV ⋙ Pseudofunctor.CoGrothendieck.map cmpV ⋙ forgetSlice)
    (geomTransition : Pseudofunctor.CoGrothendieck.map g ⋙ quotientU ≅
      quotientV ⋙ Pseudofunctor.CoGrothendieck.map localMap ⋙ post)
    (sliceTransport : post ⋙ picardModel ≅
      Pseudofunctor.CoGrothendieck.map pulledComparison ⋙ forgetSlice) : Prop :=
  ∀ z : ZV.CoGrothendieck,
    let x := quotientV.obj z
    let y := (Pseudofunctor.CoGrothendieck.map localMap).obj x
    normalModel.map (totalModificationComponent geomComparison z).hom ≫ alphaTransportV.hom.app z =
      normalModel.map ((mapCompIso g αU).hom.app z) ≫
        alphaTransportU.hom.app ((Pseudofunctor.CoGrothendieck.map g).obj z) ≫
        picardModel.map (geomTransition.hom.app z) ≫ sliceTransport.hom.app y ≫
        forgetSlice.map ((mapCompIso localMap pulledComparison).inv.app x) ≫
        forgetSlice.map (totalModificationComponent comparison x).hom

/-- Coherence for chart changes `upper : chart' → chart`, `lower : chart'' → chart'`,
and `direct : chart'' → chart`. Each `NormalSheafChartChange` has a commuting
embedding square (`comm`) and a pasting equation over the target stack
(`coherent`) identifying the new chart's `overTarget` with the old one's via
the source and target cells. Write `h` and `b` for the chart and ambient maps
in the shared comparison data. Those cells have directions
`sourceCell : chart'.toSource ≅ HodgeAtoms.schemeStackMap h ≫ chart.toSource` and
`targetCell : HodgeAtoms.schemeStackMap b ≫ chart.toTarget ≅ chart'.toTarget`.
When the source and target cells of `direct` are the pastes of those of `lower`
and `upper` using `schemeMapComp` and the associators, coherence supplies the
composite cone-map equality and the comparison `g direct ≅ g lower ≫ g upper`.
The remaining equations identify the direct atlas transition with the pasted
lower and upper atlas transitions on the represented cone atlas, and identify
the direct geometric comparison with the pasted lower and upper comparisons
to `N`. -/
@[blueprint "HodgeAtoms.Stack.NormalChartComparisonCoherence"]
structure NormalChartComparisonCoherence {X S : StackInGroupoids.{0}} {N : SchPseudofunctor.{0}}
    (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (schemeMapComp : ∀ {V W Y : Scheme.{0}} (f : V ⟶ W) (g : W ⟶ Y),
      (show (schemeStack V).toSchPseudofunctor ⟶ (schemeStack Y).toSchPseudofunctor
        from HodgeAtoms.schemeStackMap (f ≫ g)) ≅
        HodgeAtoms.schemeStackMap f ≫ HodgeAtoms.schemeStackMap g)
    (Q : RelativeConeEmbeddingChart p → SchPseudofunctor.{0})
    (C : RelativeConeEmbeddingChart p → Scheme.{0})
    (atlas : ∀ chart, (schemeStack (C chart)).toSchPseudofunctor ⟶ Q chart)
    (g : ∀ {chart' chart}, NormalSheafChartChange p schemeMapComp chart' chart →
      (Q chart' ⟶ Q chart))
    (coneMap : ∀ {chart' chart}, NormalSheafChartChange p schemeMapComp chart' chart →
      (C chart' ⟶ C chart))
    (atlasTransition : ∀ {chart' chart} (k : NormalSheafChartChange p schemeMapComp chart' chart),
      atlas chart' ≫ g k ≅ HodgeAtoms.schemeStackMap (coneMap k) ≫ atlas chart)
    (intoNormal : ∀ chart, Q chart ⟶ N)
    (geometricComparison : ∀ {chart' chart} (k : NormalSheafChartChange p schemeMapComp chart' chart),
      g k ≫ intoNormal chart ≅ intoNormal chart') : Prop where
  coherence :
    let Chart := RelativeConeEmbeddingChart p
    let Change := NormalSheafChartChange p schemeMapComp
    let representedMap {V W : Scheme.{0}} (f : V ⟶ W) :
        (schemeStack V).toSchPseudofunctor ⟶ (schemeStack W).toSchPseudofunctor :=
      HodgeAtoms.schemeStackMap f
    ∀ (chart chart' chart'' : Chart) (upper : Change chart' chart)
        (lower : Change chart'' chart') (direct : Change chart'' chart)
        (hComp : direct.ambient.chartMap = lower.ambient.chartMap ≫ upper.ambient.chartMap)
        (bComp : direct.ambient.ambientMap = lower.ambient.ambientMap ≫ upper.ambient.ambientMap),
      direct.sourceCell ≪≫ whiskerRightIso
          (eqToIso (congrArg representedMap hComp) ≪≫
            schemeMapComp lower.ambient.chartMap upper.ambient.chartMap) chart.toSource =
        lower.sourceCell ≪≫
          whiskerLeftIso (representedMap lower.ambient.chartMap) upper.sourceCell ≪≫
          (associator (representedMap lower.ambient.chartMap)
            (representedMap upper.ambient.chartMap) chart.toSource).symm →
      direct.ambient.overTarget =
        whiskerRightIso
          (eqToIso (congrArg representedMap bComp) ≪≫
            schemeMapComp lower.ambient.ambientMap upper.ambient.ambientMap) chart.toTarget ≪≫
        associator (representedMap lower.ambient.ambientMap)
          (representedMap upper.ambient.ambientMap) chart.toTarget ≪≫
        whiskerLeftIso (representedMap lower.ambient.ambientMap) upper.ambient.overTarget ≪≫
        lower.ambient.overTarget →
      ∃ (coneComp : coneMap direct = coneMap lower ≫ coneMap upper)
        (gComp : g direct ≅ g lower ≫ g upper),
        (whiskerLeftIso (atlas chart'') gComp ≪≫
            (associator (atlas chart'') (g lower) (g upper)).symm ≪≫
            whiskerRightIso (atlasTransition lower) (g upper) ≪≫
            associator (representedMap (coneMap lower)) (atlas chart') (g upper) ≪≫
            whiskerLeftIso (representedMap (coneMap lower)) (atlasTransition upper) ≪≫
            (associator (representedMap (coneMap lower))
              (representedMap (coneMap upper)) (atlas chart)).symm =
          atlasTransition direct ≪≫ whiskerRightIso
            (eqToIso (congrArg representedMap coneComp) ≪≫
              schemeMapComp (coneMap lower) (coneMap upper))
            (atlas chart)) ∧
        geometricComparison direct =
          whiskerRightIso gComp (intoNormal chart) ≪≫
            associator (g lower) (g upper) (intoNormal chart) ≪≫
            whiskerLeftIso (g lower) (geometricComparison upper) ≪≫ geometricComparison lower
        ∧
        (∀ z : (Q chart'').CoGrothendieck,
          totalModificationComponent (geometricComparison direct) z =
            totalModificationComponent
              (whiskerRightIso gComp (intoNormal chart) ≪≫
                associator (g lower) (g upper) (intoNormal chart) ≪≫
                whiskerLeftIso (g lower) (geometricComparison upper) ≪≫
                geometricComparison lower) z)

-- Keep the dependent chart bindings in their elaborated form for kernel checking.

end HodgeAtoms.Stack
