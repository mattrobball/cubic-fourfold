module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.module_transport
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Module
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.slice_total_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.equivariant_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalPastedArrowsAgree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalPicardPathTransport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalPicardScalarIsoNatural
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalPicardScaledArrowFrom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalPullbackScalarComponent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalPullbackZeroComponent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalReindexedObject
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalRestrictedChartCellAgrees
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.transportedScalarSquareAgrees
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.NormalChangeSliceModel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.conormalQuotientPointModel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.conormalQuotientScalarModel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.conormalQuotientTransitionModel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalAtlasTransitionAgrees
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalChartQuotientUnitOnSections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.abelian_quotient_stack_public.exports
public import HodgeAtoms.Nodes.«def».picard_stack_scalar_compatible_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_functor
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Sites.CartesianClosed
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (mapCompIso)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack

attribute [local instance] HasDerivedCategory.standard

/-- Equality of two transported zero-section diagrams in the target total category. -/
def transportedZeroSquareAgrees {D : Type*} [Category* D]
    {a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁ e₀ e₁ : D}
    (a : a₀ ⟶ a₁) (b : b₀ ⟶ b₁)
    (c : c₀ ⟶ c₁) (d : d₀ ⟶ d₁) (e : e₀ ⟶ e₁) : Prop :=
  ∃ (ab : a₁ = b₀) (cd : c₁ = d₀) (de : d₁ = e₀),
    HEq (a ≫ eqToHom ab ≫ b)
      (c ≫ eqToHom cd ≫ d ≫ eqToHom de ≫ e)

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The total-category transport part of a chart change: `post`, `geomTransition`,
torsor-section pushforward agreement, `sliceTransport`, `normalPicardModificationAgrees`,
and equality of the transported scalar and zero diagrams for both `equivariantRoute`
and `equivariant'`. -/
def normalChartPairTotalTransport
    {Base U U' : Scheme.{0}}
    {X N : StackInGroupoids.{0}}
    {π : N.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {XtoBase : X.toSchPseudofunctor ⟶ (schemeStack Base).toSchPseudofunctor}
    (action : HodgeAtoms.Cones.PointedContractingA1Action X N π XtoBase)
    {C : Type 1} [SmallCategory C] {J : GrothendieckTopology C}
    {O : Sheaf J CommRingCat.{1}}
    {Pflat : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{1, 2}}
    (linearFlat : StructureSheafLinearPicardStack J O Pflat)
    (normalModel : N.toSchPseudofunctor.CoGrothendieck ⥤ Pflat.CoGrothendieck)
    (normalScalar : ∀ (z : N.toSchPseudofunctor.CoGrothendieck), Γ(z.base, ⊤) →
      O.obj.obj (op (normalModel.obj z).base))
    (normalScalarCmp : ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (s : Γ(z.base, ⊤)),
      let y := normalModel.obj z
      normalModel.obj ⟨z.base, (action.m z.base s).obj z.fiber⟩ ≅
        ⟨y.base, (linearFlat.scalar y.base (normalScalar z s)).obj y.fiber⟩)
    (normalZeroCmp : ∀ z : N.toSchPseudofunctor.CoGrothendieck,
      let y := normalModel.obj z
      letI := linearFlat.monoidal y.base
      normalModel.obj ⟨z.base, (action.zeroSection.app ⟨op z.base⟩).toFunctor.obj
          ((π.app ⟨op z.base⟩).toFunctor.obj z.fiber)⟩ ≅
        ⟨y.base, 𝟙_ (Pflat.obj ⟨op y.base⟩)⟩)
    {q q' : C} (k : q' ⟶ q)
    (h : U' ⟶ U)
    (source : (schemeStack U).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (source' : (schemeStack U').toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (ground : U ⟶ Base) (ground' : U' ⟶ Base)
    (baseOver : source ≫ XtoBase ≅ schemeStackMap ground)
    (baseOver' : source' ≫ XtoBase ≅ schemeStackMap ground')
    (testChart : Over q ⥤ Over U) (testChart' : Over q' ⥤ Over U')
    {E H : QuasicoherentSheaf U} (dQC : E ⟶ H)
    {E' H' : QuasicoherentSheaf U'} (dQC' : E' ⟶ H')
    (adDual : Arrow (Sheaf (J.over q) AddCommGrpCat.{1}))
    (adDual' : Arrow (Sheaf (J.over q') AddCommGrpCat.{1}))
    (pulledAdd : Arrow (Sheaf (J.over q') AddCommGrpCat.{1}))
    (transposeAdd : adDual' ⟶ pulledAdd)
    [∀ V : Over q, HasWeakSheafify ((J.over q).over V) (Type 1)]
    [∀ V : Over q, ((J.over q).over V).WEqualsLocallyBijective (Type 1)]
    [∀ V : Over q', HasWeakSheafify ((J.over q').over V) (Type 1)]
    [∀ V : Over q', ((J.over q').over V).WEqualsLocallyBijective (Type 1)] :
    let Oq := O.over q
    let Oq' := O.over q'
    let Qchart := abelianQuotientStack (J.over q) adDual.left adDual.right adDual.hom
    let Qchart' := abelianQuotientStack (J.over q') adDual'.left adDual'.right adDual'.hom
    let Qpull := abelianQuotientStack (J.over q') pulledAdd.left pulledAdd.right pulledAdd.hom
    let Pchart := (Over.forget q).op.toPseudofunctor.comp Pflat
    let Pchart' := (Over.forget q').op.toPseudofunctor.comp Pflat
    let ρ := (Over.map k).op.toPseudofunctor
    let Q := conormalTranslationQuotient dQC
    let Q' := conormalTranslationQuotient dQC'
    let normalFst := TauCeti.Stack.twoFiberProduct.fst.{1, 0} π source
    let normalFst' := TauCeti.Stack.twoFiberProduct.fst.{1, 0} π source'
    let forgetSlice : Pchart.CoGrothendieck ⥤ Pflat.CoGrothendieck :=
      sliceTotalComparison Pflat q ⋙ CostructuredArrow.proj (Pseudofunctor.CoGrothendieck.forget Pflat) q
    let forgetSlice' : Pchart'.CoGrothendieck ⥤ Pflat.CoGrothendieck :=
      sliceTotalComparison Pflat q' ⋙ CostructuredArrow.proj (Pseudofunctor.CoGrothendieck.forget Pflat) q'
    ∀ (localLinear : StructureSheafLinearPicardStack (J.over q) Oq Qchart)
      (localLinear' : StructureSheafLinearPicardStack (J.over q') Oq' Qchart')
      (restrictedLinear : StructureSheafLinearPicardStack (J.over q) Oq Pchart)
      (restrictedLinear' : StructureSheafLinearPicardStack (J.over q') Oq' Pchart')
      (_restrictedScalar : ∀ (V : Over q) (s : Oq.obj.obj (op V)),
        restrictedLinear.scalar V s ≅ linearFlat.scalar V.left s)
      (_restrictedScalar' : ∀ (V : Over q') (s : Oq'.obj.obj (op V)),
        restrictedLinear'.scalar V s ≅ linearFlat.scalar V.left s)
      (_restrictedZero' : ∀ (V : Over q'),
        letI := restrictedLinear'.monoidal V
        (𝟙_ (Pchart'.obj ⟨op V⟩)) ≅ (letI := linearFlat.monoidal V.left; 𝟙_ (Pflat.obj ⟨op V.left⟩)))
      (cmp : PicardStackMorphism Qchart Pchart
        (fun V => localLinear.monoidal V.as.unop) (fun V => restrictedLinear.monoidal V.as.unop)
        (fun V => localLinear.symmetric V.as.unop) (fun V => restrictedLinear.symmetric V.as.unop)
        (fun f => localLinear.restrictionMonoidal f) (fun f => restrictedLinear.restrictionMonoidal f))
      (cmp' : PicardStackMorphism Qchart' Pchart'
        (fun V => localLinear'.monoidal V.as.unop) (fun V => restrictedLinear'.monoidal V.as.unop)
        (fun V => localLinear'.symmetric V.as.unop) (fun V => restrictedLinear'.symmetric V.as.unop)
        (fun f => localLinear'.restrictionMonoidal f) (fun f => restrictedLinear'.restrictionMonoidal f))
      (_scalarCmp : PicardStackScalarCompatibility localLinear restrictedLinear cmp)
      (_scalarCmp' : PicardStackScalarCompatibility localLinear' restrictedLinear' cmp')
      (geometricQuotient : Q.X.toSchPseudofunctor.CoGrothendieck ≌ Qchart.CoGrothendieck)
      (geometricQuotient' : Q'.X.toSchPseudofunctor.CoGrothendieck ≌ Qchart'.CoGrothendieck)
      (_pointModel : conormalQuotientPointModel dQC adDual testChart geometricQuotient.functor)
      (_pointModel' : conormalQuotientPointModel dQC' adDual' testChart' geometricQuotient'.functor)
      (quotientAction : HodgeAtoms.Cones.PointedContractingA1Action
        (schemeStack U) Q.X Q.toBase (schemeStackMap ground))
      (quotientAction' : HodgeAtoms.Cones.PointedContractingA1Action
        (schemeStack U') Q'.X Q'.toBase (schemeStackMap ground'))
      (equivariant : HodgeAtoms.Cones.EquivariantMorphism quotientAction
        (action.pullback source (schemeStackMap ground) baseOver))
      (equivariant' : HodgeAtoms.Cones.EquivariantMorphism quotientAction'
        (action.pullback source' (schemeStackMap ground') baseOver'))
      (picardScalar : ∀ (z : Q.X.toSchPseudofunctor.CoGrothendieck), Γ(z.base, ⊤) →
        Oq.obj.obj (op (geometricQuotient.functor.obj z).base))
      (picardScalar' : ∀ (z : Q'.X.toSchPseudofunctor.CoGrothendieck), Γ(z.base, ⊤) →
        Oq'.obj.obj (op (geometricQuotient'.functor.obj z).base))
      (_quotientScalarCmp : ∀ (z : Q.X.toSchPseudofunctor.CoGrothendieck) (s : Γ(z.base, ⊤)),
        let y := geometricQuotient.functor.obj z
        geometricQuotient.functor.obj ⟨z.base, (quotientAction.m z.base s).obj z.fiber⟩ ≅
          ⟨y.base, (localLinear.scalar y.base (picardScalar z s)).obj y.fiber⟩)
      (_quotientScalarCmp' : ∀ (z : Q'.X.toSchPseudofunctor.CoGrothendieck) (s : Γ(z.base, ⊤)),
        let y := geometricQuotient'.functor.obj z
        geometricQuotient'.functor.obj ⟨z.base, (quotientAction'.m z.base s).obj z.fiber⟩ ≅
          ⟨y.base, (localLinear'.scalar y.base (picardScalar' z s)).obj y.fiber⟩)
      (_quotientZeroCmp' : ∀ (z : Q'.X.toSchPseudofunctor.CoGrothendieck),
        let y := geometricQuotient'.functor.obj z
        let unit := @MonoidalCategoryStruct.tensorUnit (Qchart'.obj ⟨op y.base⟩) _
          (localLinear'.monoidal y.base).toMonoidalCategoryStruct
        geometricQuotient'.functor.obj
            ⟨z.base, (quotientAction'.zeroSection.app ⟨op z.base⟩).toFunctor.obj
              ((Q'.toBase.app ⟨op z.base⟩).toFunctor.obj z.fiber)⟩ ≅
          ⟨y.base, unit⟩)
      (_alphaTransport :
        Pseudofunctor.CoGrothendieck.map (equivariant.φ ≫ normalFst) ⋙ normalModel ≅
          geometricQuotient.functor ⋙ (Pseudofunctor.CoGrothendieck.map cmp.toStrongTrans ⋙
            forgetSlice))
      (_alphaTransport' :
        Pseudofunctor.CoGrothendieck.map (equivariant'.φ ≫ normalFst') ⋙ normalModel ≅
          geometricQuotient'.functor ⋙ (Pseudofunctor.CoGrothendieck.map cmp'.toStrongTrans ⋙
            forgetSlice'))
      (g : Q'.X.toSchPseudofunctor ⟶ Q.X.toSchPseudofunctor)
      (coneMap : ((relativeSpecSymmetricAlgebraAddGrp U').obj (op E')).X.left ⟶
        ((relativeSpecSymmetricAlgebraAddGrp U).obj (op E)).X.left)
      (tangentMap : ((relativeSpecSymmetricAlgebraAddGrp U').obj (op H')).X.left ⟶
        ((relativeSpecSymmetricAlgebraAddGrp U).obj (op H)).X.left)
      (_geometricPush : conormalQuotientTransitionModel dQC dQC' h tangentMap coneMap g)
      (_transitionScalar : ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)),
        quotientAction'.m T s ⋙ (g.app ⟨op T⟩).toFunctor ≅
          (g.app ⟨op T⟩).toFunctor ⋙ quotientAction.m T s)
      (equivariantRoute : HodgeAtoms.Cones.EquivariantMorphism quotientAction'
        (action.pullback source' (schemeStackMap ground') baseOver'))
      (_routeProjection : equivariantRoute.φ ≫ normalFst' ≅ g ≫ (equivariant.φ ≫ normalFst))
      (_geometricComparison : g ≫ (equivariant.φ ≫ normalFst) ≅ equivariant'.φ ≫ normalFst')
      (changeSlice : Qpull ⟶ ρ.comp Qchart)
      (targetSlice : ρ.comp Pchart ⟶ Pchart')
      (transition : Qchart' ⟶ Qpull)
      (groupPullIso : pulledAdd.left.obj ≅ (Over.map k).op ⋙ adDual.left.obj)
      (conePullIso : pulledAdd.right.obj ≅ (Over.map k).op ⋙ adDual.right.obj)
      (_changeSliceModel : NormalChangeSliceModel k adDual.hom pulledAdd.hom
        groupPullIso conePullIso changeSlice)
      (_comparison : (transition ≫ changeSlice) ≫ (ρ.whiskerLeft cmp.toStrongTrans ≫ targetSlice) ≅
        cmp'.toStrongTrans)
      (_fScalar : ∀ (V : Over q') (s : Oq'.obj.obj (op V)),
        let W := (Over.map k).obj V
        let f := ((transition ≫ changeSlice).app ⟨op V⟩).toFunctor
        localLinear'.scalar V s ⋙ f ≅ f ⋙ localLinear.scalar W s)
      (_tScalar : ∀ (V : Over q') (s : Oq'.obj.obj (op V)),
        let W := (Over.map k).obj V
        let t := (targetSlice.app ⟨op V⟩).toFunctor
        restrictedLinear.scalar W s ⋙ t ≅ t ⋙ restrictedLinear'.scalar V s), Prop := by
  intro Oq Oq' Qchart Qchart' Qpull Pchart Pchart' ρ Q Q' normalFst normalFst'
    forgetSlice forgetSlice'
    localLinear localLinear' restrictedLinear restrictedLinear'
    restrictedScalar restrictedScalar' restrictedZero'
    cmp cmp' scalarCmp scalarCmp'
    geometricQuotient geometricQuotient' pointModel pointModel'
    quotientAction quotientAction' equivariant equivariant'
    picardScalar picardScalar' quotientScalarCmp quotientScalarCmp' quotientZeroCmp'
    alphaTransport alphaTransport'
    g coneMap tangentMap geometricPush transitionScalar
    equivariantRoute routeProjection geometricComparison
    changeSlice targetSlice transition _ _ changeSliceModel comparison fScalar tScalar
  letI := conormalTranslationGrpObjAdapter H
  letI := conormalTranslationAction dQC
  letI := conormalTranslationGrpObjAdapter H'
  letI := conormalTranslationAction dQC'
  let intoNormal := equivariant.φ ≫ normalFst
  let intoNormal' := equivariant'.φ ≫ normalFst'
  let picardModel := Pseudofunctor.CoGrothendieck.map cmp.toStrongTrans ⋙ forgetSlice
  let localMap := transition ≫ changeSlice
  let pulledComparison := ρ.whiskerLeft cmp.toStrongTrans ≫ targetSlice
  let path := localMap ≫ pulledComparison
  exact ∃ (post : (ρ.comp Qchart).CoGrothendieck ⥤ Qchart.CoGrothendieck)
    (postAt : ∀ z, post.obj z = normalReindexedObject (Over.map k) Qchart z)
    (geomTransition : Pseudofunctor.CoGrothendieck.map g ⋙ geometricQuotient.functor ≅
      geometricQuotient'.functor ⋙ Pseudofunctor.CoGrothendieck.map localMap ⋙ post),
    post ⋙ Pseudofunctor.CoGrothendieck.forget Qchart =
      Pseudofunctor.CoGrothendieck.forget (ρ.comp Qchart) ⋙ Over.map k ∧
    (∀ {z w} (u : z ⟶ w), HEq (post.map u).fiber u.fiber) ∧
    (∀ (z : Q'.X.toSchPseudofunctor.CoGrothendieck) (s : Γ(z.base, ⊤)),
      let T := z.base
      let Gmap := Pseudofunctor.CoGrothendieck.map g
      let x := geometricQuotient'.functor.obj z
      let V := x.base
      let σ := picardScalar' z s
      let zScalar : Q'.X.toSchPseudofunctor.CoGrothendieck :=
        ⟨T, (quotientAction'.m T s).obj z.fiber⟩
      let I := Pseudofunctor.CoGrothendieck.ι Q.X.toSchPseudofunctor T
      let Jρ := Pseudofunctor.CoGrothendieck.ι (ρ.comp Qchart) V
      let sCell := I.map ((transitionScalar T s).hom.app z.fiber)
      let y := (Pseudofunctor.CoGrothendieck.map localMap).obj x
      let e : geometricQuotient.functor.obj (Gmap.obj z) ⟶ post.obj y :=
        geomTransition.hom.app z
      let W := (Over.map k).obj V
      ∃ hW : (post.obj y).base = W,
      let σ₀ : Oq.obj.obj (op (post.obj y).base) :=
        cast (congrArg (fun K : Over q => (Oq.obj.obj (op K) : Type 1)) hW.symm) σ
      let xₛ : Qchart'.CoGrothendieck := ⟨V, (localLinear'.scalar V σ).obj x.fiber⟩
      let xGeom := geometricQuotient'.functor.obj zScalar
      let cMap : xGeom ⟶ xₛ := (quotientScalarCmp' z s).hom
      let Lmap := Pseudofunctor.CoGrothendieck.map localMap
      let c' := (Lmap ⋙ post).map cMap
      let u := (localMap.app ⟨op V⟩).toFunctor
      let yₛ : (ρ.comp Qchart).CoGrothendieck :=
        ⟨V, (localLinear.scalar W σ).obj (u.obj x.fiber)⟩
      let fCell : Lmap.obj xₛ ⟶ yₛ := Jρ.map ((fScalar V σ).hom.app x.fiber)
      let fCellPost : post.obj (Lmap.obj xₛ) ⟶ post.obj yₛ := post.map fCell
      let gz := Gmap.obj z
      let τ := picardScalar gz s
      let gCmp := (quotientScalarCmp gz s).hom
      let scaleCell := geometricQuotient.functor.map sCell
      ∃ eScalar : τ = Oq.obj.map e.base.op σ₀,
      let sMap := normalPicardScaledArrowFrom (P := Qchart)
        (O := Oq) localLinear e σ₀ τ eScalar
      normalPastedArrowsAgree (D := Qchart.CoGrothendieck)
        (geomTransition.hom.app zScalar) c' fCellPost
        scaleCell gCmp sMap) ∧
    (∀ z : Q'.X.toSchPseudofunctor.CoGrothendieck,
      let Gmap := Pseudofunctor.CoGrothendieck.map g
      let x := geometricQuotient'.functor.obj z
      let y := (Pseudofunctor.CoGrothendieck.map localMap).obj x
      let V := x.base
      let y₀ := normalReindexedObject (Over.map k) Qchart y
      let y₁ := geometricQuotient.functor.obj (Gmap.obj z)
      let e₀ : y₀ ⟶ y₁ := eqToHom (postAt y).symm ≫ geomTransition.inv.app z
      ∃ siteEq : (Over.map k).obj V = y₀.base,
      let testsOnTarget : Over V ⥤ Over ((Over.map k).obj V) := Over.post (Over.map k)
      let testChange : Over V ⥤ Over y₀.base :=
        testsOnTarget ⋙ Over.map (eqToHom siteEq)
      let resV := (J.over q').overPullback AddCommGrpCat.{1} V
      let φ := resV.map transposeAdd.left
      let mapUnit := x.fiber.torsor.toMap
        ((abelianSheafToGrpSheaf ((J.over q').over V)).map φ)
      let pushedX := (QuotientObject.pushforward (resV.map transposeAdd.left)
        (resV.map transposeAdd.right)
        (resV.map_commSq (CommSq.mk transposeAdd.w.symm)).w).obj x.fiber
      normalChartQuotientUnitOnSections
        (tests' := testChart') (tests := testChart)
        (geom' := conormalQuotientTotal dQC') (geom := conormalQuotientTotal dQC)
        (picard' := geometricQuotient'.functor) (picard := geometricQuotient.functor)
        pointModel' pointModel z (Gmap.obj z) (geometricPush.unit z)
        e₀ testChange
        (Section := fun W => ((changeSlice.app ⟨op V⟩).toFunctor.obj pushedX).torsor.sheaf.obj.obj
          (op (testsOnTarget.obj W)))
        (fun W ζ =>
          (changeSliceModel.sections V pushedX).hom.app (op W) (mapUnit.hom.app (op W) ζ))) ∧
    ∃ (targetAt : ∀ V : Over q', (targetSlice.app ⟨op V⟩).toFunctor = 𝟭 _)
      (sliceTransport : post ⋙ picardModel ≅
        Pseudofunctor.CoGrothendieck.map pulledComparison ⋙ forgetSlice'),
    (∀ (V : Over q') (s : Oq'.obj.obj (op V)),
      let W := (Over.map k).obj V
      let a₀ := restrictedLinear.scalar W s
      let b₀ := restrictedLinear'.scalar V s
      let t := eqToIso (targetAt V)
      tScalar V s =
        Functor.isoWhiskerLeft a₀ t ≪≫ Functor.rightUnitor a₀ ≪≫
          restrictedScalar W s ≪≫ (restrictedScalar' V s).symm ≪≫
          (Functor.leftUnitor b₀).symm ≪≫ Functor.isoWhiskerRight t.symm b₀) ∧
    (∀ z,
      let V := z.base
      let x := (cmp.toStrongTrans.app ⟨op ((Over.map k).obj V)⟩).toFunctor.obj z.fiber
      HEq (sliceTransport.hom.app z)
        ((Pseudofunctor.CoGrothendieck.ι Pflat V.left).map ((eqToIso (targetAt V)).inv.app x))) ∧
    (∀ z : Q'.X.toSchPseudofunctor.CoGrothendieck,
      let x := geometricQuotient'.functor.obj z
      let y := (Pseudofunctor.CoGrothendieck.map localMap).obj x
      normalModel.map (totalModificationComponent geometricComparison z).hom ≫
          alphaTransport'.hom.app z =
        normalModel.map ((mapCompIso g intoNormal).hom.app z) ≫
          alphaTransport.hom.app ((Pseudofunctor.CoGrothendieck.map g).obj z) ≫
          picardModel.map (geomTransition.hom.app z) ≫ sliceTransport.hom.app y ≫
          forgetSlice'.map ((mapCompIso localMap pulledComparison).inv.app x) ≫
          forgetSlice'.map (totalModificationComponent comparison x).hom) ∧
    (∀ (z : Q'.X.toSchPseudofunctor.CoGrothendieck) (s : Γ(z.base, ⊤)),
      let zScalar : Q'.X.toSchPseudofunctor.CoGrothendieck :=
        ⟨z.base, (quotientAction'.m z.base s).obj z.fiber⟩
      let x := geometricQuotient'.functor.obj z
      let V := x.base
      let W := (Over.map k).obj V
      let σ := picardScalar' z s
      let pathMap := Pseudofunctor.CoGrothendieck.map path
      let resultMap := Pseudofunctor.CoGrothendieck.map cmp'.toStrongTrans
      let route := equivariantRoute.φ ≫ normalFst'
      let pathTransport (w : Q'.X.toSchPseudofunctor.CoGrothendieck) :=
        normalPicardPathTransport
          (B := Over q) (D := Over q') (E := Pflat.CoGrothendieck)
          (ZU := Q.X.toSchPseudofunctor) (ZV := Q'.X.toSchPseudofunctor)
          (N := N.toSchPseudofunctor) (QU := Qchart) (QV := Qchart')
          (L := ρ.comp Qchart) (P := Pchart')
          (g := g) (αU := intoNormal) (route := route)
          (localMap := localMap) (pulledComparison := pulledComparison)
          normalModel picardModel forgetSlice' routeProjection
          alphaTransport geomTransition sliceTransport w
      let n₀ := (Pseudofunctor.CoGrothendieck.map route).obj z
      let n₁ := (Pseudofunctor.CoGrothendieck.map intoNormal').obj z
      let f := (localMap.app ⟨op V⟩).toFunctor
      let gC := (cmp.toStrongTrans.app ⟨op W⟩).toFunctor
      let t := (targetSlice.app ⟨op V⟩).toFunctor
      let I := Pseudofunctor.CoGrothendieck.ι Pchart' V
      let Iflat := Pseudofunctor.CoGrothendieck.ι Pflat V.left
      let m₀ := t.map (gC.map ((fScalar V σ).hom.app x.fiber)) ≫
        t.map ((scalarCmp.scalarIso W σ).hom.app (f.obj x.fiber)) ≫
        (tScalar V σ).hom.app (gC.obj (f.obj x.fiber))
      let m₁ := (scalarCmp'.scalarIso V σ).hom.app x.fiber
      let c₀ := Iflat.map ((restrictedScalar' V σ).hom.app (pathMap.obj x).fiber)
      let c₁ := Iflat.map ((restrictedScalar' V σ).hom.app (resultMap.obj x).fiber)
      let e₀ := (pathTransport z).hom
      let e₁ := alphaTransport'.hom.app z
      ∃ (h₀ : normalScalar n₀ s = O.obj.map e₀.base.op σ)
        (h₁ : normalScalar n₁ s = O.obj.map e₁.base.op σ),
      let scaled₀ := normalPicardScaledArrowFrom linearFlat e₀ σ (normalScalar n₀ s) h₀
      let scaled₁ := normalPicardScaledArrowFrom linearFlat e₁ σ (normalScalar n₁ s) h₁
      transportedScalarSquareAgrees (D := Pflat.CoGrothendieck)
        (normalModel.map (normalPullbackScalarComponent action source'
          (schemeStackMap ground') baseOver' equivariantRoute z s))
        (normalScalarCmp n₀ s).hom scaled₀ (pathTransport zScalar).hom
        (forgetSlice'.map (pathMap.map (quotientScalarCmp' z s).hom))
        (forgetSlice'.map (I.map m₀)) c₀ ∧
      transportedScalarSquareAgrees (D := Pflat.CoGrothendieck)
        (normalModel.map (normalPullbackScalarComponent action source'
          (schemeStackMap ground') baseOver' equivariant' z s))
        (normalScalarCmp n₁ s).hom scaled₁ (alphaTransport'.hom.app zScalar)
        (forgetSlice'.map (resultMap.map (quotientScalarCmp' z s).hom))
        (forgetSlice'.map (I.map m₁)) c₁) ∧
    (∀ (z : Q'.X.toSchPseudofunctor.CoGrothendieck),
      let zZero : Q'.X.toSchPseudofunctor.CoGrothendieck :=
        ⟨z.base, (quotientAction'.zeroSection.app ⟨op z.base⟩).toFunctor.obj
          ((Q'.toBase.app ⟨op z.base⟩).toFunctor.obj z.fiber)⟩
      let x := geometricQuotient'.functor.obj z
      let V := x.base
      let pathMap := Pseudofunctor.CoGrothendieck.map path
      let resultMap := Pseudofunctor.CoGrothendieck.map cmp'.toStrongTrans
      let route := equivariantRoute.φ ≫ normalFst'
      let pathTransport (w : Q'.X.toSchPseudofunctor.CoGrothendieck) :=
        normalPicardPathTransport
          (B := Over q) (D := Over q') (E := Pflat.CoGrothendieck)
          (ZU := Q.X.toSchPseudofunctor) (ZV := Q'.X.toSchPseudofunctor)
          (N := N.toSchPseudofunctor) (QU := Qchart) (QV := Qchart')
          (L := ρ.comp Qchart) (P := Pchart')
          (g := g) (αU := intoNormal) (route := route)
          (localMap := localMap) (pulledComparison := pulledComparison)
          normalModel picardModel forgetSlice' routeProjection
          alphaTransport geomTransition sliceTransport w
      let n₀ := (Pseudofunctor.CoGrothendieck.map route).obj z
      let n₁ := (Pseudofunctor.CoGrothendieck.map intoNormal').obj z
      let I := Pseudofunctor.CoGrothendieck.ι Pchart' V
      let Iflat := Pseudofunctor.CoGrothendieck.ι Pflat V.left
      let unitQ := @MonoidalCategoryStruct.tensorUnit (Qchart'.obj ⟨op V⟩) _
        (localLinear'.monoidal V).toMonoidalCategoryStruct
      let u₁ := @Functor.OplaxMonoidal.η _ _ (localLinear'.monoidal V) _ _
        (restrictedLinear'.monoidal V) (cmp'.toStrongTrans.app ⟨op V⟩).toFunctor
        (cmp'.braided ⟨op V⟩).toMonoidal.toOplaxMonoidal
      let u₀ := (Pseudofunctor.StrongTrans.isoApp comparison ⟨op V⟩).hom.toNatTrans.app unitQ ≫ u₁
      transportedZeroSquareAgrees (D := Pflat.CoGrothendieck)
        (normalModel.map (normalPullbackZeroComponent action source'
          (schemeStackMap ground') baseOver' equivariantRoute z))
        (normalZeroCmp n₀).hom
        (pathTransport zZero).hom
        (forgetSlice'.map (pathMap.map (quotientZeroCmp' z).hom ≫ I.map u₀))
        (Iflat.map (restrictedZero' V).hom) ∧
      transportedZeroSquareAgrees (D := Pflat.CoGrothendieck)
        (normalModel.map (normalPullbackZeroComponent action source'
          (schemeStackMap ground') baseOver' equivariant' z))
        (normalZeroCmp n₁).hom
        (alphaTransport'.hom.app zZero)
        (forgetSlice'.map (resultMap.map (quotientZeroCmp' z).hom ≫ I.map u₁))
        (Iflat.map (restrictedZero' V).hom))

set_option backward.isDefEq.respectTransparency false in
/-- The equivariant coherence laws for a composable triple of chart changes sharing
the same comparison `gComp : gDirect ≅ gLower ≫ gUpper`. -/
def normalTripleEquivariantCoherence
    {Base U₀ U₁ U₂ T₀ T₁ T₂ : Scheme.{0}}
    {X N : StackInGroupoids.{0}}
    {π : N.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {XtoBase : X.toSchPseudofunctor ⟶ (schemeStack Base).toSchPseudofunctor}
    (action : HodgeAtoms.Cones.PointedContractingA1Action X N π XtoBase)
    (schemeMapComp : ∀ {V W Y : Scheme.{0}} (f : V ⟶ W) (g : W ⟶ Y),
      (show (schemeStack V).toSchPseudofunctor ⟶ (schemeStack Y).toSchPseudofunctor
        from HodgeAtoms.schemeStackMap (f ≫ g)) ≅
        HodgeAtoms.schemeStackMap f ≫ HodgeAtoms.schemeStackMap g)
    (source₀ : (schemeStack U₀).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (source₁ : (schemeStack U₁).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (source₂ : (schemeStack U₂).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (ground₀ : U₀ ⟶ Base) (ground₁ : U₁ ⟶ Base) (ground₂ : U₂ ⟶ Base)
    (baseOver₀ : source₀ ≫ XtoBase ≅ schemeStackMap ground₀)
    (baseOver₁ : source₁ ≫ XtoBase ≅ schemeStackMap ground₁)
    (baseOver₂ : source₂ ≫ XtoBase ≅ schemeStackMap ground₂)
    (hUpper : U₁ ⟶ U₀) (hLower : U₂ ⟶ U₁) (hDirect : U₂ ⟶ U₀)
    (hComp : hDirect = hLower ≫ hUpper)
    (lowerSourceCell : source₂ ≅ schemeStackMap hLower ≫ source₁)
    (Q₀ : StackOver U₀) (Q₁ : StackOver U₁) (Q₂ : StackOver U₂)
    (act₀ : HodgeAtoms.Cones.PointedContractingA1Action (schemeStack U₀) Q₀.X Q₀.toBase
      (schemeStackMap ground₀))
    (act₁ : HodgeAtoms.Cones.PointedContractingA1Action (schemeStack U₁) Q₁.X Q₁.toBase
      (schemeStackMap ground₁))
    (act₂ : HodgeAtoms.Cones.PointedContractingA1Action (schemeStack U₂) Q₂.X Q₂.toBase
      (schemeStackMap ground₂))
    (eq₀ : HodgeAtoms.Cones.EquivariantMorphism act₀
      (action.pullback source₀ (schemeStackMap ground₀) baseOver₀))
    (eq₁ : HodgeAtoms.Cones.EquivariantMorphism act₁
      (action.pullback source₁ (schemeStackMap ground₁) baseOver₁))
    (eq₂ : HodgeAtoms.Cones.EquivariantMorphism act₂
      (action.pullback source₂ (schemeStackMap ground₂) baseOver₂))
    (gUpper : Q₁.X.toSchPseudofunctor ⟶ Q₀.X.toSchPseudofunctor)
    (gLower : Q₂.X.toSchPseudofunctor ⟶ Q₁.X.toSchPseudofunctor)
    (gDirect : Q₂.X.toSchPseudofunctor ⟶ Q₀.X.toSchPseudofunctor)
    (gComp : gDirect ≅ gLower ≫ gUpper)
    (tanUpper : T₁ ⟶ T₀) (tanLower : T₂ ⟶ T₁) (tanDirect : T₂ ⟶ T₀)
    (zeroUpper : act₁.zeroSection ≫ gUpper ≅ schemeStackMap hUpper ≫ act₀.zeroSection)
    (zeroLower : act₂.zeroSection ≫ gLower ≅ schemeStackMap hLower ≫ act₁.zeroSection)
    (zeroDirect : act₂.zeroSection ≫ gDirect ≅ schemeStackMap hDirect ≫ act₀.zeroSection)
    (scUpper : ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)),
      act₁.m T s ⋙ (gUpper.app ⟨op T⟩).toFunctor ≅ (gUpper.app ⟨op T⟩).toFunctor ⋙ act₀.m T s)
    (scLower : ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)),
      act₂.m T s ⋙ (gLower.app ⟨op T⟩).toFunctor ≅ (gLower.app ⟨op T⟩).toFunctor ⋙ act₁.m T s)
    (scDirect : ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)),
      act₂.m T s ⋙ (gDirect.app ⟨op T⟩).toFunctor ≅ (gDirect.app ⟨op T⟩).toFunctor ⋙ act₀.m T s)
    (routeUpper : HodgeAtoms.Cones.EquivariantMorphism act₁
      (action.pullback source₁ (schemeStackMap ground₁) baseOver₁))
    (routeLower : HodgeAtoms.Cones.EquivariantMorphism act₂
      (action.pullback source₂ (schemeStackMap ground₂) baseOver₂))
    (routeDirect : HodgeAtoms.Cones.EquivariantMorphism act₂
      (action.pullback source₂ (schemeStackMap ground₂) baseOver₂))
    (cellUpper : HodgeAtoms.Cones.EquivariantIso routeUpper eq₁)
    (cellLower : HodgeAtoms.Cones.EquivariantIso routeLower eq₂)
    (cellDirect : HodgeAtoms.Cones.EquivariantIso routeDirect eq₂)
    (projUpper : routeUpper.φ ≫ TauCeti.Stack.twoFiberProduct.fst.{1, 0} π source₁ ≅
      gUpper ≫ (eq₀.φ ≫ TauCeti.Stack.twoFiberProduct.fst.{1, 0} π source₀))
    (projLower : routeLower.φ ≫ TauCeti.Stack.twoFiberProduct.fst.{1, 0} π source₂ ≅
      gLower ≫ (eq₁.φ ≫ TauCeti.Stack.twoFiberProduct.fst.{1, 0} π source₁))
    (projDirect : routeDirect.φ ≫ TauCeti.Stack.twoFiberProduct.fst.{1, 0} π source₂ ≅
      gDirect ≫ (eq₀.φ ≫ TauCeti.Stack.twoFiberProduct.fst.{1, 0} π source₀)) : Prop :=
  let hMapL : (schemeStack U₂).toSchPseudofunctor ⟶ (schemeStack U₁).toSchPseudofunctor :=
    schemeStackMap hLower
  let hMapU : (schemeStack U₁).toSchPseudofunctor ⟶ (schemeStack U₀).toSchPseudofunctor :=
    schemeStackMap hUpper
  let into₀ := eq₀.φ ≫ TauCeti.Stack.twoFiberProduct.fst.{1, 0} π source₀
  tanDirect = tanLower ≫ tanUpper ∧
  (whiskerLeftIso act₂.zeroSection gComp ≪≫
      (associator act₂.zeroSection gLower gUpper).symm ≪≫
      whiskerRightIso zeroLower gUpper ≪≫ associator hMapL act₁.zeroSection gUpper ≪≫
      whiskerLeftIso hMapL zeroUpper ≪≫ (associator hMapL hMapU act₀.zeroSection).symm =
    zeroDirect ≪≫
      whiskerRightIso
        (eqToIso (congrArg (fun f : U₂ ⟶ U₀ =>
            (show (schemeStack U₂).toSchPseudofunctor ⟶ (schemeStack U₀).toSchPseudofunctor from
              schemeStackMap f)) hComp) ≪≫
          schemeMapComp hLower hUpper) act₀.zeroSection) ∧
  normalRestrictedChartCellAgrees action source₂ source₁
    (schemeStackMap ground₂) (schemeStackMap ground₁) baseOver₂ baseOver₁
    hMapL lowerSourceCell gLower cellDirect.iso cellLower.iso cellUpper.iso
    (projDirect ≪≫ whiskerRightIso gComp into₀ ≪≫
      associator gLower gUpper into₀ ≪≫ whiskerLeftIso gLower projUpper.symm)
    projLower ∧
  (∀ (T : Scheme.{0}) (s : Γ(T, ⊤)) (z : Q₂.X.toSchPseudofunctor.obj ⟨op T⟩),
    let comp := (Pseudofunctor.StrongTrans.isoApp gComp ⟨op T⟩).hom.toNatTrans
    let lowerTest := (gLower.app ⟨op T⟩).toFunctor
    let upperTest := (gUpper.app ⟨op T⟩).toFunctor
    (scDirect T s).hom.app z ≫ (act₀.m T s).map (comp.app z) =
      comp.app ((act₂.m T s).obj z) ≫
        upperTest.map ((scLower T s).hom.app z) ≫
        (scUpper T s).hom.app (lowerTest.obj z))

set_option backward.isDefEq.respectTransparency false in
/-- The torsor-pushforward unit coherence law for a composable triple of chart changes
sharing `gComp : gDirect ≅ gLower ≫ gUpper`. -/
def normalTriplePushforwardCoherence
    {U₀ U₁ U₂ : Scheme.{0}}
    (hUpper : U₁ ⟶ U₀) (hLower : U₂ ⟶ U₁) (hDirect : U₂ ⟶ U₀)
    {E₀ H₀ : QuasicoherentSheaf U₀} (d₀ : E₀ ⟶ H₀)
    {E₁ H₁ : QuasicoherentSheaf U₁} (d₁ : E₁ ⟶ H₁)
    {E₂ H₂ : QuasicoherentSheaf U₂} (d₂ : E₂ ⟶ H₂)
    (gUpper : (conormalTranslationQuotient d₁).X.toSchPseudofunctor ⟶
      (conormalTranslationQuotient d₀).X.toSchPseudofunctor)
    (gLower : (conormalTranslationQuotient d₂).X.toSchPseudofunctor ⟶
      (conormalTranslationQuotient d₁).X.toSchPseudofunctor)
    (gDirect : (conormalTranslationQuotient d₂).X.toSchPseudofunctor ⟶
      (conormalTranslationQuotient d₀).X.toSchPseudofunctor)
    (gComp : gDirect ≅ gLower ≫ gUpper)
    (coneUpper : ((relativeSpecSymmetricAlgebraAddGrp U₁).obj (op E₁)).X.left ⟶
      ((relativeSpecSymmetricAlgebraAddGrp U₀).obj (op E₀)).X.left)
    (coneLower : ((relativeSpecSymmetricAlgebraAddGrp U₂).obj (op E₂)).X.left ⟶
      ((relativeSpecSymmetricAlgebraAddGrp U₁).obj (op E₁)).X.left)
    (coneDirect : ((relativeSpecSymmetricAlgebraAddGrp U₂).obj (op E₂)).X.left ⟶
      ((relativeSpecSymmetricAlgebraAddGrp U₀).obj (op E₀)).X.left)
    (tanUpper : ((relativeSpecSymmetricAlgebraAddGrp U₁).obj (op H₁)).X.left ⟶
      ((relativeSpecSymmetricAlgebraAddGrp U₀).obj (op H₀)).X.left)
    (tanLower : ((relativeSpecSymmetricAlgebraAddGrp U₂).obj (op H₂)).X.left ⟶
      ((relativeSpecSymmetricAlgebraAddGrp U₁).obj (op H₁)).X.left)
    (tanDirect : ((relativeSpecSymmetricAlgebraAddGrp U₂).obj (op H₂)).X.left ⟶
      ((relativeSpecSymmetricAlgebraAddGrp U₀).obj (op H₀)).X.left)
    (pushUpper : conormalQuotientTransitionModel d₀ d₁ hUpper tanUpper coneUpper gUpper)
    (pushLower : conormalQuotientTransitionModel d₁ d₂ hLower tanLower coneLower gLower)
    (pushDirect : conormalQuotientTransitionModel d₀ d₂ hDirect tanDirect coneDirect gDirect) :
    Prop :=
  letI := conormalTranslationGrpObjAdapter H₀
  letI := conormalTranslationAction d₀
  letI := conormalTranslationGrpObjAdapter H₁
  letI := conormalTranslationAction d₁
  letI := conormalTranslationGrpObjAdapter H₂
  letI := conormalTranslationAction d₂
  ∀ z : (conormalTranslationQuotient d₂).X.toSchPseudofunctor.CoGrothendieck,
    let e := totalModificationComponent gComp z ≪≫ (mapCompIso gLower gUpper).app z
    pushDirect.unit z ≫
        (normalQuotientCarrierMap ((conormalQuotientTotal d₀).map e.hom)).left =
      pushLower.unit z ≫ pushUpper.unit ((Pseudofunctor.CoGrothendieck.map gLower).obj z)

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The slice-level module, quotient, spectrum, atlas, and total transport equations
between two charts for a given quasicoherent transition arrow `onQC`.
The quotient scalar and zero comparisons are isomorphisms in the contravariant
Grothendieck constructions of the abelian quotient stacks. The scalar intertwining
isomorphisms of the local comparison are given on each fiber, and point-model
compatibility uses the forward components of the pullback isomorphisms. -/
def normalChartPairSliceTransport
    {Base U U' : Scheme.{0}}
    {X N : StackInGroupoids.{0}}
    {π : N.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {XtoBase : X.toSchPseudofunctor ⟶ (schemeStack Base).toSchPseudofunctor}
    (action : HodgeAtoms.Cones.PointedContractingA1Action X N π XtoBase)
    {C : Type 1} [SmallCategory C] {J : GrothendieckTopology C}
    {O : Sheaf J CommRingCat.{1}}
    {Pflat : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{1, 2}}
    (linearFlat : StructureSheafLinearPicardStack J O Pflat)
    (normalModel : N.toSchPseudofunctor.CoGrothendieck ⥤ Pflat.CoGrothendieck)
    (normalScalar : ∀ (z : N.toSchPseudofunctor.CoGrothendieck), Γ(z.base, ⊤) →
      O.obj.obj (op (normalModel.obj z).base))
    (normalScalarCmp : ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (s : Γ(z.base, ⊤)),
      let y := normalModel.obj z
      normalModel.obj ⟨z.base, (action.m z.base s).obj z.fiber⟩ ≅
        ⟨y.base, (linearFlat.scalar y.base (normalScalar z s)).obj y.fiber⟩)
    (normalZeroCmp : ∀ z : N.toSchPseudofunctor.CoGrothendieck,
      let y := normalModel.obj z
      letI := linearFlat.monoidal y.base
      normalModel.obj ⟨z.base, (action.zeroSection.app ⟨op z.base⟩).toFunctor.obj
          ((π.app ⟨op z.base⟩).toFunctor.obj z.fiber)⟩ ≅
        ⟨y.base, 𝟙_ (Pflat.obj ⟨op y.base⟩)⟩)
    {q q' : C} (k : q' ⟶ q) (h : U' ⟶ U)
    (source : (schemeStack U).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (source' : (schemeStack U').toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (ground : U ⟶ Base) (ground' : U' ⟶ Base)
    (baseOver : source ≫ XtoBase ≅ schemeStackMap ground)
    (baseOver' : source' ≫ XtoBase ≅ schemeStackMap ground')
    (testChart : Over q ⥤ Over U) (testChart' : Over q' ⥤ Over U')
    {E H : QuasicoherentSheaf U} (dQC : E ⟶ H)
    {E' H' : QuasicoherentSheaf U'} (dQC' : E' ⟶ H')
    (onQC : (QuasicoherentSheaf.pullback h).mapArrow.obj (Arrow.mk dQC) ⟶ Arrow.mk dQC')
    (toFlat : QuasicoherentSheaf U ⥤ SheafOfModules.{1} (ringCatSheaf (O.over q)))
    (toFlat' : QuasicoherentSheaf U' ⥤ SheafOfModules.{1} (ringCatSheaf (O.over q')))
    (dualFun : (SheafOfModules.{1} (ringCatSheaf (O.over q)))ᵒᵖ ⥤
      SheafOfModules.{1} (ringCatSheaf (O.over q)))
    (dualFun' : (SheafOfModules.{1} (ringCatSheaf (O.over q')))ᵒᵖ ⥤
      SheafOfModules.{1} (ringCatSheaf (O.over q')))
    (dualOn : Arrow (SheafOfModules.{1} (ringCatSheaf (O.over q))))
    (dualOn' : Arrow (SheafOfModules.{1} (ringCatSheaf (O.over q'))))
    [∀ V : Over q, HasWeakSheafify ((J.over q).over V) (Type 1)]
    [∀ V : Over q, ((J.over q).over V).WEqualsLocallyBijective (Type 1)]
    [∀ V : Over q', HasWeakSheafify ((J.over q').over V) (Type 1)]
    [∀ V : Over q', ((J.over q').over V).WEqualsLocallyBijective (Type 1)]
    [(J.over q).HasSheafCompose (forget₂ CommRingCat.{1} RingCat.{1})]
    [(J.over q').HasSheafCompose (forget₂ CommRingCat.{1} RingCat.{1})]
    (localLinear : StructureSheafLinearPicardStack (J.over q) (O.over q)
      (abelianQuotientStack (J.over q)
        ((SheafOfModules.toSheaf (ringCatSheaf (O.over q))).mapArrow.obj dualOn).left
        ((SheafOfModules.toSheaf (ringCatSheaf (O.over q))).mapArrow.obj dualOn).right
        ((SheafOfModules.toSheaf (ringCatSheaf (O.over q))).mapArrow.obj dualOn).hom))
    (localLinear' : StructureSheafLinearPicardStack (J.over q') (O.over q')
      (abelianQuotientStack (J.over q')
        ((SheafOfModules.toSheaf (ringCatSheaf (O.over q'))).mapArrow.obj dualOn').left
        ((SheafOfModules.toSheaf (ringCatSheaf (O.over q'))).mapArrow.obj dualOn').right
        ((SheafOfModules.toSheaf (ringCatSheaf (O.over q'))).mapArrow.obj dualOn').hom))
    (restrictedLinear : StructureSheafLinearPicardStack (J.over q) (O.over q)
      ((Over.forget q).op.toPseudofunctor.comp Pflat))
    (restrictedLinear' : StructureSheafLinearPicardStack (J.over q') (O.over q')
      ((Over.forget q').op.toPseudofunctor.comp Pflat))
    (restrictedScalar : ∀ (V : Over q) (s : (O.over q).obj.obj (op V)),
      restrictedLinear.scalar V s ≅ linearFlat.scalar V.left s)
    (restrictedScalar' : ∀ (V : Over q') (s : (O.over q').obj.obj (op V)),
      restrictedLinear'.scalar V s ≅ linearFlat.scalar V.left s)
    (restrictedZero' : ∀ (V : Over q'),
      @MonoidalCategoryStruct.tensorUnit
          (((Over.forget q').op.toPseudofunctor.comp Pflat).obj ⟨op V⟩) _
          (restrictedLinear'.monoidal V).toMonoidalCategoryStruct ≅
        @MonoidalCategoryStruct.tensorUnit (Pflat.obj ⟨op V.left⟩) _
          (linearFlat.monoidal V.left).toMonoidalCategoryStruct)
    (cmp : PicardStackMorphism
      (abelianQuotientStack (J.over q)
        ((SheafOfModules.toSheaf (ringCatSheaf (O.over q))).mapArrow.obj dualOn).left
        ((SheafOfModules.toSheaf (ringCatSheaf (O.over q))).mapArrow.obj dualOn).right
        ((SheafOfModules.toSheaf (ringCatSheaf (O.over q))).mapArrow.obj dualOn).hom)
      ((Over.forget q).op.toPseudofunctor.comp Pflat)
      (fun V => localLinear.monoidal V.as.unop) (fun V => restrictedLinear.monoidal V.as.unop)
      (fun V => localLinear.symmetric V.as.unop) (fun V => restrictedLinear.symmetric V.as.unop)
      (fun f => localLinear.restrictionMonoidal f) (fun f => restrictedLinear.restrictionMonoidal f))
    (cmp' : PicardStackMorphism
      (abelianQuotientStack (J.over q')
        ((SheafOfModules.toSheaf (ringCatSheaf (O.over q'))).mapArrow.obj dualOn').left
        ((SheafOfModules.toSheaf (ringCatSheaf (O.over q'))).mapArrow.obj dualOn').right
        ((SheafOfModules.toSheaf (ringCatSheaf (O.over q'))).mapArrow.obj dualOn').hom)
      ((Over.forget q').op.toPseudofunctor.comp Pflat)
      (fun V => localLinear'.monoidal V.as.unop) (fun V => restrictedLinear'.monoidal V.as.unop)
      (fun V => localLinear'.symmetric V.as.unop) (fun V => restrictedLinear'.symmetric V.as.unop)
      (fun f => localLinear'.restrictionMonoidal f) (fun f => restrictedLinear'.restrictionMonoidal f))
    (scalarCmp : PicardStackScalarCompatibility localLinear restrictedLinear cmp)
    (scalarCmp' : PicardStackScalarCompatibility localLinear' restrictedLinear' cmp')
    (Q : StackOver U) (Q' : StackOver U')
    (hQ : Q = conormalTranslationQuotient dQC)
    (hQ' : Q' = conormalTranslationQuotient dQC')
    (atlas : (schemeStack ((relativeSpecSymmetricAlgebraAddGrp U).obj (op E)).X.left).toSchPseudofunctor ⟶
      Q.X.toSchPseudofunctor)
    (atlas' : (schemeStack ((relativeSpecSymmetricAlgebraAddGrp U').obj (op E')).X.left).toSchPseudofunctor ⟶
      Q'.X.toSchPseudofunctor)
    (atlasSection : ∀ (T : Over U) (x : T ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op E)).X),
      letI := conormalTranslationGrpObjAdapter H
      letI := conormalTranslationAction dQC
      T ⟶ ((conormalQuotientTotal dQC).obj
        ⟨T.left, ((hQ ▸ atlas).app ⟨op T.left⟩).toFunctor.obj ⟨⟨x.left⟩⟩⟩).fiber.E)
    (atlasSection' : ∀ (T : Over U') (x : T ⟶ ((relativeSpecSymmetricAlgebraAddGrp U').obj (op E')).X),
      letI := conormalTranslationGrpObjAdapter H'
      letI := conormalTranslationAction dQC'
      T ⟶ ((conormalQuotientTotal dQC').obj
        ⟨T.left, ((hQ' ▸ atlas').app ⟨op T.left⟩).toFunctor.obj ⟨⟨x.left⟩⟩⟩).fiber.E)
    (geometricQuotient : Q.X.toSchPseudofunctor.CoGrothendieck ≌
      (abelianQuotientStack (J.over q)
        ((SheafOfModules.toSheaf (ringCatSheaf (O.over q))).mapArrow.obj dualOn).left
        ((SheafOfModules.toSheaf (ringCatSheaf (O.over q))).mapArrow.obj dualOn).right
        ((SheafOfModules.toSheaf (ringCatSheaf (O.over q))).mapArrow.obj dualOn).hom).CoGrothendieck)
    (geometricQuotient' : Q'.X.toSchPseudofunctor.CoGrothendieck ≌
      (abelianQuotientStack (J.over q')
        ((SheafOfModules.toSheaf (ringCatSheaf (O.over q'))).mapArrow.obj dualOn').left
        ((SheafOfModules.toSheaf (ringCatSheaf (O.over q'))).mapArrow.obj dualOn').right
        ((SheafOfModules.toSheaf (ringCatSheaf (O.over q'))).mapArrow.obj dualOn').hom).CoGrothendieck)
    (pointModel : conormalQuotientPointModel dQC
      ((SheafOfModules.toSheaf (ringCatSheaf (O.over q))).mapArrow.obj dualOn)
      testChart (hQ ▸ geometricQuotient.functor))
    (pointModel' : conormalQuotientPointModel dQC'
      ((SheafOfModules.toSheaf (ringCatSheaf (O.over q'))).mapArrow.obj dualOn')
      testChart' (hQ' ▸ geometricQuotient'.functor))
    (quotientAction : HodgeAtoms.Cones.PointedContractingA1Action
      (schemeStack U) Q.X Q.toBase (schemeStackMap ground))
    (quotientAction' : HodgeAtoms.Cones.PointedContractingA1Action
      (schemeStack U') Q'.X Q'.toBase (schemeStackMap ground'))
    (quotientScale : conormalQuotientScalarModel dQC (hQ ▸ quotientAction))
    (quotientScale' : conormalQuotientScalarModel dQC' (hQ' ▸ quotientAction'))
    (equivariant : HodgeAtoms.Cones.EquivariantMorphism quotientAction
      (action.pullback source (schemeStackMap ground) baseOver))
    (equivariant' : HodgeAtoms.Cones.EquivariantMorphism quotientAction'
      (action.pullback source' (schemeStackMap ground') baseOver'))
    (picardScalar : ∀ (z : Q.X.toSchPseudofunctor.CoGrothendieck),
      Γ(z.base, ⊤) → (O.over q).obj.obj (op (geometricQuotient.functor.obj z).base))
    (picardScalar' : ∀ (z : Q'.X.toSchPseudofunctor.CoGrothendieck),
      Γ(z.base, ⊤) → (O.over q').obj.obj (op (geometricQuotient'.functor.obj z).base))
    (quotientScalarCmp : ∀ (z : Q.X.toSchPseudofunctor.CoGrothendieck) (s : Γ(z.base, ⊤)),
      let y := geometricQuotient.functor.obj z
      let zScalar : Q.X.toSchPseudofunctor.CoGrothendieck :=
        ⟨z.base, (quotientAction.m z.base s).obj z.fiber⟩
      geometricQuotient.functor.obj zScalar ≅
        ⟨y.base, (localLinear.scalar y.base (picardScalar z s)).obj y.fiber⟩)
    (quotientScalarCmp' : ∀ (z : Q'.X.toSchPseudofunctor.CoGrothendieck) (s : Γ(z.base, ⊤)),
      let y := geometricQuotient'.functor.obj z
      let zScalar : Q'.X.toSchPseudofunctor.CoGrothendieck :=
        ⟨z.base, (quotientAction'.m z.base s).obj z.fiber⟩
      geometricQuotient'.functor.obj zScalar ≅
        ⟨y.base, (localLinear'.scalar y.base (picardScalar' z s)).obj y.fiber⟩)
    (quotientZeroCmp' : ∀ (z : Q'.X.toSchPseudofunctor.CoGrothendieck),
      let y := geometricQuotient'.functor.obj z
      let zZero : Q'.X.toSchPseudofunctor.CoGrothendieck :=
        ⟨z.base, (quotientAction'.zeroSection.app ⟨op z.base⟩).toFunctor.obj
          ((Q'.toBase.app ⟨op z.base⟩).toFunctor.obj z.fiber)⟩
      geometricQuotient'.functor.obj zZero ≅
        ⟨y.base, @MonoidalCategoryStruct.tensorUnit
          ((abelianQuotientStack (J.over q')
            ((SheafOfModules.toSheaf (ringCatSheaf (O.over q'))).mapArrow.obj dualOn').left
            ((SheafOfModules.toSheaf (ringCatSheaf (O.over q'))).mapArrow.obj dualOn').right
            ((SheafOfModules.toSheaf (ringCatSheaf (O.over q'))).mapArrow.obj dualOn').hom).obj
            ⟨op y.base⟩) _ (localLinear'.monoidal y.base).toMonoidalCategoryStruct⟩)
    (intoNormal : Q.X.toSchPseudofunctor ⟶ N.toSchPseudofunctor)
    (intoNormal' : Q'.X.toSchPseudofunctor ⟶ N.toSchPseudofunctor)
    (picardModel : (abelianQuotientStack (J.over q)
      ((SheafOfModules.toSheaf (ringCatSheaf (O.over q))).mapArrow.obj dualOn).left
      ((SheafOfModules.toSheaf (ringCatSheaf (O.over q))).mapArrow.obj dualOn).right
      ((SheafOfModules.toSheaf (ringCatSheaf (O.over q))).mapArrow.obj dualOn).hom).CoGrothendieck ⥤
      Pflat.CoGrothendieck)
    (picardModel' : (abelianQuotientStack (J.over q')
      ((SheafOfModules.toSheaf (ringCatSheaf (O.over q'))).mapArrow.obj dualOn').left
      ((SheafOfModules.toSheaf (ringCatSheaf (O.over q'))).mapArrow.obj dualOn').right
      ((SheafOfModules.toSheaf (ringCatSheaf (O.over q'))).mapArrow.obj dualOn').hom).CoGrothendieck ⥤
      Pflat.CoGrothendieck)
    (hInto : intoNormal = equivariant.φ ≫ TauCeti.Stack.twoFiberProduct.fst.{1, 0} π source)
    (hInto' : intoNormal' = equivariant'.φ ≫ TauCeti.Stack.twoFiberProduct.fst.{1, 0} π source')
    (hPicard : picardModel = Pseudofunctor.CoGrothendieck.map cmp.toStrongTrans ⋙
      (sliceTotalComparison Pflat q ⋙ CostructuredArrow.proj (Pseudofunctor.CoGrothendieck.forget Pflat) q))
    (hPicard' : picardModel' = Pseudofunctor.CoGrothendieck.map cmp'.toStrongTrans ⋙
      (sliceTotalComparison Pflat q' ⋙ CostructuredArrow.proj (Pseudofunctor.CoGrothendieck.forget Pflat) q'))
    (alphaTransport :
      Pseudofunctor.CoGrothendieck.map intoNormal ⋙ normalModel ≅
        geometricQuotient.functor ⋙ picardModel)
    (alphaTransport' :
      Pseudofunctor.CoGrothendieck.map intoNormal' ⋙ normalModel ≅
        geometricQuotient'.functor ⋙ picardModel')
    (g : Q'.X.toSchPseudofunctor ⟶ Q.X.toSchPseudofunctor)
    (coneMap : ((relativeSpecSymmetricAlgebraAddGrp U').obj (op E')).X.left ⟶
      ((relativeSpecSymmetricAlgebraAddGrp U).obj (op E)).X.left)
    (tangentMap : ((relativeSpecSymmetricAlgebraAddGrp U').obj (op H')).X.left ⟶
      ((relativeSpecSymmetricAlgebraAddGrp U).obj (op H)).X.left)
    (atlasTransition : atlas' ≫ g ≅ schemeStackMap coneMap ≫ atlas)
    (geometricPush : conormalQuotientTransitionModel dQC dQC' h tangentMap coneMap
      (hQ' ▸ (hQ ▸ g)))
    (transitionScalar : ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)),
      quotientAction'.m T s ⋙ (g.app ⟨op T⟩).toFunctor ≅
        (g.app ⟨op T⟩).toFunctor ⋙ quotientAction.m T s)
    (equivariantRoute : HodgeAtoms.Cones.EquivariantMorphism quotientAction'
      (action.pullback source' (schemeStackMap ground') baseOver'))
    (routeProjection : equivariantRoute.φ ≫ TauCeti.Stack.twoFiberProduct.fst.{1, 0} π source' ≅ g ≫ intoNormal)
    (geometricComparison : g ≫ intoNormal ≅ intoNormal') : Prop := by
  subst hQ hQ'
  let Q := conormalTranslationQuotient dQC
  let Q' := conormalTranslationQuotient dQC'
  let Oq := O.over q
  let Oq' := O.over q'
  let adDual := (SheafOfModules.toSheaf (ringCatSheaf Oq)).mapArrow.obj dualOn
  let adDual' := (SheafOfModules.toSheaf (ringCatSheaf Oq')).mapArrow.obj dualOn'
  let Qchart := abelianQuotientStack (J.over q) adDual.left adDual.right adDual.hom
  let Qchart' := abelianQuotientStack (J.over q') adDual'.left adDual'.right adDual'.hom
  let Pchart := (Over.forget q).op.toPseudofunctor.comp Pflat
  let Pchart' := (Over.forget q').op.toPseudofunctor.comp Pflat
  let tangent := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op H)).X
  let cone := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op E)).X
  let tangent' := ((relativeSpecSymmetricAlgebraAddGrp U').obj (op H')).X
  let cone' := ((relativeSpecSymmetricAlgebraAddGrp U').obj (op E')).X
  subst hInto hInto' hPicard hPicard'
  let Flq := SheafOfModules.{1} (ringCatSheaf Oq)
  let Flq' := SheafOfModules.{1} (ringCatSheaf Oq')
  letI := conormalTranslationGrpObjAdapter H
  letI := conormalTranslationAction dQC
  letI : IsAffineHom tangent.hom :=
    ((relativeSpec U).obj (op ((symmetricAlgebra U).obj H))).prop
  letI := conormalTranslationGrpObjAdapter H'
  letI := conormalTranslationAction dQC'
  letI : IsAffineHom tangent'.hom :=
    ((relativeSpec U').obj (op ((symmetricAlgebra U').obj H'))).prop
  let δ : tangent ⟶ cone := ((relativeSpecSymmetricAlgebraAddGrp U).map dQC.op).hom.hom
  let δ' : tangent' ⟶ cone' := ((relativeSpecSymmetricAlgebraAddGrp U').map dQC'.op).hom.hom
  let res : Flq ⥤ Flq' := SheafOfModules.overMap.{1} (ringCatSheaf O) k
  let ρ := (Over.map k).op.toPseudofunctor
  let pullQC : QuasicoherentSheaf U ⥤ QuasicoherentSheaf U' := QuasicoherentSheaf.pullback h
  let c := QuasicoherentSheaf.pullbackCompιIso h
  exact ∃ maps : NormalChartModuleChange pullQC toFlat toFlat' res
      dualFun dualFun' onQC dualOn dualOn',
    let pulled := res.mapArrow.obj dualOn
    let transposeMap : dualOn' ⟶ pulled := maps.transpose
    let ad := (SheafOfModules.toSheaf (ringCatSheaf Oq')).mapArrow
    let pulledAdd := ad.obj pulled
    let Qpull := abelianQuotientStack (J.over q') pulledAdd.left pulledAdd.right pulledAdd.hom
    let groupPullIso : pulledAdd.left.obj ≅ (Over.map k).op ⋙ adDual.left.obj := Iso.refl _
    let conePullIso : pulledAdd.right.obj ≅ (Over.map k).op ⋙ adDual.right.obj := Iso.refl _
    ∃ (changeSlice : Qpull ⟶ ρ.comp Qchart)
      (targetSlice : ρ.comp Pchart ⟶ Pchart')
      (transition : Qchart' ⟶ Qpull)
      (changeSliceModel : NormalChangeSliceModel k adDual.hom pulledAdd.hom
        groupPullIso conePullIso changeSlice),
      (∀ V : Over q',
        let resV := (J.over q').overPullback AddCommGrpCat.{1} V
        let map := ad.map transposeMap
        (transition.app ⟨op V⟩).toFunctor = QuotientObject.pushforward
          (resV.map map.left) (resV.map map.right)
          (resV.map_commSq (CommSq.mk map.w.symm)).w ∧
        (changeSlice.app ⟨op V⟩).toFunctor.IsEquivalence ∧
        (targetSlice.app ⟨op V⟩).toFunctor = 𝟭 _) ∧
      (∀ {V W : Over q'} (f : V ⟶ W) (x : Pchart'.obj ⟨op W⟩),
        HEq ((targetSlice.naturality f.op.toLoc).hom.toNatTrans.app x)
          (𝟙 ((Pchart'.map f.op.toLoc).toFunctor.obj x))) ∧
      let localMap := transition ≫ changeSlice
      let path := localMap ≫ (ρ.whiskerLeft cmp.toStrongTrans ≫ targetSlice)
      ∃ (comparison : path ≅ cmp'.toStrongTrans)
        (fScalar : ∀ (V : Over q') (s : Oq'.obj.obj (op V)),
          let W := (Over.map k).obj V
          let f := (localMap.app ⟨op V⟩).toFunctor
          localLinear'.scalar V s ⋙ f ≅ f ⋙ localLinear.scalar W s)
        (tScalar : ∀ (V : Over q') (s : Oq'.obj.obj (op V)),
          let W := (Over.map k).obj V
          let t := (targetSlice.app ⟨op V⟩).toFunctor
          restrictedLinear.scalar W s ⋙ t ≅ t ⋙ restrictedLinear'.scalar V s),
        (∀ (V : Over q') (s : Oq'.obj.obj (op V)),
          let W := (Over.map k).obj V
          let f := (localMap.app ⟨op V⟩).toFunctor
          let gC := (cmp.toStrongTrans.app ⟨op W⟩).toFunctor
          let t := (targetSlice.app ⟨op V⟩).toFunctor
          let act₀ := localLinear'.scalar V s
          let act₃ := restrictedLinear'.scalar V s
          let β := (Pseudofunctor.StrongTrans.isoApp comparison ⟨op V⟩).hom.toNatTrans
          ∀ x : Qchart'.obj ⟨op V⟩,
            t.map (gC.map ((fScalar V s).hom.app x)) ≫
              t.map ((scalarCmp.scalarIso W s).hom.app (f.obj x)) ≫
              (tScalar V s).hom.app (gC.obj (f.obj x)) ≫ act₃.map (β.app x) =
            β.app (act₀.obj x) ≫ (scalarCmp'.scalarIso V s).hom.app x) ∧
      normalPicardScalarIsoNatural Oq'.obj localMap localLinear'.scalar
        (fun V => localLinear.scalar ((Over.map k).obj V))
        (fun u s => localLinear'.scalarRestriction u s)
        (fun u s => localLinear.scalarRestriction ((Over.map k).map u) s) fScalar ∧
      normalPicardScalarIsoNatural Oq'.obj targetSlice
        (fun V => restrictedLinear.scalar ((Over.map k).obj V))
        restrictedLinear'.scalar
        (fun u s => restrictedLinear.scalarRestriction ((Over.map k).map u) s)
        (fun u s => restrictedLinear'.scalarRestriction u s) tScalar ∧
      ∃ (coneOver : coneMap ≫ cone.hom = cone'.hom ≫ h)
        (tangentOver : tangentMap ≫ tangent.hom = tangent'.hom ≫ h),
      δ'.left ≫ coneMap = tangentMap ≫ δ.left ∧
      (∀ (T : Over U') (x : T ⟶ cone'),
        let T₀ := Over.mk (T.hom ≫ h)
        let x₀ : T₀ ⟶ cone := Over.homMk (x.left ≫ coneMap)
          ((Category.assoc _ _ _).trans <| (congrArg (x.left ≫ ·) coneOver).trans <|
            (Category.assoc _ _ _).symm.trans (congrArg (· ≫ h) (Over.w x)))
        relativeSpecSymmetricAlgebraPullbackHomEquiv E T₀ x₀ =
          (Scheme.Modules.pullbackComp T.hom h).inv.app E.obj ≫
            (Scheme.Modules.pullback T.hom).map (c.inv.app E ≫ onQC.left.hom) ≫
              relativeSpecSymmetricAlgebraPullbackHomEquiv E' T x) ∧
      (∀ (T : Over U') (x : T ⟶ tangent'),
        let T₀ := Over.mk (T.hom ≫ h)
        let x₀ : T₀ ⟶ tangent := Over.homMk (x.left ≫ tangentMap)
          ((Category.assoc _ _ _).trans <| (congrArg (x.left ≫ ·) tangentOver).trans <|
            (Category.assoc _ _ _).symm.trans (congrArg (· ≫ h) (Over.w x)))
        relativeSpecSymmetricAlgebraPullbackHomEquiv H T₀ x₀ =
          (Scheme.Modules.pullbackComp T.hom h).inv.app H.obj ≫
            (Scheme.Modules.pullback T.hom).map (c.inv.app H ≫ onQC.right.hom) ≫
              relativeSpecSymmetricAlgebraPullbackHomEquiv H' T x) ∧
      (∀ (W : Over q') (v : testChart'.obj W ⟶ tangent'),
        let W₀ := (Over.map k).obj W
        ∃ v₀ : testChart.obj W₀ ⟶ tangent,
          HEq v₀.left (v.left ≫ tangentMap) ∧
          HEq (groupPullIso.hom.app (op W)
                ((ad.map transposeMap).left.hom.app (op W)
                  (pointModel'.groupPoints.hom.app (op W) (ULift.up v))))
            (pointModel.groupPoints.hom.app (op W₀) (ULift.up v₀))) ∧
      (∀ (W : Over q') (v : testChart'.obj W ⟶ cone'),
        let W₀ := (Over.map k).obj W
        ∃ v₀ : testChart.obj W₀ ⟶ cone,
          HEq v₀.left (v.left ≫ coneMap) ∧
          HEq (conePullIso.hom.app (op W)
                ((ad.map transposeMap).right.hom.app (op W)
                  (pointModel'.conePoints.hom.app (op W) (ULift.up v))))
            (pointModel.conePoints.hom.app (op W₀) (ULift.up v₀))) ∧
      (∀ (T : Over U') (x : T ⟶ cone'),
        normalAtlasTransitionAgrees (conormalQuotientTotal dQC') (conormalQuotientTotal dQC)
          geometricPush atlas' atlas atlasTransition
          T x (atlasSection' T x) atlasSection coneOver) ∧
      (∀ (z : Q'.X.toSchPseudofunctor.CoGrothendieck) (s : Γ(z.base, ⊤)),
        let T := z.base
        let Gmap := Pseudofunctor.CoGrothendieck.map g
        let I := Pseudofunctor.CoGrothendieck.ι Q.X.toSchPseudofunctor T
        let zScalar : Q'.X.toSchPseudofunctor.CoGrothendieck :=
          ⟨T, (quotientAction'.m T s).obj z.fiber⟩
        let scCell := I.map ((transitionScalar T s).hom.app z.fiber)
        (quotientScale'.unit z s).left ≫ geometricPush.unit zScalar ≫
            (normalQuotientCarrierMap ((conormalQuotientTotal dQC).map scCell)).left =
          geometricPush.unit z ≫ (quotientScale.unit (Gmap.obj z) s).left) ∧
      normalChartPairTotalTransport action linearFlat normalModel normalScalar
        normalScalarCmp normalZeroCmp k h source source' ground ground'
        baseOver baseOver' testChart testChart' dQC dQC'
        adDual adDual' pulledAdd (ad.map transposeMap)
        localLinear localLinear' restrictedLinear restrictedLinear'
        restrictedScalar restrictedScalar' restrictedZero'
        cmp cmp' scalarCmp scalarCmp'
        geometricQuotient geometricQuotient' pointModel pointModel'
        quotientAction quotientAction' equivariant equivariant'
        picardScalar picardScalar' quotientScalarCmp quotientScalarCmp' quotientZeroCmp'
        alphaTransport alphaTransport'
        g coneMap tangentMap geometricPush transitionScalar
        equivariantRoute routeProjection geometricComparison
        changeSlice targetSlice transition groupPullIso conePullIso changeSliceModel
        comparison fScalar tScalar

end HodgeAtoms.Stack
