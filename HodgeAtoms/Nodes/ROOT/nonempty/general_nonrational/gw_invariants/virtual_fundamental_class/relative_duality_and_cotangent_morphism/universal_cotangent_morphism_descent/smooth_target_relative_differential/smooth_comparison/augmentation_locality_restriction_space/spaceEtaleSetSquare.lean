module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.augmentation_locality_restriction_space.ringedDirectImageBridge
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.augmentation_locality_restriction_space.spaceEtaleToposBridge
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.augmentation_locality_restriction_space.sectionPairYonedaIso

import HodgeAtoms.Nodes.«def».stack_layer.scheme_etale_ring_equiv
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_ring_map_toSheafify_app
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleTwoIsoChartProjection
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleInverseImageULift
import StacksFrontier.Deformation.ToposThickening.Trivialization.AdjunctionForget

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open HodgeAtoms TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

universe u

local notation "EtaleRing" X:arg => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

/-- Canonical natural isomorphism comparing the universe-lifted Space inverse image functor
followed by `spaceEtaleToStackToposHom.inverseImage` with the project small étale inverse image
functor along `schemeStackMap q`. -/
def spaceEtaleToposEta
    {B X S : Scheme.{u}} (q : X ⟶ S) (rX : X ⟶ B) (rS : S ⟶ B) (hr : q ≫ rS = rX)
    (Bsite : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (hSB : Bsite.Contains B) (hSX : Bsite.Contains X) (hSS : Bsite.Contains S) :
    let Xobj := Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSX rX
    let Sobj := Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSS rS
    let qOver : Xobj ⟶ Sobj := Over.homMk (ObjectProperty.homMk q) (congrArg ObjectProperty.homMk hr)
    let qSpace := Stacks.AlgebraicGeometry.schemeSpaceMap qOver
    let KX := Stacks.AlgebraicGeometry.Space.SmallEtale.topology Bsite B hSB
      (Stacks.AlgebraicGeometry.schemeSpace Xobj).obj
    let KS := Stacks.AlgebraicGeometry.Space.SmallEtale.topology Bsite B hSB
      (Stacks.AlgebraicGeometry.schemeSpace Sobj).obj
    let LspU := (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom Bsite B hSB qSpace).toToposHom.inverseImage
    let uX := spaceEtaleToStackToposHom rX Bsite hSB hSX
    let uS := spaceEtaleToStackToposHom rS Bsite hSB hSS
    let qEt := inducedEtaleGeometricMorphism
      (HodgeAtoms.schemeStackMap q : StackInGroupoids.Hom (schemeStack X) (schemeStack S))
      (schemeStack_isDeligneMumford S) (schemeStack_isDeligneMumford X)
    (LspU ⋙ sheafCompose KX uliftFunctor.{u + 1, u}) ⋙ uX.inverseImage ≅
      sheafCompose KS uliftFunctor.{u + 1, u} ⋙ (uS.inverseImage ⋙ qEt.L) := by
  intro Xobj Sobj qOver qSpace KX KS LspU uX uS qEt
  let hq : yoneda.relativelyRepresentable qSpace.hom :=
    Stacks.AlgebraicGeometry.Space.relativelyRepresentable_yoneda_map Bsite B hSB qOver
  have := Stacks.AlgebraicGeometry.Space.isContinuous_smallBaseChange Bsite B hSB qSpace hq
  let qBase := Stacks.AlgebraicGeometry.Space.smallBaseChange Bsite B hSB qSpace hq
  have hasLanU : ∀ F : (Stacks.AlgebraicGeometry.Space.SmallEtale Bsite B hSB
        (Stacks.AlgebraicGeometry.schemeSpace Sobj).obj)ᵒᵖ ⥤ Type u,
      qBase.op.HasPointwiseLeftKanExtension F :=
    fun F W => by
      have : EssentiallySmall.{u} (CostructuredArrow qBase.op W) := inferInstance
      have := hasColimitsOfShape_of_essentiallySmall.{u} (CostructuredArrow qBase.op W) (Type u)
      infer_instance
  have hasLanUp : ∀ F : (Stacks.AlgebraicGeometry.Space.SmallEtale Bsite B hSB
        (Stacks.AlgebraicGeometry.schemeSpace Sobj).obj)ᵒᵖ ⥤ Type (u + 1),
      qBase.op.HasPointwiseLeftKanExtension F :=
    fun F W => by
      have : EssentiallySmall.{u} (CostructuredArrow qBase.op W) := inferInstance
      have := hasColimitsOfShape_of_essentiallySmall.{u} (CostructuredArrow qBase.op W) (Type (u + 1))
      infer_instance
  let qBaseAdjU := qBase.sheafAdjunctionContinuous (Type u) KS KX
  let qBaseAdjUp := qBase.sheafAdjunctionContinuous (Type (u + 1)) KS KX
  let adjSpU := (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom Bsite B hSB qSpace).toToposHom.adj
  let chartIso := Stacks.AlgebraicGeometry.Space.chartComparison Bsite B hSB qSpace hq
  let η1 : LspU ≅ qBase.sheafPullback (Type u) KS KX :=
    Adjunction.leftAdjointUniq (adjSpU.ofNatIsoRight chartIso) qBaseAdjU
  let η2 : qBase.sheafPullback (Type u) KS KX ⋙ sheafCompose KX uliftFunctor.{u + 1, u} ≅
      sheafCompose KS uliftFunctor.{u + 1, u} ⋙ qBase.sheafPullback (Type (u + 1)) KS KX :=
    Stacks.CategoryTheory.Functor.sheafPullbackULiftIso.{u, u + 1} qBase KS KX
  let τ : qEt.R ⋙ uS.pushforward ≅
      uX.pushforward ⋙ qBase.sheafPushforwardContinuous (Type (u + 1)) KS KX :=
    sectionPairYonedaIso q rX rS hr Bsite hSB hSX hSS
  let η3 : qBase.sheafPullback (Type (u + 1)) KS KX ⋙ uX.inverseImage ≅
      uS.inverseImage ⋙ qEt.L :=
    Adjunction.leftAdjointUniq
      ((qBaseAdjUp.comp uX.adj).ofNatIsoRight τ.symm)
      (uS.adj.comp qEt.adj)
  exact Functor.isoWhiskerRight (Functor.isoWhiskerRight η1 (sheafCompose KX uliftFunctor.{u + 1, u}))
      uX.inverseImage ≪≫
    Functor.isoWhiskerRight η2 uX.inverseImage ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (sheafCompose KS uliftFunctor.{u + 1, u}) η3

private theorem spaceEtale_sectionwise_eq
    {B X S : Scheme.{u}} (q : X ⟶ S) (rX : X ⟶ B) (rS : S ⟶ B) (hr : q ≫ rS = rX)
    (Bsite : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (hSB : Bsite.Contains B) (hSX : Bsite.Contains X) (hSS : Bsite.Contains S) :
    let Xobj := Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSX rX
    let Sobj := Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSS rS
    let qOver : Xobj ⟶ Sobj := Over.homMk (ObjectProperty.homMk q) (congrArg ObjectProperty.homMk hr)
    let qSpace := Stacks.AlgebraicGeometry.schemeSpaceMap qOver
    let hq : yoneda.relativelyRepresentable qSpace.hom :=
      Stacks.AlgebraicGeometry.Space.relativelyRepresentable_yoneda_map Bsite B hSB qOver
    letI := Stacks.AlgebraicGeometry.Space.isContinuous_smallBaseChange Bsite B hSB qSpace hq
    let qBase := Stacks.AlgebraicGeometry.Space.smallBaseChange Bsite B hSB qSpace hq
    let KX := Stacks.AlgebraicGeometry.Space.SmallEtale.topology Bsite B hSB
      (Stacks.AlgebraicGeometry.schemeSpace Xobj).obj
    let KS := Stacks.AlgebraicGeometry.Space.SmallEtale.topology Bsite B hSB
      (Stacks.AlgebraicGeometry.schemeSpace Sobj).obj
    let JX := etaleTopology (schemeStack X).toSchPseudofunctor
    let JS := etaleTopology (schemeStack S).toSchPseudofunctor
    let uX := spaceEtaleToStackToposHom rX Bsite hSB hSX
    let uS := spaceEtaleToStackToposHom rS Bsite hSB hSS
    let qEt := inducedEtaleGeometricMorphism
      (HodgeAtoms.schemeStackMap q : StackInGroupoids.Hom (schemeStack X) (schemeStack S))
      (schemeStack_isDeligneMumford S) (schemeStack_isDeligneMumford X)
    let OSu := (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos Bsite B hSB
      (Stacks.AlgebraicGeometry.schemeSpace Sobj)).O
    let OXu := (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos Bsite B hSB
      (Stacks.AlgebraicGeometry.schemeSpace Xobj)).O
    let OSuSet : Sheaf KS (Type u) := (sheafCompose KS (forget CommRingCat.{u})).obj OSu
    let OXuSet : Sheaf KX (Type u) := (sheafCompose KX (forget CommRingCat.{u})).obj OXu
    let OSProjSet : Sheaf JS (Type (u + 1)) :=
      (sheafCompose JS (forget CommRingCat.{u + 1})).obj (EtaleRing (schemeStack S))
    let OXProjSet : Sheaf JX (Type (u + 1)) :=
      (sheafCompose JX (forget CommRingCat.{u + 1})).obj (EtaleRing (schemeStack X))
    let US := sheafCompose KS uliftFunctor.{u + 1, u}
    let UX := sheafCompose KX uliftFunctor.{u + 1, u}
    let RspU := (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom Bsite B hSB qSpace).toToposHom.pushforward
    let chartIso := Stacks.AlgebraicGeometry.Space.chartComparison Bsite B hSB qSpace hq
    let fSharpSet : OSuSet ⟶ RspU.obj OXuSet :=
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos Bsite B hSB
        (Stacks.AlgebraicGeometry.schemeSpace Sobj)).forgetRing.map
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom Bsite B hSB qSpace).fSharp
    let σXSet : UX.obj OXuSet ⟶ uX.pushforward.obj OXProjSet :=
      (sheafCompose KX (forget CommRingCat.{u + 1})).map
        (spaceEtaleStructureSheafIso rX Bsite hSB hSX).hom
    let σSSet : US.obj OSuSet ⟶ uS.pushforward.obj OSProjSet :=
      (sheafCompose KS (forget CommRingCat.{u + 1})).map
        (spaceEtaleStructureSheafIso rS Bsite hSB hSS).hom
    let βSet : OSProjSet ⟶ qEt.R.obj OXProjSet :=
      (sheafCompose JS (forget CommRingCat.{u + 1})).map
        (structureSheafRingMap (HodgeAtoms.schemeStackMap q)
          (schemeStack_isDeligneMumford S) (schemeStack_isDeligneMumford X))
    let τ := sectionPairYonedaIso q rX rS hr Bsite hSB hSX hSS
    US.map (fSharpSet ≫ chartIso.hom.app OXuSet) ≫
      (qBase.sheafPushforwardContinuous (Type (u + 1)) KS KX).map σXSet =
    σSSet ≫ uS.pushforward.map βSet ≫ τ.hom.app OXProjSet := by
  intro Xobj Sobj qOver qSpace hq qBase KX KS JX JS uX uS qEt OSu OXu OSuSet OXuSet
    OSProjSet OXProjSet US UX RspU chartIso fSharpSet σXSet σSSet βSet τ
  have := Stacks.AlgebraicGeometry.Space.isContinuous_smallBaseChange Bsite B hSB qSpace hq
  apply Sheaf.hom_ext
  ext W s
  let sndW : Stacks.AlgebraicGeometry.Space.chartScheme (qBase.obj W.unop) ⟶
      Stacks.AlgebraicGeometry.Space.chartScheme W.unop :=
    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme Bsite B hSB).map (hq.snd W.unop.obj.hom)
  let fstW : Stacks.AlgebraicGeometry.Space.chartScheme (qBase.obj W.unop) ⟶ X :=
    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme Bsite B hSB).map
      (yonedaEquiv (hq.fst W.unop.obj.hom))
  let wHom : Stacks.AlgebraicGeometry.Space.chartScheme W.unop ⟶ S :=
    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme Bsite B hSB).map (yonedaEquiv W.unop.obj.hom)
  have hEtFst : Etale fstW :=
    ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence Bsite B hSB Xobj).functor.obj
      (qBase.obj W.unop)).property
  have hEtW : Etale wHom :=
    ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence Bsite B hSB Sobj).functor.obj
      W.unop).property
  have hLval : ((US.map (fSharpSet ≫ chartIso.hom.app OXuSet) ≫
      (qBase.sheafPushforwardContinuous (Type (u + 1)) KS KX).map σXSet).hom.app W) s =
      schemeEtaleRingEquiv X fstW (Scheme.Γ.map sndW.op s.down) := by
    have hch := Stacks.AlgebraicGeometry.Space.chartComparison_structureSharp Bsite B hSB
      qSpace hq W.unop s.down
    have hσ := spaceEtaleStructureSheafIso_apply rX Bsite hSB hSX (qBase.obj W.unop)
      (ULift.up (((chartIso.hom.app OXuSet).hom.app W) ((fSharpSet.hom.app W) s.down)))
    refine hσ.trans (congrArg (schemeEtaleRingEquiv X fstW) hch)
  have hRval : ((σSSet ≫ uS.pushforward.map βSet ≫ τ.hom.app OXProjSet).hom.app W) s =
      schemeEtaleRingEquiv X fstW (Scheme.Γ.map sndW.op s.down) := by
    have : HasWeakSheafify JX CommRingCat.{u + 1} :=
      @CategoryTheory.instHasWeakSheafifyOfHasSheafify _ _ JX CommRingCat.{u + 1} _
        (Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_commRingCat.{u + 1, u + 1, u + 1} JX)
    have : HasWeakSheafify JS CommRingCat.{u + 1} :=
      @CategoryTheory.instHasWeakSheafifyOfHasSheafify _ _ JS CommRingCat.{u + 1} _
        (Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_commRingCat.{u + 1, u + 1, u + 1} JS)
    let ιX := spaceEtaleToStackFunctor rX Bsite hSB hSX
    let ιS := spaceEtaleToStackFunctor rS Bsite hSB hSS
    let sGlob := (representedGlobalSectionsEvaluation
      (Stacks.AlgebraicGeometry.Space.chartScheme W.unop)).symm s.down
    have hβ := structureSheafRingMap_toSheafify_app (HodgeAtoms.schemeStackMap q)
      (schemeStack_isDeligneMumford S) (schemeStack_isDeligneMumford X) (ιS.obj W.unop) sGlob
    have hσS := spaceEtaleStructureSheafIso_apply rS Bsite hSB hSS W.unop s
    change ((τ.hom.app OXProjSet).hom.app W)
      (((structureSheafRingMap (HodgeAtoms.schemeStackMap q)
          (schemeStack_isDeligneMumford S) (schemeStack_isDeligneMumford X)).hom.app (op (ιS.obj W.unop)))
        ((spaceEtaleStructureSheafIso rS Bsite hSB hSS).hom.hom.app W s)) = _
    have h1 : ((structureSheafRingMap (HodgeAtoms.schemeStackMap q)
          (schemeStack_isDeligneMumford S) (schemeStack_isDeligneMumford X)).hom.app (op (ιS.obj W.unop)))
        ((spaceEtaleStructureSheafIso rS Bsite hSB hSS).hom.hom.app W s) =
        sectionwiseValue (HodgeAtoms.schemeStackMap q)
          (schemeStack_isDeligneMumford S) (schemeStack_isDeligneMumford X) (ιS.obj W.unop) sGlob :=
      (congrArg ((structureSheafRingMap (HodgeAtoms.schemeStackMap q)
        (schemeStack_isDeligneMumford S) (schemeStack_isDeligneMumford X)).hom.app (op (ιS.obj W.unop)))
        (hσS.trans (schemeEtaleRingEquiv_apply S wHom s.down))).trans hβ
    refine (congrArg ((τ.hom.app OXProjSet).hom.app W) h1).trans ?_
    refine (sectionPairYonedaIso_hom_app_fst q rX rS hr Bsite hSB hSX hSS W.unop sGlob).trans ?_
    refine (congrArg ((CategoryTheory.toSheafify JX
        (structurePresheaf (schemeStack X).toSchPseudofunctor)).app
        (op (ιX.obj (qBase.obj W.unop)))).hom ?_).trans
      (schemeEtaleRingEquiv_apply X fstW (Scheme.Γ.map sndW.op s.down)).symm
    apply Subtype.ext
    funext j
    have hgm := globalFunctionsMap_apply_val (AlgSpace.ofScheme.map sndW).hom sGlob j
    refine hgm.trans ?_
    change Scheme.Γ.map (j.val ≫ sndW).op s.down =
      (Scheme.Γ.map sndW.op ≫ Scheme.Γ.map j.val.op) s.down
    exact congrArg (fun k => k s.down)
      ((congrArg Scheme.Γ.map (op_comp (f := j.val) (g := sndW))).trans
        (Scheme.Γ.map_comp sndW.op j.val.op))
  exact hLval.trans hRval.symm

/-- Underlying sheaf-of-sets commutativity of the comparison square between the Space
inverse-image structure map and the project small étale inverse-image structure map. -/
theorem spaceEtaleToposEta_setSquare
    {B X S : Scheme.{u}} (q : X ⟶ S) (rX : X ⟶ B) (rS : S ⟶ B) (hr : q ≫ rS = rX)
    (Bsite : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (hSB : Bsite.Contains B) (hSX : Bsite.Contains X) (hSS : Bsite.Contains S) :
    let Xobj := Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSX rX
    let Sobj := Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSS rS
    let qOver : Xobj ⟶ Sobj := Over.homMk (ObjectProperty.homMk q) (congrArg ObjectProperty.homMk hr)
    let qSpace := Stacks.AlgebraicGeometry.schemeSpaceMap qOver
    let KX := Stacks.AlgebraicGeometry.Space.SmallEtale.topology Bsite B hSB
      (Stacks.AlgebraicGeometry.schemeSpace Xobj).obj
    let KS := Stacks.AlgebraicGeometry.Space.SmallEtale.topology Bsite B hSB
      (Stacks.AlgebraicGeometry.schemeSpace Sobj).obj
    let JX := etaleTopology (schemeStack X).toSchPseudofunctor
    let JS := etaleTopology (schemeStack S).toSchPseudofunctor
    let uX := spaceEtaleToStackToposHom rX Bsite hSB hSX
    let uS := spaceEtaleToStackToposHom rS Bsite hSB hSS
    let qEt := inducedEtaleGeometricMorphism
      (HodgeAtoms.schemeStackMap q : StackInGroupoids.Hom (schemeStack X) (schemeStack S))
      (schemeStack_isDeligneMumford S) (schemeStack_isDeligneMumford X)
    let OSu := (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos Bsite B hSB
      (Stacks.AlgebraicGeometry.schemeSpace Sobj)).O
    let OXu := (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos Bsite B hSB
      (Stacks.AlgebraicGeometry.schemeSpace Xobj)).O
    let OSuSet : Sheaf KS (Type u) := (sheafCompose KS (forget CommRingCat.{u})).obj OSu
    let OXuSet : Sheaf KX (Type u) := (sheafCompose KX (forget CommRingCat.{u})).obj OXu
    let OSProjSet : Sheaf JS (Type (u + 1)) :=
      (sheafCompose JS (forget CommRingCat.{u + 1})).obj (EtaleRing (schemeStack S))
    let OXProjSet : Sheaf JX (Type (u + 1)) :=
      (sheafCompose JX (forget CommRingCat.{u + 1})).obj (EtaleRing (schemeStack X))
    let US := sheafCompose KS uliftFunctor.{u + 1, u}
    let UX := sheafCompose KX uliftFunctor.{u + 1, u}
    let LspU := (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom Bsite B hSB qSpace).toToposHom.inverseImage
    let fSharpInvSet : LspU.obj OSuSet ⟶ OXuSet :=
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos Bsite B hSB
        (Stacks.AlgebraicGeometry.schemeSpace Xobj)).forgetRing.map
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom Bsite B hSB qSpace).fSharpInverseImage
    let σXSet : UX.obj OXuSet ⟶ uX.pushforward.obj OXProjSet :=
      (sheafCompose KX (forget CommRingCat.{u + 1})).map
        (spaceEtaleStructureSheafIso rX Bsite hSB hSX).hom
    let σSSet : US.obj OSuSet ⟶ uS.pushforward.obj OSProjSet :=
      (sheafCompose KS (forget CommRingCat.{u + 1})).map
        (spaceEtaleStructureSheafIso rS Bsite hSB hSS).hom
    let βSet : OSProjSet ⟶ qEt.R.obj OXProjSet :=
      (sheafCompose JS (forget CommRingCat.{u + 1})).map
        (structureSheafRingMap (HodgeAtoms.schemeStackMap q)
          (schemeStack_isDeligneMumford S) (schemeStack_isDeligneMumford X))
    uX.inverseImage.map (UX.map fSharpInvSet) ≫
      (uX.adj.homEquiv (UX.obj OXuSet) OXProjSet).symm σXSet =
    (spaceEtaleToposEta q rX rS hr Bsite hSB hSX hSS).hom.app OSuSet ≫
      qEt.L.map ((uS.adj.homEquiv (US.obj OSuSet) OSProjSet).symm σSSet) ≫
      (qEt.adj.homEquiv OSProjSet OXProjSet).symm βSet := by
  intro Xobj Sobj qOver qSpace KX KS JX JS uX uS qEt OSu OXu OSuSet OXuSet
    OSProjSet OXProjSet US UX LspU fSharpInvSet σXSet σSSet βSet
  let hq : yoneda.relativelyRepresentable qSpace.hom :=
    Stacks.AlgebraicGeometry.Space.relativelyRepresentable_yoneda_map Bsite B hSB qOver
  have := Stacks.AlgebraicGeometry.Space.isContinuous_smallBaseChange Bsite B hSB qSpace hq
  let qBase := Stacks.AlgebraicGeometry.Space.smallBaseChange Bsite B hSB qSpace hq
  have hasLanU : ∀ F : (Stacks.AlgebraicGeometry.Space.SmallEtale Bsite B hSB
        (Stacks.AlgebraicGeometry.schemeSpace Sobj).obj)ᵒᵖ ⥤ Type u,
      qBase.op.HasPointwiseLeftKanExtension F :=
    fun F W => by
      have : EssentiallySmall.{u} (CostructuredArrow qBase.op W) := inferInstance
      have := hasColimitsOfShape_of_essentiallySmall.{u} (CostructuredArrow qBase.op W) (Type u)
      infer_instance
  have hasLanUp : ∀ F : (Stacks.AlgebraicGeometry.Space.SmallEtale Bsite B hSB
        (Stacks.AlgebraicGeometry.schemeSpace Sobj).obj)ᵒᵖ ⥤ Type (u + 1),
      qBase.op.HasPointwiseLeftKanExtension F :=
    fun F W => by
      have : EssentiallySmall.{u} (CostructuredArrow qBase.op W) := inferInstance
      have := hasColimitsOfShape_of_essentiallySmall.{u} (CostructuredArrow qBase.op W) (Type (u + 1))
      infer_instance
  let qBaseAdjU := qBase.sheafAdjunctionContinuous (Type u) KS KX
  let qBaseAdjUp := qBase.sheafAdjunctionContinuous (Type (u + 1)) KS KX
  let RspU := (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom Bsite B hSB qSpace).toToposHom.pushforward
  let adjSpU := (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom Bsite B hSB qSpace).toToposHom.adj
  let chartIso := Stacks.AlgebraicGeometry.Space.chartComparison Bsite B hSB qSpace hq
  let η1 : LspU ≅ qBase.sheafPullback (Type u) KS KX :=
    Adjunction.leftAdjointUniq (adjSpU.ofNatIsoRight chartIso) qBaseAdjU
  let η2 : qBase.sheafPullback (Type u) KS KX ⋙ UX ≅ US ⋙ qBase.sheafPullback (Type (u + 1)) KS KX :=
    Stacks.CategoryTheory.Functor.sheafPullbackULiftIso.{u, u + 1} qBase KS KX
  let τ := sectionPairYonedaIso q rX rS hr Bsite hSB hSX hSS
  let η3 : qBase.sheafPullback (Type (u + 1)) KS KX ⋙ uX.inverseImage ≅
      uS.inverseImage ⋙ qEt.L :=
    Adjunction.leftAdjointUniq
      ((qBaseAdjUp.comp uX.adj).ofNatIsoRight τ.symm)
      (uS.adj.comp qEt.adj)
  let fSharpSet : OSuSet ⟶ RspU.obj OXuSet :=
    (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos Bsite B hSB
      (Stacks.AlgebraicGeometry.schemeSpace Sobj)).forgetRing.map
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom Bsite B hSB qSpace).fSharp
  have hfSharpInv : fSharpInvSet =
      η1.hom.app OSuSet ≫
        (qBaseAdjU.homEquiv OSuSet OXuSet).symm (fSharpSet ≫ chartIso.hom.app OXuSet) := by
    have h0 : fSharpInvSet = (adjSpU.homEquiv OSuSet OXuSet).symm fSharpSet :=
      Stacks.AlgebraicGeometry.RingedToposHom.fSharpInverseImage_forget_homEquiv
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom Bsite B hSB qSpace)
    rw [h0]
    apply ((adjSpU.ofNatIsoRight chartIso).homEquiv OSuSet OXuSet).injective
    have hL : ((adjSpU.ofNatIsoRight chartIso).homEquiv OSuSet OXuSet)
        ((adjSpU.homEquiv OSuSet OXuSet).symm fSharpSet) =
        fSharpSet ≫ chartIso.hom.app OXuSet :=
      (Adjunction.homEquiv_ofNatIsoRight_apply adjSpU chartIso _).trans
        (congrArg (· ≫ chartIso.hom.app OXuSet) (Equiv.apply_symm_apply _ _))
    rw [hL, Adjunction.homEquiv_unit, CategoryTheory.Functor.map_comp, ← Category.assoc]
    have hu : (adjSpU.ofNatIsoRight chartIso).unit.app OSuSet ≫
        (qBase.sheafPushforwardContinuous (Type u) KS KX).map (η1.hom.app OSuSet) =
        qBaseAdjU.unit.app OSuSet :=
      congrArg (fun t => t.app OSuSet)
        (Adjunction.unit_leftAdjointUniq_hom (adjSpU.ofNatIsoRight chartIso) qBaseAdjU)
    rw [hu, ← Adjunction.homEquiv_unit, Equiv.apply_symm_apply]
  have hRHS_eta3 :
      η3.hom.app (US.obj OSuSet) ≫
        qEt.L.map ((uS.adj.homEquiv (US.obj OSuSet) OSProjSet).symm σSSet) ≫
        (qEt.adj.homEquiv OSProjSet OXProjSet).symm βSet =
      ((qBaseAdjUp.comp uX.adj).homEquiv (US.obj OSuSet) OXProjSet).symm
        (σSSet ≫ uS.pushforward.map βSet ≫ τ.hom.app OXProjSet) := by
    have hcomp : qEt.L.map ((uS.adj.homEquiv (US.obj OSuSet) OSProjSet).symm σSSet) ≫
        (qEt.adj.homEquiv OSProjSet OXProjSet).symm βSet =
        ((uS.adj.comp qEt.adj).homEquiv (US.obj OSuSet) OXProjSet).symm
          (σSSet ≫ uS.pushforward.map βSet) := by
      apply ((uS.adj.comp qEt.adj).homEquiv (US.obj OSuSet) OXProjSet).injective
      rw [Equiv.apply_symm_apply, Adjunction.comp_homEquiv, Equiv.trans_apply,
        Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply,
        Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
    rw [hcomp]
    apply (((qBaseAdjUp.comp uX.adj).ofNatIsoRight τ.symm).homEquiv (US.obj OSuSet) OXProjSet).injective
    have hu : ((qBaseAdjUp.comp uX.adj).ofNatIsoRight τ.symm).unit.app (US.obj OSuSet) ≫
        (qEt.R ⋙ uS.pushforward).map (η3.hom.app (US.obj OSuSet)) =
        (uS.adj.comp qEt.adj).unit.app (US.obj OSuSet) :=
      congrArg (fun t => t.app (US.obj OSuSet))
        (Adjunction.unit_leftAdjointUniq_hom
          ((qBaseAdjUp.comp uX.adj).ofNatIsoRight τ.symm) (uS.adj.comp qEt.adj))
    rw [Adjunction.homEquiv_unit, CategoryTheory.Functor.map_comp, ← Category.assoc, hu,
      ← Adjunction.homEquiv_unit, Equiv.apply_symm_apply,
      Adjunction.homEquiv_ofNatIsoRight_apply, Equiv.apply_symm_apply]
    simp only [Iso.symm_hom, Category.assoc, Iso.hom_inv_id_app]
    exact (congrArg (σSSet ≫ ·) (Category.comp_id _)).symm
  rw [hfSharpInv, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, Category.assoc]
  dsimp only [spaceEtaleToposEta]
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Category.id_comp, Category.assoc]
  rw [hRHS_eta3]
  congr 1
  apply (uX.adj.homEquiv _ OXProjSet).injective
  rw [Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply]
  have hRHS_uX : uX.adj.homEquiv _ OXProjSet
      (uX.inverseImage.map (η2.hom.app OSuSet) ≫
        ((qBaseAdjUp.comp uX.adj).homEquiv (US.obj OSuSet) OXProjSet).symm
          (σSSet ≫ uS.pushforward.map βSet ≫ τ.hom.app OXProjSet)) =
      η2.hom.app OSuSet ≫
        (qBaseAdjUp.homEquiv (US.obj OSuSet) (uX.pushforward.obj OXProjSet)).symm
          (σSSet ≫ uS.pushforward.map βSet ≫ τ.hom.app OXProjSet) := by
    rw [Adjunction.homEquiv_naturality_left]
    congr 1
    rw [Adjunction.comp_homEquiv, Equiv.symm_trans_apply]
    dsimp only [Functor.comp_obj]
    exact Equiv.apply_symm_apply _ _
  refine Eq.trans ?_ hRHS_uX.symm
  have hcancel : ∀ {A B C : Sheaf KX (Type (u + 1))} (e : A ≅ B) (f : A ⟶ C) (g : B ⟶ C),
      e.inv ≫ f = g → f = e.hom ≫ g := fun e f g h => by rw [← h, Iso.hom_inv_id_assoc]
  apply hcancel (η2.app OSuSet)
  apply (qBaseAdjUp.homEquiv (US.obj OSuSet) (uX.pushforward.obj OXProjSet)).injective
  rw [Equiv.apply_symm_apply]
  have hη2_unit : qBaseAdjUp.unit.app (US.obj OSuSet) ≫
      (qBase.sheafPushforwardContinuous (Type (u + 1)) KS KX).map (η2.app OSuSet).inv =
      US.map (qBaseAdjU.unit.app OSuSet) :=
    sheafPullbackULiftIso_unit.{u, u + 1} qBase KS KX OSuSet
  rw [Adjunction.homEquiv_unit, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    ← Category.assoc, ← Category.assoc, hη2_unit]
  have hLHS_simp : US.map (qBaseAdjU.unit.app OSuSet) ≫
      (qBase.sheafPushforwardContinuous (Type (u + 1)) KS KX).map
        (UX.map ((qBaseAdjU.homEquiv OSuSet OXuSet).symm (fSharpSet ≫ chartIso.hom.app OXuSet))) =
      US.map (fSharpSet ≫ chartIso.hom.app OXuSet) := by
    change US.map (qBaseAdjU.unit.app OSuSet) ≫
      US.map ((qBase.sheafPushforwardContinuous (Type u) KS KX).map
        ((qBaseAdjU.homEquiv OSuSet OXuSet).symm (fSharpSet ≫ chartIso.hom.app OXuSet))) = _
    rw [← US.map_comp]
    exact congrArg US.map ((qBaseAdjU.homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _))
  refine (congrArg (· ≫ (qBase.sheafPushforwardContinuous (Type (u + 1)) KS KX).map σXSet)
    hLHS_simp).trans ?_
  exact spaceEtale_sectionwise_eq q rX rS hr Bsite hSB hSX hSS

end HodgeAtoms.Stack
