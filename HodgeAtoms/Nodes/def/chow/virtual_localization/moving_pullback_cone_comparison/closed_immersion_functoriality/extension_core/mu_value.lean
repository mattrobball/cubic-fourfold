module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.class_map
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.ideal_value
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.top_ring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.frame_sum_model
public section
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.SchemeEtaleZariski
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [-instance] instHasWeakSheafifyAddCommGrpCat_hodgeAtoms
attribute [local instance high] CategoryTheory.Limits.hasFiniteLimits_of_hasCountableLimits
attribute [local irreducible] inducedEtaleRingedToposMorphism Sheaf.modulePullback
set_option quotPrecheck false in
local notation "OpenAt" P:arg W:arg =>
  let Y := (schemeStack P).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
  (zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale).obj W

theorem coneSpecialization_muValue {F X S : StackInGroupoids.{0}}
    {i : StackInGroupoids.Hom F X} {p : StackInGroupoids.Hom X S} {q : StackInGroupoids.Hom F S}
    {e : i ≫ p ≅ q ≫ 𝟙 S.toSchPseudofunctor}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    {W : RelativeConeEmbeddingChart p} {V : RelativeConeEmbeddingChart q}
    (sq : EmbeddingChartMorphism (g := i) (i := 𝟙 S.toSchPseudofunctor) e W V)
    (N : DifferentialStackModules (schemeStack V.U))
    (r : uliftModulePresheaf.{1} V.U.ringCatSheaf.obj ((Scheme.Modules.pullback sq.h).obj sq.h.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf V.U N) :
    let U := normalSheafChartEtaleObject V
    let T := normalSheafChartEtaleObject W
    let a : ((sectionPairFunctor i hX hF).obj T.object).obj.obj (op U.object) :=
      ⟨AlgSpace.ofScheme.map sq.h, Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})
        (eqToIso (schemeStackMap_def sq.h).symm) W.toSource ≪≫ sq.c₁.symm⟩
    let hT : IsDeligneMumford (schemeStack W.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.U)
    let hU : IsDeligneMumford (schemeStack V.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj V.U)
    let gi := inducedEtaleRingedToposMorphism i hX hF
    let gi' := inducedEtaleRingedToposMorphism (schemeStackMap sq.h) hT hU
    let gt := inducedEtaleRingedToposMorphism W.toSource hX hT
    let gu := inducedEtaleRingedToposMorphism V.toSource hF hU
    let E := etaleRingedToposSquareIso hF hX hU hT i W.toSource V.toSource (schemeStackMap sq.h) sq.c₁
    let base := Sheaf.RingedToposMorphism.squareBaseRingMap gi gi' gt gu E
    let Q := cotangentKernelInQuotientRing.{1} gi.structureMap
    let Q' := cotangentKernelInQuotientRing.{1} gi'.structureMap
    let A := (Sheaf.ringedInverseImage gi'.geometric).obj (structureSheafCommRing (schemeStack W.U).toSchPseudofunctor)
    let invIm : Sheaf.RingedToposMorphism (structureSheafCommRing (schemeStack W.U).toSchPseudofunctor) A :=
      ⟨gi'.geometric, 𝟙 A⟩
    let IE := (normalChartEtaleModule W.U).obj sq.h.ker.sheaf
    ∀ (rT : uliftModulePresheaf.{1} W.U.ringCatSheaf.obj sq.h.ker.sheaf.val ≅ schemeEtaleZariskiModulePresheaf W.U IE)
      (k : (Sheaf.modulePullback.{1} _ _ invIm).obj IE ≅ cotangentKernelInSourceRing.{1} gi'.structureMap)
      (m : (Sheaf.modulePullback.{1} _ _ gi').obj IE ⟶ Q') (c : Q' ≅ N)
      (cb : (Sheaf.modulePullback.{1} _ _ gu).obj Q ⟶ Q'),
      isChartEtaleModuleComparison W.U sq.h.ker.sheaf IE rT (𝟙 _) →
      isChartCotangentKernelComparison sq.h k → isChartConormalModuleMap sq.h k m →
      isChartModulePullbackMap sq.h sq.h.ker.sheaf IE N rT r (m ≫ c.hom) →
      (∀ (Z : AlgebraicSpaceEtaleObject F.toSchPseudofunctor)
        (O : AlgebraicSpaceEtaleObject (schemeStack V.U).toSchPseudofunctor)
        (p : (gu.geometric.L.obj ((presheafToSheaf (etaleTopology F.toSchPseudofunctor)
          (Type 1)).obj (yoneda.obj Z))).obj.obj (op O))
        (s : (cotangentKernelInSourceRing.{1} gi.structureMap).val.obj (op Z))
        (s' : (cotangentKernelInSourceRing.{1} gi'.structureMap).val.obj (op O)),
        cotangentKernelSectionValue gi'.structureMap s' =
          cotangentPulledBackRingSections gu.geometric base.1 p (cotangentKernelSectionValue gi.structureMap s) →
        (cb.val.app (op O)).hom (modulePullbackPointValue gu Q p (cotangentKernelSectionClass gi.structureMap s)) =
          cotangentKernelSectionClass gi'.structureMap s') →
      let μ := (Sheaf.modulePullback.{1} _ _ gu).map (eqToHom (dmConormalModule_def i hX hF)) ≫ cb ≫ c.hom
      let O := OpenAt V.U ⊤
      let f := ((sliceChartFunctor hF U.object).obj O).hom
      let pt : (sectionPairPresheaf V.toSource U.object hF hU).obj (op O) :=
        ⟨EtaleSiteHom.φ f, (EtaleSiteHom.iso f).symm⟩
      ∀ (σ : Γ(sq.h.ker.sheaf, ⊤)) (w : (cotangentKernelInSourceRing.{1} gi.structureMap).val.obj (op U.object)),
        dmConormalKernelInclusion i hX hF U.object w =
          dmConormalPulledBackFunction i hX hF (dmSectionPairPoint i hX hF a)
            (dmChartFunction T (sq.h.ker.sheafι.app ⊤ σ)) →
        μ.val.app (op O) (etaleSectionPullbackPub V.toSource hF hU (dmConormalModule i hX hF)
          U.object O pt (dmConormalClass i hX hF U.object w)) =
          cast (etaleZariskiDirectImage_obj_eq_top V.U N ⊤)
            (r.hom.app (op ⊤) (ULift.up (sq.h.pullbackSections sq.h.ker.sheaf ⊤ σ))) := by
  intro U T a hT hU gi gi' gt gu E base Q Q' A invIm IE rT k m c cb hE hk hm hp hcb μ O f pt σ w hw
  let O₁ := OpenAt W.U ⊤
  let v : (sectionPairPresheaf (schemeStackMap sq.h) O₁ hT hU).obj (op O) :=
    (((schemeEtaleZariskiOpenPullback sq.h).choose.inv.app ⊤).app (op O)) (𝟙 O)
  obtain ⟨s,hs,hcl⟩ := coneSpecialization_idealValue sq.h N r rT k m c hE hk hm hp σ v
  let z := sq.h.ker.sheafι.app ⊤ σ
  have hr := coneSpecialization_ringSquare hX hF sq O₁ O v (dmChartFunction T z)
  have hv := (coneSpecialization_classValue i hX hF U.object w).1.trans hw
  have hx := hcb U.object O (dmSectionPairPoint V.toSource hF hU pt) w s
    (hs.trans ((congrArg (cotangentPulledBackRingSections gi'.geometric (𝟙 _)
      (dmSectionPairPoint (schemeStackMap sq.h) hT hU v)) (coneSpecialization_topRing hX W z).symm).trans
      (hr.symm.trans (congrArg (cotangentPulledBackRingSections gu.geometric base.1
        (dmSectionPairPoint V.toSource hF hU pt)) hv.symm))))
  have h := coneSpecialization_classMap hF hX hU i V.toSource U.object O pt N (cb ≫ c.hom) w
  exact h.trans ((congrArg (c.hom.val.app (op O)) hx).trans hcl)
end HodgeAtoms.Stack
