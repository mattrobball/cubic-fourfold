module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.match_q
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

attribute [local instance] etaleSite_hasPullbacks
set_option cleanup.letToHave false
theorem coneSpecialization_matchLocal {F X S : StackInGroupoids.{0}}
    {i : StackInGroupoids.Hom F X} {p : StackInGroupoids.Hom X S} {q : StackInGroupoids.Hom F S}
    {e : i ≫ p ≅ q ≫ 𝟙 S.toSchPseudofunctor}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    {W : RelativeConeEmbeddingChart p} {V : RelativeConeEmbeddingChart q}
    (sq : EmbeddingChartMorphism (g := i) (i := 𝟙 S.toSchPseudofunctor) e W V)
    (N : DifferentialStackModules (schemeStack V.U))
    (r : uliftModulePresheaf.{1} V.U.ringCatSheaf.obj ((Scheme.Modules.pullback sq.h).obj sq.h.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf V.U N) :
    letI U := normalSheafChartEtaleObject V
    letI T := normalSheafChartEtaleObject W
    letI a : ((sectionPairFunctor i hX hF).obj T.object).obj.obj (op U.object) :=
      ⟨AlgSpace.ofScheme.map sq.h, Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})
        (eqToIso (schemeStackMap_def sq.h).symm) W.toSource ≪≫ sq.c₁.symm⟩
    letI hT : IsDeligneMumford (schemeStack W.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.U)
    letI hU : IsDeligneMumford (schemeStack V.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj V.U)
    letI gi := inducedEtaleRingedToposMorphism i hX hF
    letI gi' := inducedEtaleRingedToposMorphism (schemeStackMap sq.h) hT hU
    letI gt := inducedEtaleRingedToposMorphism W.toSource hX hT
    letI gu := inducedEtaleRingedToposMorphism V.toSource hF hU
    letI E := etaleRingedToposSquareIso hF hX hU hT i W.toSource V.toSource (schemeStackMap sq.h) sq.c₁
    letI base := Sheaf.RingedToposMorphism.squareBaseRingMap gi gi' gt gu E
    letI Q := cotangentKernelInQuotientRing.{1} gi.structureMap
    letI Q' := cotangentKernelInQuotientRing.{1} gi'.structureMap
    letI A := (Sheaf.ringedInverseImage gi'.geometric).obj (structureSheafCommRing (schemeStack W.U).toSchPseudofunctor)
    letI invIm : Sheaf.RingedToposMorphism (structureSheafCommRing (schemeStack W.U).toSchPseudofunctor) A :=
      ⟨gi'.geometric, 𝟙 A⟩
    letI IE := (normalChartEtaleModule W.U).obj sq.h.ker.sheaf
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
      letI μ := (Sheaf.modulePullback.{1} _ _ gu).map (eqToHom (dmConormalModule_def i hX hF)) ≫ cb ≫ c.hom
      letI trivialChart := ((schemeEtaleComparisonFunctor V.U).obj (Scheme.Etale.mk (𝟙 V.U))).object
      letI O := (zariskiRestrictionSiteFunctor (schemeStack V.U).toSchPseudofunctor V.U
        trivialChart.v trivialChart.isEtale).obj ⊤
      letI f := ((sliceChartFunctor hF U.object).obj O).hom
      letI pt : (sectionPairPresheaf V.toSource U.object hF hU).obj (op O) :=
        ⟨EtaleSiteHom.φ f, (EtaleSiteHom.iso f).symm⟩
      letI G := inducedEtaleRingedToposMorphism (schemeStackMap (𝟙 V.U)) hU hU
      letI H := Sheaf.modulePullback.{1} _ _ G
      letI P := Sheaf.modulePullback.{1} _ _ gu
      letI C := dmConormalModule i hX hF
      letI eps := etaleZariskiRingedToposMorphism V.U
      letI uD := eqToIso (Sheaf.moduleDirectImage_comp_underlying eps)
      ∀ (r₀ : W.U ⟶ V.P) (M : DifferentialStackModules (schemeStack V.U))
        (model : uliftModulePresheaf.{1} V.U.ringCatSheaf.obj ((Scheme.Modules.pullback V.i).obj V.i.ker.sheaf).val ≅
          schemeEtaleZariskiModulePresheaf V.U M)
        (b : H.obj M ⟶ N) (d : M ⟶ H.obj M)
        (v : (sectionPairPresheaf (schemeStackMap (𝟙 V.U)) O hU hU).obj (op O))
        (_ : ∀ x : M.val.obj (op O), d.val.app (op O) x =
          etaleSectionPullbackPub (schemeStackMap (𝟙 V.U)) hU hU M O O v x)
        (q₁ : M ⟶ P.obj C) (_ : q₁ ≫ μ = d ≫ b)
        (_ : ∀ (x : Γ(V.i.ker.sheaf, ⊤)) (z : Γ(sq.h.ker.sheaf, ⊤)),
          sq.h.ker.sheafι.app ⊤ z = r₀.app ⊤ (V.i.ker.sheafι.app ⊤ x) →
          HEq (r.hom.app (op ⊤) (ULift.up (sq.h.pullbackSections sq.h.ker.sheaf ⊤ z)))
            (chartMateSection (𝟙 V.U) ((Sheaf.modulePullbackDirectImageAdjunction _ _ G).homEquiv M N b) ⊤
              (model.hom.app (op ⊤) (ULift.up (V.i.pullbackSections V.i.ker.sheaf ⊤ x)))))
        (Y : DifferentialStackModules F) (α : Y ⟶ C)
        (γ : P.obj Y ⟶ M) (_ : γ ≫ q₁ = P.map α)
        (t : Y.val.obj (op U.object)) (lift : Γ(V.i.ker.sheaf, ⊤))
        (z σ : Γ(sq.h.ker.sheaf, ⊤)) (_ : sq.h.ker.sheafι.app ⊤ z = r₀.app ⊤ (V.i.ker.sheafι.app ⊤ lift))
        (s : (cotangentKernelInSourceRing.{1} gi.structureMap).val.obj (op U.object)),
        dmConormalKernelInclusion i hX hF U.object s =
          dmConormalPulledBackFunction i hX hF (dmSectionPairPoint i hX hF a)
            (dmChartFunction T (sq.h.ker.sheafι.app ⊤ σ)) →
        α.val.app (op U.object) t = dmConormalClass i hX hF U.object s →
        γ.val.app (op O) (etaleSectionPullbackPub V.toSource hF hU Y U.object O pt t) =
          (uD.hom.app M).hom.app (op (AsSmall.equiv.functor.obj ⊤))
            (model.hom.app (op ⊤) (ULift.up (V.i.pullbackSections V.i.ker.sheaf ⊤ lift))) →
        sq.h.pullbackSections sq.h.ker.sheaf ⊤ z = sq.h.pullbackSections sq.h.ker.sheaf ⊤ σ := by
  intro rT k m c cb hE hk hm hp hcb r₀ M model b d v hv q₁ hproj hsec Y α γ hγ t lift z σ ha s hw hl hev
  have hx := coneSpecialization_muValue (i := i) (p := p) (q := q) (e := e) (W := W) (V := V)
    hF hX sq N r rT k m c cb hE hk hm hp hcb σ s hw
  refine coneSpecialization_matchQ sq.h hF V.toSource (normalSheafChartEtaleObject V).object α t M N r _ γ q₁ _ b d v hv
    (model.hom.app (op ⊤) (ULift.up (V.i.pullbackSections V.i.ker.sheaf ⊤ lift)))
    z σ hγ hproj hev (hsec lift z ha) ?_
  rw [hl]
  exact hx
end HodgeAtoms.Stack
