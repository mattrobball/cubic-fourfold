module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.smoothChartChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.closedChartProjection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartOverSchemeCoefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartCochainMates
public noncomputable section

namespace HodgeAtoms.Stack.CotangentLocal

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

set_option quotPrecheck false


local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "ER" X:arg => structureSheafCommRing (schemeStack X).toSchPseudofunctor
local notation "ModE" X:arg => SheafOfModules.{1} (ringCatSheaf (ER X))
local notation "η[" i "," X "," Y "]" => inducedEtaleRingedToposMorphism
  (schemeStackMap i) (SDM X) (SDM Y)
local notation "pb[" i "," X "," Y "]" => Sheaf.modulePullback _ _ η[i,X,Y]
attribute [local instance 1200] CategoryTheory.instHasWeakSheafifyOfHasSheafify
attribute [local instance 1100] CategoryTheory.Limits.hasFiniteLimits_of_hasCountableLimits
attribute [local irreducible] inducedEtaleRingedToposMorphism Sheaf.modulePullback

local notation "H₀" => DerivedCategory.homologyFunctor _ (0 : ℤ)
local notation "DP[" i "," X "," Y "]" => ringedToposTotalLeftPullback _ _ η[i,X,Y]
local notation "SmallRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

local notation "DMs" P:arg => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)

/- The locally small derived category on the small étale site of a scheme, written as in
`IsChartCotangentDifferential`, so that the chosen cotangent sheaves agree. -/
set_option quotPrecheck false in
local notation "Loc" P:arg =>
  (letI := derivedSheafLocallySmall.{1} (ringCatSheaf (SmallRing P))
   MorphismProperty.hasLocalizationOfLocallySmall
    (HomologicalComplex.quasiIso (SheafOfModules.{1} (ringCatSheaf (SmallRing P)))
      (ComplexShape.up ℤ))
    (@DerivedCategory.Q _ _ _
      (HasDerivedCategory.standard (SheafOfModules.{1} (ringCatSheaf (SmallRing P))))))


open Bicategory
attribute [local irreducible] ringedToposTotalLeftPullback ringedToposDerivedPullbackSquareIso
set_option allowUnsafeReducibility true in
attribute [local reducible] CategoryTheory.Arrow.mk

set_option cleanup.letToHave false in
theorem chartSchemeConormalMap_change {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (mc : ∀ {V W Y : Scheme.{0}} (f : V ⟶ W) (g : W ⟶ Y),
      (show (schemeStack V).toSchPseudofunctor ⟶ (schemeStack Y).toSchPseudofunctor
        from schemeStackMap (f ≫ g)) ≅ schemeStackMap f ≫ schemeStackMap g)
    (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S) (A : RelativeDmCotangentPresentation p) (u v : RelativeConeEmbeddingChart p)
    (kc : NormalSheafChartChange p mc v u)
    (AU : RelativeDmCotangentPresentation (u.toSource.vcomp p))
    (atlas : SmoothAtlas S.toSchPseudofunctor) (AV : RelativeDmCotangentPresentation (v.toSource.vcomp p)) :
    let U := (normalSheafChartEtaleObject u).object
    let V := (normalSheafChartEtaleObject v).object
    let hU : IsDeligneMumford (schemeStack u.U) := algebraicSpace_isDeligneMumford U.V
    let hV : IsDeligneMumford (schemeStack v.U) := algebraicSpace_isDeligneMumford V.V
    let RX := structureSheafCommRing X.toSchPseudofunctor
    let RU := structureSheafCommRing (schemeStack u.U).toSchPseudofunctor
    let RV := structureSheafCommRing (schemeStack v.U).toSchPseudofunctor
    let T : SheafOfModules.{1} (ringCatSheaf (RX.over U)) ⥤
        SheafOfModules.{1} (ringCatSheaf RU) := normalChartSliceModules hX U
    let S₁ : SheafOfModules.{1} (ringCatSheaf (RX.over V)) ⥤
        SheafOfModules.{1} (ringCatSheaf RV) := normalChartSliceModules hX V
    let P : SheafOfModules.{1} (ringCatSheaf RX) ⥤ SheafOfModules.{1} (ringCatSheaf (RX.over U)) := SheafOfModules.overFunctor.{1} (ringCatSheaf RX) U
    let P' : SheafOfModules.{1} (ringCatSheaf RX) ⥤ SheafOfModules.{1} (ringCatSheaf (RX.over V)) := SheafOfModules.overFunctor.{1} (ringCatSheaf RX) V
    ∀ [locX : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf RX))]
      [locU : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf RU))]
      [locV : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf RV))]
      [locA : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (RX.over U)))]
      [locB : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (RX.over V)))]
      [PreservesFiniteLimits P] [PreservesFiniteColimits P] [P.Additive]
      [PreservesFiniteLimits P'] [PreservesFiniteColimits P'] [P'.Additive]
      [lT : PreservesFiniteLimits T] [cT : PreservesFiniteColimits T] [aT : T.Additive]
      [lS : PreservesFiniteLimits S₁] [cS : PreservesFiniteColimits S₁] [aS : S₁.Additive],
    letI : HasDerivedCategory.{1} (SheafOfModules.{1} ((ringCatSheaf RX).over U)) := locA
    letI : HasDerivedCategory.{1} (SheafOfModules.{1} ((ringCatSheaf RX).over V)) := locB
    ∀ (b : dmStackDerivedPullback u.toSource hX hU ≅ P.mapDerivedCategory ⋙ T.mapDerivedCategory)
      (b' : dmStackDerivedPullback v.toSource hX hV ≅ P'.mapDerivedCategory ⋙ S₁.mapDerivedCategory),
    letI : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing (schemeStack u.U).toSchPseudofunctor))) := locU
    letI : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing (schemeStack v.U).toSchPseudofunctor))) := locV
    let f : (schemeStack v.U).toSchPseudofunctor ⟶ (schemeStack u.U).toSchPseudofunctor := schemeStackMap kc.ambient.chartMap
    let e : f ≫ (u.toSource.vcomp p) ≅ (v.toSource.vcomp p) ≫ (𝟙 S.toSchPseudofunctor) :=
      (Bicategory.associator (a := (schemeStack v.U).toSchPseudofunctor) (b := (schemeStack u.U).toSchPseudofunctor) (c := X.toSchPseudofunctor) (d := S.toSchPseudofunctor) f u.toSource p).symm ≪≫ (whiskerRightIso kc.sourceCell.symm p) ≪≫
        (Bicategory.rightUnitor (a := (schemeStack v.U).toSchPseudofunctor) (b := S.toSchPseudofunctor) (v.toSource.vcomp p)).symm
    let δU := (@RelativeDmCotangentDescent (schemeStack u.U) S (schemeStack v.U) S hU hV hS hS (u.toSource.vcomp p)
      (v.toSource.vcomp p) f (𝟙 S.toSchPseudofunctor) e AU AV locU locV).val

    let K := A.cotangentObject hX hS
    ∀       {a : Arrow (SheafOfModules.{1} (ringCatSheaf (RX.over U)))} {a' : Arrow (SheafOfModules.{1} (ringCatSheaf (RX.over V)))},
    let n : ℤ := -1
    let X := (cochainDoubleFunctor (SheafOfModules.{1} (ringCatSheaf (RX.over U))) n).obj a
    let X' := (cochainDoubleFunctor (SheafOfModules.{1} (ringCatSheaf (RX.over V))) n).obj a'
    ∀ (c : P.mapDerivedCategory.obj K ⟶ DerivedCategory.Q.obj X) (c' : P'.mapDerivedCategory.obj K ⟶ DerivedCategory.Q.obj X'),
    let R₁ := structureSheafCommRing (schemeStack u.U).toSchPseudofunctor
    let R₂ := structureSheafCommRing (schemeStack v.U).toSchPseudofunctor
    let ηh := inducedEtaleRingedToposMorphism (schemeStackMap kc.ambient.chartMap) hU hV
    let W := Sheaf.modulePullback R₁ R₂ ηh
    letI : W.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ ηh).choose
    let M₁ := SheafOfModules.{1} (ringCatSheaf R₁)
    let M₂ := SheafOfModules.{1} (ringCatSheaf R₂)
    let d : T.obj a.left ⟶ T.obj a.right := T.map a.hom
    let d' : S₁.obj a'.left ⟶ S₁.obj a'.right := S₁.map a'.hom
    let χ : AU.cotangentObject hU hS ⟶ DerivedCategory.Q.obj ((cochainDoubleFunctor M₁ n).obj (Arrow.mk d)) :=
      @chartSchemeConormalMap _ _ _ hX hS A u AU locX locU locA _ _ _ lT cT aT b a c
    let χ' : AV.cotangentObject hV hS ⟶ DerivedCategory.Q.obj ((cochainDoubleFunctor M₂ n).obj (Arrow.mk d')) :=
      @chartSchemeConormalMap _ _ _ hX hS A v AV locX locV locB _ _ _ lS cS aS b' a' c'
    ∀ (kl : (pb[kc.ambient.chartMap,u.U,v.U]).obj (T.obj a.left) ⟶ S₁.obj a'.left)
      (kr : (pb[kc.ambient.chartMap,u.U,v.U]).obj (T.obj a.right) ⟶ S₁.obj a'.right)
      (hw : kl ≫ d' = W.map d ≫ kr),
    let U := AU
    let V := AV
    let K := T.obj a.left
    let K' := S₁.obj a'.left
    let G := T.obj a.right
    let G' := S₁.obj a'.right
  letI := Loc u.P
  letI := Loc v.P
  let A := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack u.P) (S := S) (f := u.toTarget)
    (DMs u.P) hS atlas
  let A' := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack v.P) (S := S) (f := v.toTarget)
    (DMs v.P) hS atlas
  let L := @RelativeDmCotangentPresentation.cotangentObject (schemeStack u.P) S u.toTarget (DMs u.P) hS A (Loc u.P)
  let L' := @RelativeDmCotangentPresentation.cotangentObject (schemeStack v.P) S v.toTarget (DMs v.P) hS A'
    (Loc v.P)
  let hΩ := @smoothSchemeCotangentDegreeZero S hS u.P u.toTarget (DMs u.P) u.smooth (hS.diagonal u.P u.toTarget) atlas (Loc u.P)
  let hΩ' := @smoothSchemeCotangentDegreeZero S hS v.P v.toTarget (DMs v.P) v.smooth (hS.diagonal v.P v.toTarget) atlas (Loc v.P)
  let Ω : u.P.Modules := hΩ.choose
  let Ω' : v.P.Modules := hΩ'.choose
  let baseIso : uliftModulePresheaf.{1} u.P.ringCatSheaf.obj Ω.val ≅ schemeEtaleZariskiModulePresheaf u.P
      ((@DerivedCategory.homologyFunctor _ _ _ (Loc u.P) 0).obj L) := hΩ.choose_spec.2.some
  let b' : uliftModulePresheaf.{1} v.P.ringCatSheaf.obj Ω'.val ≅ schemeEtaleZariskiModulePresheaf v.P
      ((@DerivedCategory.homologyFunctor _ _ _ (Loc v.P) 0).obj L') := hΩ'.choose_spec.2.some
  ∀ (dG : (Scheme.Modules.pullback kc.ambient.chartMap).obj ((Scheme.Modules.pullback u.i).obj Ω) ⟶
        (Scheme.Modules.pullback v.i).obj Ω')
    (_hg : IsInducedCotangentTransition hS atlas u.i v.i kc.ambient.chartMap kc.ambient.ambientMap u.toTarget v.toTarget u.smooth v.smooth kc.ambient.overTarget
      kc.ambient.commutingSquare _ _ dG)
    (c : uliftModulePresheaf.{1} u.U.ringCatSheaf.obj ((Scheme.Modules.pullback u.i).obj Ω).val ≅
      schemeEtaleZariskiModulePresheaf u.U G)
    (c' : uliftModulePresheaf.{1} v.U.ringCatSheaf.obj ((Scheme.Modules.pullback v.i).obj Ω').val ≅
      schemeEtaleZariskiModulePresheaf v.U G')
    (m : (pb[u.i,u.P,u.U]).obj ((H₀).obj L) ⟶ G) (m' : (pb[v.i,v.P,v.U]).obj ((H₀).obj L') ⟶ G')

    (t : uliftModulePresheaf.{1} u.U.ringCatSheaf.obj ((Scheme.Modules.pullback u.i).obj u.i.ker.sheaf).val ≅ schemeEtaleZariskiModulePresheaf u.U K)
    (t' : uliftModulePresheaf.{1} v.U.ringCatSheaf.obj ((Scheme.Modules.pullback v.i).obj v.i.ker.sheaf).val ≅ schemeEtaleZariskiModulePresheaf v.U K')
    (T : RelativeDmCotangentPresentation (schemeStackMap u.i))
    (T' : RelativeDmCotangentPresentation (schemeStackMap v.i)),
    let C := A'
    let hX : IsDeligneMumford (schemeStack u.P) := DMs u.P
    let hY : IsDeligneMumford (schemeStack v.P) := DMs v.P
    let hU : IsDeligneMumford (schemeStack u.U) := DMs u.U
    let hV : IsDeligneMumford (schemeStack v.U) := DMs v.U
    let b := 𝟙 S.toSchPseudofunctor
    let rep {Y Z : Scheme.{0}} (f : Y ⟶ Z) :
        (schemeStack Y).toSchPseudofunctor ⟶ (schemeStack Z).toSchPseudofunctor := schemeStackMap f
    let ei := u.overTarget ≪≫ (Bicategory.rightUnitor (a := (schemeStack u.U).toSchPseudofunctor)
      (b := S.toSchPseudofunctor) (u.toSource.vcomp p)).symm
    let ej := v.overTarget ≪≫ (Bicategory.rightUnitor (a := (schemeStack v.U).toSchPseudofunctor)
      (b := S.toSchPseudofunctor) (v.toSource.vcomp p)).symm
    let ηH := η[kc.ambient.chartMap,u.U,v.U]
    ∀
      (sm : (DP[u.i,u.P,u.U]).obj L ≅ (DerivedCategory.singleFunctor _ 0).obj G)
      (sm' : (DP[v.i,v.P,v.U]).obj L' ≅ (DerivedCategory.singleFunctor _ 0).obj G')
      (closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj (T.cotangentObject hU hX.isAlgebraicStack) ≅
        ((DerivedCategory.singleFunctor _ 0).obj K)⟦(1 : ℤ)⟧)
      (closed' : (DerivedCategory.TStructure.t.truncGE (-1)).obj (T'.cotangentObject hV hY.isAlgebraicStack) ≅
        ((DerivedCategory.singleFunctor _ 0).obj K')⟦(1 : ℤ)⟧),
    (∃ (B : RelativeDmCotangentPresentation (u.toSource.vcomp p))
      (I : RelativeDmCotangentPresentationMap A B (rep u.i) b ei),
      IsIso I.baseMap ∧ IsTwoCartesian B.source.map (rep I.sourceMap) (rep u.i) A.source.map ∧
      chartCochainAt hS u hU hX A U T d sm closed χ B I) →
    (∀ (C' : RelativeDmCotangentPresentation v.toTarget),
      Nonempty (RelativeDmCotangentPresentationMap C C'
        (𝟙 (schemeStack v.P).toSchPseudofunctor) b
        ((Bicategory.leftUnitor (a := (schemeStack v.P).toSchPseudofunctor)
          (b := S.toSchPseudofunctor) v.toTarget) ≪≫
         (Bicategory.rightUnitor (a := (schemeStack v.P).toSchPseudofunctor)
          (b := S.toSchPseudofunctor) v.toTarget).symm)) →
      let i := dmCotangentIdentitySquareIso hY hS v.toTarget C C'
      let sm₂ := ((dmStackDerivedPullback (rep v.i) hY hV).mapIso i.symm) ≪≫ sm'
      ∃ (D : RelativeDmCotangentPresentation (v.toSource.vcomp p))
        (J : RelativeDmCotangentPresentationMap C' D (rep v.i) b ej),
        chartCochainAt hS v hV hY C' V T' d' sm₂ closed' χ' D J) →
    letI := u.isClosedImmersion
    letI := v.isClosedImmersion
    isChartConormalEnd u.i T K t closed →
    isChartConormalEnd v.i T' K' t' closed' →
    let h := kc.ambient.chartMap
    let f := (Scheme.Modules.pullback h).map u.i.conormalObjIsoPullbackKer.inv ≫
      conormalSquareMap kc.ambient.commutingSquare ≫ v.i.conormalObjIsoPullbackKer.hom
    let mate := (modulePullbackDirectImageAdjunction.{1} _ _ ηH).homEquiv K K' kl
    (∀ (W : u.U.Opens) (x : Γ((Scheme.Modules.pullback u.i).obj u.i.ker.sheaf, W)),
      t'.hom.app (op (h ⁻¹ᵁ W)) (ULift.up (f.app _ (h.pullbackSections _ W x))) =
        chartMateSection h mate W (t.hom.app (op W) (ULift.up x))) →
    ∀
    (_hs : isChartSmoothEnd η[u.i,u.P,u.U] L G m sm)
    (_hs' : isChartSmoothEnd η[v.i,v.P,v.U] L' G' m' sm')
    (_hm : isChartModulePullbackMap u.i Ω ((H₀).obj L) G baseIso c m)
    (_hm' : isChartModulePullbackMap v.i Ω' ((H₀).obj L') G' b' c' m')
    (_hk : ∀ (W : u.U.Opens) (x : Γ((Scheme.Modules.pullback u.i).obj Ω, W)),
      c'.hom.app (op (kc.ambient.chartMap ⁻¹ᵁ W)) (ULift.up (dG.app _
        (kc.ambient.chartMap.pullbackSections ((Scheme.Modules.pullback u.i).obj Ω) W x))) =
        chartMateSection kc.ambient.chartMap ((modulePullbackDirectImageAdjunction _ _ η[kc.ambient.chartMap,u.U,v.U]).homEquiv _ _ kr)
          W (c.hom.app (op W) (ULift.up x))),
    (Sheaf.ringedToposTotalLeftPullback R₁ R₂ ηh).map χ ≫ (Sheaf.ringedToposPullbackCochainComparison R₁ R₂ ηh).app
        ((cochainDoubleFunctor M₁ n).obj (Arrow.mk d)) ≫ DerivedCategory.Q.map
        ((cochainDoubleFunctorMapComplexIso W n).inv.app (Arrow.mk d) ≫
          (cochainDoubleFunctor M₂ n).map (Arrow.homMk (f := Arrow.mk (W.map d)) (g := Arrow.mk d') kl kr hw)) = δU ≫ χ' := by
  refine fun locX locU locV locA locB l₁ c₁ a₁ l₂ c₂ a₂ lt ct at₁ ls cs as₁ b b' {a a'} x x' kl kr hw =>
    fun dG hG c c' m m' t t' T T' sm sm' cl cl' hu hv hc hc' hl hs hs' hm hm' hr => ?_
  -- Passing @mc keeps both section identities syntactically identical after specialization.
  exact @chartCochainAt_change_of_mates X S p @mc u v kc hS atlas locU locV dG hG _ _
    c c' m m' _ _ t t' AU AV T T'
    ((normalChartSliceModules hX (normalSheafChartEtaleObject u).object).map a.hom)
    ((normalChartSliceModules hX (normalSheafChartEtaleObject v).object).map a'.hom)
    kl kr hw sm sm' cl cl' _ _ hu hv hc hc' hl hs hs' hm hm' hr
end HodgeAtoms.Stack.CotangentLocal
