module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.smoothChartChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.closedChartProjection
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
/-- The cochain comparisons commute with a change of embedding charts if the
two module maps act on sections by the conormal and cotangent transitions. -/
theorem chartCochainAt_change_of_mates {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (mc : ∀ {V W Y : Scheme.{0}} (f : V ⟶ W) (g : W ⟶ Y),
      (show (schemeStack V).toSchPseudofunctor ⟶ (schemeStack Y).toSchPseudofunctor
        from schemeStackMap (f ≫ g)) ≅ schemeStackMap f ≫ schemeStackMap g)
    (u v : RelativeConeEmbeddingChart p) (kc : NormalSheafChartChange p mc v u)
    (hS : IsAlgebraicStack S) (atlas : SmoothAtlas S.toSchPseudofunctor)
    [HasDerivedCategory.{1} (ModE u.U)] [HasDerivedCategory.{1} (ModE v.U)] :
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
    (G : ModE u.U) (G' : ModE v.U)
    (c : uliftModulePresheaf.{1} u.U.ringCatSheaf.obj ((Scheme.Modules.pullback u.i).obj Ω).val ≅
      schemeEtaleZariskiModulePresheaf u.U G)
    (c' : uliftModulePresheaf.{1} v.U.ringCatSheaf.obj ((Scheme.Modules.pullback v.i).obj Ω').val ≅
      schemeEtaleZariskiModulePresheaf v.U G')
    (m : (pb[u.i,u.P,u.U]).obj ((H₀).obj L) ⟶ G) (m' : (pb[v.i,v.P,v.U]).obj ((H₀).obj L') ⟶ G')

    (K : ModE u.U) (K' : ModE v.U)
    (t : uliftModulePresheaf.{1} u.U.ringCatSheaf.obj ((Scheme.Modules.pullback u.i).obj u.i.ker.sheaf).val ≅ schemeEtaleZariskiModulePresheaf u.U K)
    (t' : uliftModulePresheaf.{1} v.U.ringCatSheaf.obj ((Scheme.Modules.pullback v.i).obj v.i.ker.sheaf).val ≅ schemeEtaleZariskiModulePresheaf v.U K')
    (U : RelativeDmCotangentPresentation (u.toSource.vcomp p))
    (V : RelativeDmCotangentPresentation (v.toSource.vcomp p))
    (T : RelativeDmCotangentPresentation (schemeStackMap u.i))
    (T' : RelativeDmCotangentPresentation (schemeStackMap v.i))
    (d : K ⟶ G) (d' : K' ⟶ G'),
    let C := A'
    let hX : IsDeligneMumford (schemeStack u.P) := DMs u.P
    let hY : IsDeligneMumford (schemeStack v.P) := DMs v.P
    let hU : IsDeligneMumford (schemeStack u.U) := DMs u.U
    let hV : IsDeligneMumford (schemeStack v.U) := DMs v.U
    let b := 𝟙 S.toSchPseudofunctor
    let rep {Y Z : Scheme.{0}} (f : Y ⟶ Z) :
        (schemeStack Y).toSchPseudofunctor ⟶ (schemeStack Z).toSchPseudofunctor := schemeStackMap f
    let a := kc.ambient
    let ei := u.overTarget ≪≫ (Bicategory.rightUnitor (a := (schemeStack u.U).toSchPseudofunctor)
      (b := S.toSchPseudofunctor) (u.toSource.vcomp p)).symm
    let ej := v.overTarget ≪≫ (Bicategory.rightUnitor (a := (schemeStack v.U).toSchPseudofunctor)
      (b := S.toSchPseudofunctor) (v.toSource.vcomp p)).symm
    let eh := (Bicategory.associator (B := SchPseudofunctor.{0}) (rep a.chartMap) u.toSource p).symm ≪≫
      whiskerRightIso kc.sourceCell.symm p ≪≫ (Bicategory.rightUnitor (a := (schemeStack v.U).toSchPseudofunctor)
      (b := S.toSchPseudofunctor) (v.toSource.vcomp p)).symm
    let ηH := η[kc.ambient.chartMap,u.U,v.U]
    let W := modulePullback (ER u.U) (ER v.U) ηH
    letI : W.Additive := (modulePullback_preserves_kflat_and_quasi_iso _ _ ηH).choose
    let P := ringedToposTotalLeftPullback (ER u.U) (ER v.U) ηH
    ∀ (kl : (pb[kc.ambient.chartMap,u.U,v.U]).obj K ⟶ K') (kr : (pb[kc.ambient.chartMap,u.U,v.U]).obj G ⟶ G') (hw : kl ≫ d' = W.map d ≫ kr)
      (sm : (DP[u.i,u.P,u.U]).obj L ≅ (DerivedCategory.singleFunctor _ 0).obj G)
      (sm' : (DP[v.i,v.P,v.U]).obj L' ≅ (DerivedCategory.singleFunctor _ 0).obj G')
      (closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj (T.cotangentObject hU hX.isAlgebraicStack) ≅
        ((DerivedCategory.singleFunctor _ 0).obj K)⟦(1 : ℤ)⟧)
      (closed' : (DerivedCategory.TStructure.t.truncGE (-1)).obj (T'.cotangentObject hV hY.isAlgebraicStack) ≅
        ((DerivedCategory.singleFunctor _ 0).obj K')⟦(1 : ℤ)⟧)
      (χ : U.cotangentObject hU hS ⟶ DerivedCategory.Q.obj ((cochainDoubleFunctor _ (-1)).obj (Arrow.mk d)))
      (χ' : V.cotangentObject hV hS ⟶ DerivedCategory.Q.obj ((cochainDoubleFunctor _ (-1)).obj (Arrow.mk d'))),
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
    P.map χ ≫ (ringedToposPullbackCochainComparison (ER u.U) (ER v.U) ηH).app
        ((cochainDoubleFunctor _ (-1)).obj (Arrow.mk d)) ≫
      DerivedCategory.Q.map ((cochainDoubleFunctorMapComplexIso W (-1)).inv.app
        (Arrow.mk d) ≫ (cochainDoubleFunctor _ (-1)).map (Arrow.homMk (f := Arrow.mk (W.map d)) (g := Arrow.mk d') kl kr hw)) =
      (RelativeDmCotangentDescent hU hV hS hS (u.toSource.vcomp p) (v.toSource.vcomp p)
        (rep a.chartMap) b eh U V).val ≫ χ' := by

  refine fun dG hG G G' c c' m m' K K' t t' U V T T' d d' kl kr hw sm sm' closed closed' χ χ' hu hv hc hc' hl hs hs' hm hm' hr => ?_
  have hi := u.isClosedImmersion
  have hj := v.isClosedImmersion
  have hd := (RelativeDmCotangentPresentation.ofSmoothAtlas_base (f := v.toTarget) (DMs v.P) hS atlas).trans
    (RelativeDmCotangentPresentation.ofSmoothAtlas_base (f := u.toTarget) (DMs u.P) hS atlas).symm
  refine chartCochainAt_change_of_refinements mc u v kc _ _ hd hS (DMs u.P) (DMs v.P)
    (DMs u.U) (DMs v.U) U V T T' d d' (Arrow.homMk kl kr hw) sm sm' closed closed' χ χ' hu hv ?_ ?_
  · as_aux_lemma =>
      let hX : IsDeligneMumford (schemeStack u.P) := DMs u.P
      let hY : IsDeligneMumford (schemeStack v.P) := DMs v.P
      let hU : IsDeligneMumford (schemeStack u.U) := DMs u.U
      let hV : IsDeligneMumford (schemeStack v.U) := DMs v.U
      let a := kc.ambient
      let m {Y Z : Scheme.{0}} (f : Y ⟶ Z) :
          (schemeStack Y).toSchPseudofunctor ⟶ (schemeStack Z).toSchPseudofunctor := schemeStackMap f
      let ηI := inducedEtaleRingedToposMorphism (m u.i) hX hU
      let ηJ := inducedEtaleRingedToposMorphism (m v.i) hY hV
      let ηG := inducedEtaleRingedToposMorphism (m a.ambientMap) hX hY
      let ηH := inducedEtaleRingedToposMorphism (m a.chartMap) hU hV
      let r := (mc v.i a.ambientMap).symm ≪≫ eqToIso (congrArg m a.commutingSquare) ≪≫ mc a.chartMap u.i
      let top : RingedToposMorphism.Iso (ηI.comp ηH) (ηG.comp ηJ) :=
        (ringedToposIsoSymm (etaleRingedToposCompositionIso (m u.i) (m a.chartMap) hX hU hV)).trans
          ((etaleRingedToposTwoCellIso hX hV r.symm).trans
            (etaleRingedToposCompositionIso (m a.ambientMap) (m v.i) hX hY hV))
      exact closedChartProjection_baseChange kc.ambient.commutingSquare t t' T T' top closed closed' kl hc hc' hl
  · as_aux_lemma =>
      let m₀ {Y Z : Scheme.{0}} (g : Y ⟶ Z) :
          (schemeStack Y).toSchPseudofunctor ⟶ (schemeStack Z).toSchPseudofunctor := schemeStackMap g
      let e := ((mc v.i kc.ambient.ambientMap).symm ≪≫ eqToIso (congrArg m₀ kc.ambient.commutingSquare) ≪≫ mc kc.ambient.chartMap u.i).symm
      let : Smooth kc.ambient.ambientMap := kc.ambient.ambientSmooth
      refine smoothChartProjection_descent hS atlas u.i v.i kc.ambient.chartMap kc.ambient.ambientMap u.toTarget v.toTarget u.smooth v.smooth kc.ambient.overTarget
        kc.ambient.commutingSquare _ _ dG e hG G G' c c' m m' kr sm sm' hs hs' hm hm' rfl rfl ?_
      simpa only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] using hr
end HodgeAtoms.Stack.CotangentLocal
