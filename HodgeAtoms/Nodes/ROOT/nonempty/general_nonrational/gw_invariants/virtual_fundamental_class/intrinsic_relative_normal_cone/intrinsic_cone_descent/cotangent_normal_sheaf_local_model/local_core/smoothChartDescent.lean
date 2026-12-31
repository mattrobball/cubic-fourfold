module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.smoothChartProjection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_chart_homology_finite_locally_free
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_scheme_chart_smooth
public noncomputable section

namespace HodgeAtoms.Stack.CotangentLocal

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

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

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- Base change for the canonical descent morphism with an induced cotangent transition on the chosen chart models.
The two equalities identifying these models transport the given differential to the
pullbacks of ambient differentials. -/
theorem smoothChartProjection_descent {S : StackInGroupoids.{0}} (hS : IsAlgebraicStack S)
    (a : SmoothAtlas S.toSchPseudofunctor) {P P' U U' : Scheme.{0}}
    (i : U ⟶ P) (i' : U' ⟶ P') (h : U' ⟶ U) (q : P' ⟶ P)
    (p : (schemeStack P).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (p' : (schemeStack P').toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (hp : IsRepresentableWith (HoldsViaSome @Smooth) p)
    (hp' : IsRepresentableWith (HoldsViaSome @Smooth) p')
    (overS : (show (schemeStack P').toSchPseudofunctor ⟶ S.toSchPseudofunctor from
        (schemeStackMap q).vcomp p) ≅ p')
    (sq : i' ≫ q = h ≫ i) (H : U.Modules) (H' : U'.Modules)
    (dG : (Scheme.Modules.pullback h).obj H ⟶ H')
    [Flat q] [HasDerivedCategory.{1} (ModE U)] [HasDerivedCategory.{1} (ModE U')]
    (e : (schemeStackMap h ≫ schemeStackMap i :
      (schemeStack U').toSchPseudofunctor ⟶ (schemeStack P).toSchPseudofunctor) ≅
      schemeStackMap i' ≫ schemeStackMap q)
    (hg : IsInducedCotangentTransition hS a i i' h q p p' hp hp' overS sq H H' dG) :
  letI := Loc P
  letI := Loc P'
  let A := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P) (S := S) (f := p)
    (DMs P) hS a
  let A' := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := S) (f := p')
    (DMs P') hS a
  let L := @RelativeDmCotangentPresentation.cotangentObject (schemeStack P) S p (DMs P) hS A (Loc P)
  let L' := @RelativeDmCotangentPresentation.cotangentObject (schemeStack P') S p' (DMs P') hS A'
    (Loc P')
  let hΩ := @smoothSchemeCotangentDegreeZero S hS P p (DMs P) hp (hS.diagonal P p) a (Loc P)
  let hΩ' := @smoothSchemeCotangentDegreeZero S hS P' p' (DMs P') hp' (hS.diagonal P' p') a (Loc P')
  let Ω : P.Modules := hΩ.choose
  let Ω' : P'.Modules := hΩ'.choose
  let b : uliftModulePresheaf.{1} P.ringCatSheaf.obj Ω.val ≅ schemeEtaleZariskiModulePresheaf P
      ((@DerivedCategory.homologyFunctor _ _ _ (Loc P) 0).obj L) := hΩ.choose_spec.2.some
  let b' : uliftModulePresheaf.{1} P'.ringCatSheaf.obj Ω'.val ≅ schemeEtaleZariskiModulePresheaf P'
      ((@DerivedCategory.homologyFunctor _ _ _ (Loc P') 0).obj L') := hΩ'.choose_spec.2.some
  let eg := overS ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) p').symm
  ∀ (G : ModE U) (G' : ModE U')
    (c : uliftModulePresheaf.{1} U.ringCatSheaf.obj ((Scheme.Modules.pullback i).obj Ω).val ≅
      schemeEtaleZariskiModulePresheaf U G)
    (c' : uliftModulePresheaf.{1} U'.ringCatSheaf.obj ((Scheme.Modules.pullback i').obj Ω').val ≅
      schemeEtaleZariskiModulePresheaf U' G')
    (m : (pb[i,P,U]).obj ((H₀).obj L) ⟶ G) (m' : (pb[i',P',U']).obj ((H₀).obj L') ⟶ G')
    (k : (pb[h,U,U']).obj G ⟶ G')
    (s : (DP[i,P,U]).obj L ≅ (DerivedCategory.singleFunctor _ 0).obj G)
    (s' : (DP[i',P',U']).obj L' ≅ (DerivedCategory.singleFunctor _ 0).obj G')
    (_hs : isChartSmoothEnd η[i,P,U] L G m s)
    (_hs' : isChartSmoothEnd η[i',P',U'] L' G' m' s')
    (_hm : isChartModulePullbackMap i Ω ((H₀).obj L) G b c m)
    (_hm' : isChartModulePullbackMap i' Ω' ((H₀).obj L') G' b' c' m')
    (hH : H = (Scheme.Modules.pullback i).obj Ω)
    (hH' : H' = (Scheme.Modules.pullback i').obj Ω')
    (_hk : ∀ (W : U.Opens) (x : Γ((Scheme.Modules.pullback i).obj Ω, W)),
      c'.hom.app (op (h ⁻¹ᵁ W)) (ULift.up (((Scheme.Modules.pullback h).map (eqToHom hH.symm) ≫ dG ≫ eqToHom hH').app _
        (h.pullbackSections _ W x))) =
        chartMateSection h ((modulePullbackDirectImageAdjunction _ _ η[h,U,U']).homEquiv _ _ k)
          W (c.hom.app (op W) (ULift.up x))),
    let δ := (ringedToposIsoSymm (etaleRingedToposCompositionIso (schemeStackMap i)
      (schemeStackMap h) (SDM P) (SDM U) (SDM U'))).trans
      ((etaleRingedToposTwoCellIso (SDM P) (SDM U') e).trans
        (etaleRingedToposCompositionIso (schemeStackMap q) (schemeStackMap i')
          (SDM P) (SDM P') (SDM U')))
    (DP[h,U,U']).map s.hom ≫ ringedToposSinglePullbackComparison η[h,U,U'] 0 G ≫
      (DerivedCategory.singleFunctor _ 0).map k =
      (ringedToposDerivedPullbackSquareIso η[i,P,U] η[i',P',U'] η[q,P,P'] η[h,U,U'] δ).inv.app L ≫
        (DP[i',P',U']).map ((@RelativeDmCotangentDescent (schemeStack P) S (schemeStack P') S (DMs P) (DMs P') hS hS
        p p' (schemeStackMap q) (𝟙 S.toSchPseudofunctor) eg A A' (Loc P) (Loc P')).val) ≫ s'.hom := by
  intro A A' L L' hΩ hΩ' Ω Ω' b b' eg G G' c c' m m' k s s' hs hs' hm hm' hH hH' hk δ
  let := Loc P
  let := Loc P'
  have hM := smoothChartHomologyFiniteLocallyFree hS p (DMs P) hp a
    (smoothSchemeChartSmooth hS p (DMs P) hp (hS.diagonal P p) a)
  refine hg.induced.elim fun dΩ hh => ?_
  refine hh.2.elim fun e₁ hh' => hh'.elim fun e₂ he => ?_
  have hrest : (Scheme.Modules.pullback h).map (eqToHom hH.symm) ≫ dG ≫ eqToHom hH' =
      pullbackAmbientDifferential i i' h q sq Ω Ω' dΩ := by
    rw [he, Category.assoc _ _ (eqToHom hH'), ← Category.assoc, ← CategoryTheory.Functor.map_comp, eqToHom_trans,
      eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc, eqToHom_trans,
      eqToHom_refl, Category.comp_id]
  rw [hrest] at hk
  exact smoothChartProjection_baseChange i i' h q sq e L L' ((@RelativeDmCotangentDescent (schemeStack P) S (schemeStack P') S (DMs P) (DMs P') hS hS
        p p' (schemeStackMap q) (𝟙 S.toSchPseudofunctor) eg A A' (Loc P) (Loc P')).val)
    G G' Ω Ω' dΩ b b' c c' m m' k s s' hs hs' hh.1 hm hm' hM hk

end HodgeAtoms.Stack.CotangentLocal
