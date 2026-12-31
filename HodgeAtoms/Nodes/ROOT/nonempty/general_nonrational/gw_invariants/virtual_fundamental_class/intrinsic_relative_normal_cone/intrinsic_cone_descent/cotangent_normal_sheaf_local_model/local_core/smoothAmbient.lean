module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.smoothSections.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.smoothModuleSquare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.isChartSmoothEnd
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.smoothAmbient.api
public section
namespace HodgeAtoms.Stack.CotangentLocal
open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.SchemeEtaleZariski
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped AlgebraicGeometry
set_option quotPrecheck false
local notation "SmallRing" X:arg => structureSheafCommRing (schemeStack X).toSchPseudofunctor
local notation "H₀" => DerivedCategory.homologyFunctor _ (0 : ℤ)
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false
attribute [local instance 1100] CategoryTheory.Limits.hasFiniteLimits_of_hasCountableLimits
attribute [local irreducible] inducedEtaleRingedToposMorphism Sheaf.modulePullback Sheaf.modulePullbackDirectImageAdjunction

/-- Smooth chart projections commute with base change whenever the module square holds
for the lift of the ambient differential specified on sections. -/
theorem smoothProjection_of_ambient {X Y : Scheme.{0}} (r : Y ⟶ X) [Flat r]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (SmallRing X)))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (SmallRing Y)))]
    (K : DerivedCategory (SheafOfModules.{1} (ringCatSheaf (SmallRing X)))) (L : DerivedCategory (SheafOfModules.{1} (ringCatSheaf (SmallRing Y))))
    (A : X.Modules) (B : Y.Modules)
    (a : (uliftModulePresheaf.{1} X.ringCatSheaf.obj A.val) ≅
      schemeEtaleZariskiModulePresheaf X ((H₀).obj K))
    (b : (uliftModulePresheaf.{1} Y.ringCatSheaf.obj B.val) ≅
      schemeEtaleZariskiModulePresheaf Y ((H₀).obj L))
    (μ : (ringedToposTotalLeftPullback (SmallRing X) (SmallRing Y) (inducedEtaleRingedToposMorphism (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y)))).obj K ⟶ L)
    (e : (Scheme.Modules.pullback r).obj A ⟶ B)
    (he : FlatSchemeDegreeZeroMapCondition r K L A B a b μ e)
    {U V : Scheme.{0}}
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (SmallRing U)))] [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (SmallRing V)))]
    (f : RingedToposMorphism (SmallRing X) (SmallRing U))
    (j : RingedToposMorphism (SmallRing Y) (SmallRing V))
    (g : RingedToposMorphism (SmallRing U) (SmallRing V))
    (G : SheafOfModules.{1} (ringCatSheaf (SmallRing U))) (G' : SheafOfModules.{1} (ringCatSheaf (SmallRing V)))
    (p : (modulePullback _ _ f).obj ((H₀).obj K) ⟶ G)
    (p' : (modulePullback _ _ j).obj ((H₀).obj L) ⟶ G')
    (k : (modulePullback _ _ g).obj G ⟶ G')
    (s : (ringedToposTotalLeftPullback _ _ f).obj K ≅ (DerivedCategory.singleFunctor _ 0).obj G)
    (s' : (ringedToposTotalLeftPullback _ _ j).obj L ≅ (DerivedCategory.singleFunctor _ 0).obj G')
    (hs : isChartSmoothEnd f K G p s) (hs' : isChartSmoothEnd j L G' p' s') :
    let η := inducedEtaleRingedToposMorphism (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y))
    ∀ (sq : RingedToposMorphism.Iso (f.comp g) (η.comp j)),
      (∀ z : (modulePullback _ _ η).obj ((H₀).obj K) ⟶ (H₀).obj L,
        (∀ (W : X.Opens) (x : Γ(A, W)),
          b.hom.app (op (r ⁻¹ᵁ W)) (ULift.up (e.app _ (r.pullbackSections A W x))) =
            chartMateSection r ((modulePullbackDirectImageAdjunction _ _ η).homEquiv _ _ z)
              W (a.hom.app (op W) (ULift.up x))) →
        (modulePullbackCompIso η j).inv.app ((H₀).obj K) ≫
          (modulePullbackTwoIso sq).inv.app ((H₀).obj K) ≫
          (modulePullbackCompIso f g).hom.app ((H₀).obj K) ≫
          (modulePullback _ _ g).map p ≫ k = (modulePullback _ _ j).map z ≫ p') →
      (ringedToposTotalLeftPullback _ _ g).map s.hom ≫
        ringedToposSinglePullbackComparison g 0 G ≫ (DerivedCategory.singleFunctor _ 0).map k =
      (ringedToposDerivedPullbackSquareIso f j η g sq).inv.app K ≫
        (ringedToposTotalLeftPullback _ _ j).map μ ≫ s'.hom := by
  refine fun sq hm => ?_
  have ht := smoothDegreeZero_sections r K L A B a b μ e he
  have hh := smoothProjection_of_mates f j (inducedEtaleRingedToposMorphism (schemeStackMap r) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y))) g sq μ G G' p p' k s s' hs hs'
    (fun z => ∀ (W : X.Opens) (x : Γ(A, W)),
      b.hom.app (op (r ⁻¹ᵁ W)) (ULift.up (e.app _ (r.pullbackSections A W x))) =
        chartMateSection r ((modulePullbackDirectImageAdjunction _ _ (inducedEtaleRingedToposMorphism (schemeStackMap r) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y)))).homEquiv _ _ z)
          W (a.hom.app (op W) (ULift.up x))) ht hm
  with_reducible exact hh

end HodgeAtoms.Stack.CotangentLocal
