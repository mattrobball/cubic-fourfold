module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tower_derived
import HodgeAtoms.Nodes.Concepts.cotangent_tower_pullback_derived_map.api
public section
namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Sheaf AlgebraicTopology
open TauCeti.SheafOfModules (ringCatSheaf)
universe w
local notation "cochain" => ComplexShape.up ℤ
set_option backward.isDefEq.respectTransparency false
/-- A simplicial comparison of first terms whose adjoint pastes gives the derived square. -/
theorem bigJFixed_tower_cochain
    {C D E : Type w} [SmallCategory C] [SmallCategory D] [SmallCategory E]
    {J : GrothendieckTopology C} {I : GrothendieckTopology D} {H : GrothendieckTopology E}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [I.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [H.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify I AddCommGrpCat.{w}] [I.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify H AddCommGrpCat.{w}] [H.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf I CommRingCat.{w}} {T : Sheaf H CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
    (g : RingedToposMorphism R S) (h : RingedToposMorphism S T)
    (f : RingedToposMorphism R T) (e : RingedToposMorphism.Iso f (RingedToposMorphism.comp g h))
    [(modulePullback R S g).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R S g).mapHomotopyCategory cochain ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ cochain)]
    [(modulePullback S T h).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback S T h).mapHomotopyCategory cochain ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ cochain)]
    [(modulePullback R T f).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R T f).mapHomotopyCategory cochain ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ cochain)]
    [(modulePullback R T (RingedToposMorphism.comp g h)).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R T (RingedToposMorphism.comp g h)).mapHomotopyCategory cochain ⋙
        DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ cochain)]
    {A : Sheaf J CommRingCat.{w}} (t : A ⟶ R)
    (u : CotangentTowerPullbackMap t g)
    (k : towerFirstSimplicial t g ⟶ towerFirstSimplicial t f ⋙ moduleDirectImage h)
    (v : CotangentTowerPullbackMap t f)
    (hk : u ≫ Functor.whiskerRight k (moduleDirectImage g) ≫
        Functor.whiskerLeft (towerFirstSimplicial t f) (moduleDirectImageCompIso g h).hom ≫
        Functor.whiskerLeft (towerFirstSimplicial t f) (moduleDirectImageTwoIso e).hom = v) :
    let F := modulePullback S T h
    let B := towerFirstSimplicial t g
    let Z := towerFirstSimplicial t f
    let l : B ⋙ F ⟶ Z := (((modulePullbackDirectImageAdjunction S T h).whiskerRight
      SimplexCategoryᵒᵖ).homEquiv B Z).symm k
    let L := (alternatingFaceMapComplex _).obj B
    let m := (alternatingFaceMapComplexCompMapHomologicalComplexIso F).hom.app B ≫
      (alternatingFaceMapComplex _).map l
    let n := (HomologicalComplex.mapExtendCanonicalIso F L ComplexShape.embeddingDownNat).hom ≫
      (ComplexShape.embeddingDownNat.extendFunctor _).map m
    let M := DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap t)
    (ringedToposTotalLeftPullback S T h).map (cotangentTowerPullbackDerivedMap t g u) ≫
      (ringedToposPullbackCochainComparison S T h).app (L.extend ComplexShape.embeddingDownNat) ≫
        DerivedCategory.Q.map n =
      (totalPullbackCompositionComparison g h).inv.app M ≫
        (totalPullbackTwoMorphismComparison e).inv.app M ≫ cotangentTowerPullbackDerivedMap t f v := by
  intro F B Z l L m n M
  have hconjT : conjugateEquiv (modulePullbackDirectImageAdjunction R T (g.comp h)) (modulePullbackDirectImageAdjunction R T f)
      (modulePullbackTwoIso e).hom = (moduleDirectImageTwoIso e).hom := by
    rw [modulePullbackTwoIso_def]
    exact bigJFixed_tower_conjugate _ _ _
  have hconjC : conjugateEquiv ((modulePullbackDirectImageAdjunction R S g).comp (modulePullbackDirectImageAdjunction S T h)) (modulePullbackDirectImageAdjunction R T (g.comp h))
      (modulePullbackCompIso g h).hom = (moduleDirectImageCompIso g h).hom := by
    rw [modulePullbackCompIso_def]
    exact CategoryTheory.Adjunction.conjugateEquiv_leftAdjointCompIso_inv _ _ _ _
  have hq := bigJFixed_tower_transpose (modulePullbackDirectImageAdjunction R S g)
    (modulePullbackDirectImageAdjunction S T h) _ _ (modulePullbackTwoIso e)
    (modulePullbackCompIso g h) (moduleDirectImageTwoIso e) (moduleDirectImageCompIso g h)
    hconjT hconjC (A := cotangentSimplicialModuleOfSheafMap t) (B := B) (Z := Z) u k v hk
  have hc := bigJFixed_tower_realize_comp (F := modulePullback R S g) (G := F)
    (modulePullbackTwoIso e) (modulePullbackCompIso g h)
    (S := cotangentSimplicialModuleOfSheafMap t) (T := B) (U := Z) _ _ _ hq
  rw [cotangentTowerPullbackDerivedMap_eq, cotangentTowerPullbackDerivedMap_eq]
  dsimp only
  exact bigJFixed_tower_derived g h f e _ _ _ _ _ _ hc

end HodgeAtoms.Stack
