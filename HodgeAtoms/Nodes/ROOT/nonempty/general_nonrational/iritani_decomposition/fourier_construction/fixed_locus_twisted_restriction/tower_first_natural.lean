module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tower_cochain
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tower_generator
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.left_transfer.api
public section
namespace HodgeAtoms.Stack
open CategoryTheory Opposite CategoryTheory.Sheaf AlgebraicTopology
open TauCeti.SheafOfModules (ringCatSheaf)
local notation "cochain" => ComplexShape.up ℤ
variable {C D E : Type 1} [SmallCategory C] [SmallCategory D] [SmallCategory E]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology E}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
  [H.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
  [HasWeakSheafify J AddCommGrpCat.{1}] [J.WEqualsLocallyBijective AddCommGrpCat.{1}]
  [HasWeakSheafify K AddCommGrpCat.{1}] [K.WEqualsLocallyBijective AddCommGrpCat.{1}]
  [HasWeakSheafify H AddCommGrpCat.{1}] [H.WEqualsLocallyBijective AddCommGrpCat.{1}]
  {A B : Sheaf J CommRingCat.{1}} {R : Sheaf K CommRingCat.{1}} {R' : Sheaf H CommRingCat.{1}}
open PresheafCotangent PresheafPolynomial
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- The cochain realization of polynomial substitution on the left term
intertwines any two derived tower comparisons over a commuting triangle. -/
theorem bigJFixed_tower_first_natural
    (t : A ⟶ B) (d : RingedToposMorphism B R) (p : RingedToposMorphism R R')
    (f : RingedToposMorphism B R') (e : RingedToposMorphism.Iso f (d.comp p))
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf B))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R'))]
    [(modulePullback B R d).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback B R d).mapHomotopyCategory cochain ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ cochain)]
    [(modulePullback R R' p).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R R' p).mapHomotopyCategory cochain ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ cochain)]
    [(modulePullback B R' f).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback B R' f).mapHomotopyCategory cochain ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ cochain)]
    [(modulePullback B R' (RingedToposMorphism.comp d p)).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback B R' (RingedToposMorphism.comp d p)).mapHomotopyCategory cochain ⋙
        DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ cochain)]
    {ζ : (ringedToposTotalLeftPullback B R d).obj
      (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap t)) ⟶
      DerivedCategory.Q.obj (cotangentTowerRow ((ringedInverseImage d.geometric).map t) d.structureMap).X₁}
    {ζ' : (ringedToposTotalLeftPullback B R' f).obj
      (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap t)) ⟶
      DerivedCategory.Q.obj (cotangentTowerRow ((ringedInverseImage f.geometric).map t) f.structureMap).X₁}
    (hd : IsCotangentTowerPullbackDerivedMap t d ζ) (hf : IsCotangentTowerPullbackDerivedMap t f ζ')
    (k : towerFirstSimplicial t d ⟶ towerFirstSimplicial t f ⋙ moduleDirectImage p) :
    let a := (ringedInverseImage d.geometric).map t
    let a' := (ringedInverseImage f.geometric).map t
    let Y := towerStages a.hom d.structureMap.hom
    let Y' := towerStages a'.hom f.structureMap.hom
    let S := presheafCotangentAugmentedStages a.hom
    let S' := presheafCotangentAugmentedStages a'.hom
    let χ := RingedToposMorphism.inverseImageTwoMorphismComparison e.toGeometricIso ≪≫
      RingedToposMorphism.inverseImageCompositionComparison d.geometric p.geometric
    ∀ (ℓ : ∀ n, (S.obj n).left.right ⟶ (Y.obj n).left.left.right)
      (ℓ' : ∀ n, (S'.obj n).left.right ⟶ (Y'.obj n).left.left.right),
    (∀ {n m} (θ : n ⟶ m), (S.map θ).left.right ≫ ℓ m = ℓ n ≫ (Y.map θ).left.left.right) →
    (∀ n, (S.obj n).left.hom ≫ ℓ n = (Y.obj n).left.left.hom) →
    (∀ n, ℓ n ≫ (Y.obj n).hom.left.right = (S.obj n).hom.right) →
    (∀ {n m} (θ : n ⟶ m), (S'.map θ).left.right ≫ ℓ' m = ℓ' n ≫ (Y'.map θ).left.left.right) →
    (∀ n, (S'.obj n).left.hom ≫ ℓ' n = (Y'.obj n).left.left.hom) →
    (∀ n, ℓ' n ≫ (Y'.obj n).hom.left.right = (S'.obj n).hom.right) →
    (∀ (n : ℕ) (V : D) (U : E)
      (pt : (p.geometric.L.obj ((presheafToSheaf K (Type 1)).obj (yoneda.obj V))).obj.obj (op U))
      (x : (S.obj (op (SimplexCategory.mk n))).left.right.obj (op V)),
      let G := SheafOfModules.toSheaf (ringCatSheaf R') ⋙ sheafCompose H (forget AddCommGrpCat.{1})
      let α := cotangentPulledBackRingSections p.geometric (χ.inv.app A) pt
      let β := cotangentPulledBackRingSections p.geometric (χ.inv.app B) pt
      let y := (PresheafPolynomial.stageEquiv a'.hom (op U) (n + 1)).symm
        (TauCeti.PolynomialResolution.map α β (n + 1)
          (PresheafPolynomial.stageEquiv a.hom (op V) (n + 1) x))
      let i := op (SimplexCategory.mk n)
      let Q := (towerLeftAug a.hom d.structureMap.hom).obj (Y.obj i)
      let Q' := (towerLeftAug a'.hom f.structureMap.hom).obj (Y'.obj i)
      evaluateDirectImageSection (F := G.obj ((towerFirstSimplicial t f).obj i)) p.geometric pt
        ((k.app i).val.app (op V)
          (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app
            (augmentedModule Q)).app (op V) (generator Q (op V) ((ℓ i).app (op V) x)))) =
        ((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R').obj)).unit.app
          (augmentedModule Q')).app (op U) (generator Q' (op U) ((ℓ' i).app (op U) y))) →
    let F := modulePullback R R' p
    let Z₀ := towerFirstSimplicial t d
    let Z := towerFirstSimplicial t f
    let l : Z₀ ⋙ F ⟶ Z := (((modulePullbackDirectImageAdjunction R R' p).whiskerRight
      SimplexCategoryᵒᵖ).homEquiv Z₀ Z).symm k
    let L := (alternatingFaceMapComplex _).obj Z₀
    let m := (alternatingFaceMapComplexCompMapHomologicalComplexIso F).hom.app Z₀ ≫
      (alternatingFaceMapComplex _).map l
    let n := (HomologicalComplex.mapExtendCanonicalIso F L ComplexShape.embeddingDownNat).hom ≫
      (ComplexShape.embeddingDownNat.extendFunctor _).map m
    let M := DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap t)
    (ringedToposTotalLeftPullback R R' p).map ζ ≫
      (ringedToposPullbackCochainComparison R R' p).app (L.extend ComplexShape.embeddingDownNat) ≫
        DerivedCategory.Q.map n =
      (totalPullbackCompositionComparison d p).inv.app M ≫
        (totalPullbackTwoMorphismComparison e).inv.app M ≫ ζ' := by
  intro a a' Y Y' S S' χ ℓ ℓ' hn hc he hn' hc' he' hk
  obtain ⟨u,v,hu,hv,h⟩ := bigJFixed_tower_generator t d p f e k ℓ ℓ' hn hc he hn' hc' he' hk
  have h₁ := bigJFixed_tower_first_unique t d ζ (cotangentTowerPullbackDerivedMap t d u) hd
    ((IsCotangentTowerPullbackDerivedMap_iff _ _ _).mpr ⟨u,hu,rfl⟩)
  have h₂ := bigJFixed_tower_first_unique t f ζ' (cotangentTowerPullbackDerivedMap t f v) hf
    ((IsCotangentTowerPullbackDerivedMap_iff _ _ _).mpr ⟨v,hv,rfl⟩)
  rw [h₁,h₂]
  exact bigJFixed_tower_cochain d p f e t u k v h

end HodgeAtoms.Stack
